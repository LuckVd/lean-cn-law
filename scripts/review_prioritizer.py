"""Two-stage pluggable prioritizer for pending-review leads (tracking #3060).

Stage 1 (default, zero third-party dependency, 100% deterministic, offline):
  - Deterministic noise annotation: cross-reference the repeal registries already
    committed in this repository (repealed statutes, repealed/replaced judicial
    interpretations, repealed-offence screening signals, human-adjudicated buckets)
    and annotate hits with a `noise_reason`. Nothing is deleted; noise entries are
    folded to the bottom so human reviewers can still inspect them.
  - Deterministic ranking: order candidates only by objective ledger fields
    (topic class, counterexample completeness, article location, Lean proof,
    multi-channel cross hits, practice screening alert, fixed IDs). Same input,
    same output, every run.

Stage 2 (optional `--llm-rerank`): full-coverage batched LLM rerank of ALL
  filtered leads through any OpenAI-compatible HTTP endpoint (stdlib `urllib`,
  no new third-party SDK), with a fixed JSON schema, an incremental local cache
  keyed by `(item_id, content_hash, model, prompt_version)`, and automatic
  fail-safe fallback to the Stage 1 deterministic order on missing credentials,
  network timeouts, invalid JSON, or partial batch failures. LLM output is
  written ONLY into the isolated `llm_rerank` field and never into any human
  adjudication field (`decision`, review buckets, dispositions).

Standalone usage:
  python scripts/review_prioritizer.py --ledger results/unified_defects_ledger.json --top 15
  python scripts/review_prioritizer.py --ledger ... --top 0 --json

Noise annotation is a screening aid (review_status = needs_legal_review): a
`noise_reason` never constitutes a legal determination and never mutates the
underlying ledger item.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import re
import sys
import time
import urllib.error
import urllib.request
from pathlib import Path
from typing import Any, Callable

ROOT = Path(__file__).resolve().parent.parent
PROMPT_VERSION = "review-rerank.v1"
DEFAULT_LLM_BASE_URL = "https://api.openai.com/v1"
DEFAULT_LLM_BATCH_SIZE = 20
# Thinking-mode endpoints (e.g. GLM with reasoning enabled) answer a 20-item
# batch in ~200s, so a 60s read timeout times out every batch. 300s fits them.
DEFAULT_LLM_TIMEOUT = 300.0

# Fields the prioritizer is allowed to add to a brief row. Anything else — in
# particular every human adjudication field — is off-limits by construction.
ALLOWED_ROW_KEYS = frozenset({"score", "rank_reason", "noise", "noise_reason", "source_tier", "llm_rerank"})
# Human legal adjudication fields that stage 2 must never write, by red line.
HUMAN_ADJUDICATION_FIELDS = frozenset({"decision", "review_bucket", "disposition", "doctrinal_verdict"})

TOPIC_WEIGHTS = {
    "arithmetic_or_penalty_inversion": 3,
    "deadlock_or_contradiction": 3,
    "threshold_or_boundary_gap": 3,
    "conflicting_definition": 2,
    "obligation_or_ambiguity_gap": 2,
    "procedure_or_limitation_clash": 2,
    "stale_agency_name": 0,
    "stale_or_broken_ref": 0,
    "punctuation_error": 0,
}
UNKNOWN_TOPIC_WEIGHT = 1

# 法源层级同分决胜（owner 拍板「先改1」）：全国人大法律(1) > 行政法规(2) > 司法解释(3) >
# 其他(4)。与 scripts/cross_level_cascade_audit.py 的 tier 语义一致，按 ledger 通道判定，
# 多通道命中时取最高层级（就高不就低）；纯决胜键，不改变得分。
SOURCE_TIER_BY_CHANNEL = {
    "core_deep_audit": 1,
    "national_semantic_300": 1,
    "national_static_300": 1,
    "national_z3_300": 1,
    "deep_semantics_exposed": 1,
    "admin_regs_z3": 2,
    "ji_static_audit": 3,
}
UNKNOWN_SOURCE_TIER = 4
SOURCE_TIER_LABELS = {1: "法律", 2: "行政法规", 3: "司法解释", 4: "其他"}


def source_tier(item: dict[str, Any]) -> int:
    """Deterministic legal-source hierarchy from ledger discovery channels."""
    tiers = [SOURCE_TIER_BY_CHANNEL.get(str(c), UNKNOWN_SOURCE_TIER)
             for c in item.get("source_channels", [])]
    return min(tiers) if tiers else UNKNOWN_SOURCE_TIER

# Screening list for repealed offences. Entries must cite in-repo evidence of an
# upstream human doctrinal report; the signal only folds the lead to the bottom
# with an explicit reason, it never adjudicates anything.
REPEALED_OFFENCE_SIGNALS = (
    {
        "match_token": "嫖宿幼女罪",
        "label": "嫖宿幼女罪",
        "evidence": "现行刑法已删除该罪（刑法修正案（九）），仓库线索跟踪见 upstream issue #2726 的法学复核报告",
    },
)

NOISE_RULE_LABELS = {
    "subject_law_repealed": "所载法律已废止",
    "subject_interpretation_repealed": "所载司法解释已废止",
    "subject_interpretation_superseded": "所载司法解释已被明示取代/修正",
    "subject_offence_repealed": "所涉罪名已被废除",
    "already_resolved_false_positive": "人工复核已排除误报",
    "already_confirmed": "人工复核已实锤定性",
}

_BRACKET_RE = re.compile(r"[《〈》〉\"\"''　\s]")


def normalize_title(value: str) -> str:
    """Canonicalize a law/interpretation title for exact registry matching."""
    return _BRACKET_RE.sub("", (value or "").strip())


def canonical(obj: Any) -> str:
    return json.dumps(obj, ensure_ascii=False, sort_keys=True, separators=(",", ":"))


def sha256_hex(text: str) -> str:
    return hashlib.sha256(text.encode("utf-8")).hexdigest()


class NoiseRegistry:
    """Deterministic repeal registries loaded from committed repo artifacts."""

    def __init__(self) -> None:
        self.laws: dict[str, dict[str, Any]] = {}
        self.interpretations: dict[str, dict[str, Any]] = {}
        self.offences: tuple[dict[str, str], ...] = REPEALED_OFFENCE_SIGNALS
        self.sources: list[str] = []
        self.unavailable: list[str] = []

    def _add_law(self, short: str, full: str, info: dict[str, Any]) -> None:
        entry = dict(info)
        for alias in (short, full):
            key = normalize_title(alias)
            if key:
                self.laws.setdefault(key, entry)

    def _add_interpretation(self, title: str, info: dict[str, Any]) -> None:
        key = normalize_title(title)
        if key:
            self.interpretations.setdefault(key, dict(info))

    def describe(self) -> dict[str, int]:
        return {
            "repealed_laws": len({normalize_title(v.get("law_full") or "") for v in self.laws.values()}),
            "repealed_interpretations": len(self.interpretations),
            "repealed_offence_signals": len(self.offences),
            "unavailable_sources": len(self.unavailable),
        }


def load_noise_registry(root: Path = ROOT) -> NoiseRegistry:
    """Load every repeal registry already present in the repo; never fetch.

    Missing or unloadable sources degrade to "no annotation from that source"
    instead of failing: stage 1 must stay runnable in any environment.
    """
    registry = NoiseRegistry()

    # 1) Repealed statutes — canonical registry in scripts/national_batch_audit.py.
    try:
        if str(root / "scripts") not in sys.path:
            sys.path.insert(0, str(root / "scripts"))
        from national_batch_audit import REPEALED_STATUTES  # noqa: PLC0415

        for short, row in REPEALED_STATUTES.items():
            registry._add_law(
                short,
                row.get("full", ""),
                {
                    "kind": "subject_law_repealed",
                    "law_full": row.get("full", short),
                    "repealed_on": row.get("repealed_on", ""),
                    "repealed_by": row.get("by", ""),
                },
            )
        registry.sources.append("scripts/national_batch_audit.py:REPEALED_STATUTES")
    except Exception as exc:  # pragma: no cover - depends on repo state
        registry.unavailable.append(f"repealed_statutes: {exc}")

    # 2) Judicial interpretations — ji_authority reconciled status joined with the
    #    frozen-baseline registry of known officially repealed JIs (record ids).
    records_path = root / "results" / "ji_authority" / "records.jsonl"
    known_repealed_ids: dict[str, dict[str, Any]] = {}
    try:
        if str(root / "scripts") not in sys.path:
            sys.path.insert(0, str(root / "scripts"))
        from cross_level_cascade_audit import FROZEN_BASELINE_KNOWN_REPEALED_JIS  # noqa: PLC0415

        for spec in FROZEN_BASELINE_KNOWN_REPEALED_JIS:
            known_repealed_ids[spec["record_id"]] = {
                "repealed_on": spec.get("repealed_on", ""),
                "repealed_by": spec.get("repealing_instrument", ""),
            }
        registry.sources.append("scripts/cross_level_cascade_audit.py:FROZEN_BASELINE_KNOWN_REPEALED_JIS")
    except Exception as exc:  # pragma: no cover - depends on repo state
        registry.unavailable.append(f"frozen_baseline_repealed_jis: {exc}")

    if records_path.is_file():
        try:
            for line in records_path.read_text(encoding="utf-8").splitlines():
                if not line.strip():
                    continue
                row = json.loads(line)
                title = row.get("title", "")
                spec = known_repealed_ids.get(row.get("record_id", ""))
                status = row.get("reconciled_status", "")
                if spec or status in {"repealed", "amended_or_superseded"}:
                    kind = (
                        "subject_interpretation_repealed"
                        if status != "amended_or_superseded"
                        else "subject_interpretation_superseded"
                    )
                    info = {
                        "kind": kind,
                        "repealed_on": (spec or {}).get("repealed_on", ""),
                        "repealed_by": (spec or {}).get("repealed_by", ""),
                        "ji_status": status,
                    }
                    if spec and not info["repealed_on"]:
                        info["repealed_on"] = spec.get("repealed_on", "")
                    registry._add_interpretation(title, info)
            registry.sources.append("results/ji_authority/records.jsonl:reconciled_status")
        except Exception as exc:  # pragma: no cover - depends on repo state
            registry.unavailable.append(f"ji_authority_records: {exc}")
    else:
        registry.unavailable.append("ji_authority_records: results/ji_authority/records.jsonl missing")

    return registry


def _noise_reason_text(kind: str, info: dict[str, Any]) -> str:
    label = NOISE_RULE_LABELS.get(kind, kind)
    parts = [label]
    if info.get("repealed_on"):
        parts.append(f"废止/失效日 {info['repealed_on']}")
    if info.get("repealed_by"):
        parts.append(f"依据 {info['repealed_by']}")
    if info.get("evidence"):
        parts.append(info["evidence"])
    return "：".join(parts[:1]) + "（" + "；".join(parts[1:]) + "）" if len(parts) > 1 else label


def annotate_item(item: dict[str, Any], registry: NoiseRegistry) -> list[dict[str, Any]]:
    """Return deterministic noise annotations for one ledger item (may be empty)."""
    reasons: list[dict[str, Any]] = []
    law = normalize_title(item.get("law", ""))
    law_hit = registry.laws.get(law)
    if law_hit:
        reasons.append(dict(law_hit))
    ji_hit = registry.interpretations.get(law)
    if ji_hit:
        reasons.append(dict(ji_hit))
    blob = "".join(
        item.get(field, "") for field in ("law", "title_zh", "citation_zh", "summary_zh")
    )
    for signal in registry.offences:
        if signal["match_token"] in blob:
            reasons.append({"kind": "subject_offence_repealed", **signal})
            break
    bucket = item.get("review_bucket", "")
    if bucket == "resolved_false_positive":
        reasons.append({"kind": "already_resolved_false_positive"})
    elif bucket == "confirmed":
        reasons.append({"kind": "already_confirmed"})
    return reasons


def score_item(item: dict[str, Any], practice_alert: bool = False) -> tuple[int, str]:
    """Deterministic stage-1 score and a readable reason from objective fields only."""
    tags: list[str] = []
    score = 0

    topic = item.get("topic_class", "")
    topic_weight = TOPIC_WEIGHTS.get(topic, UNKNOWN_TOPIC_WEIGHT)
    score += topic_weight
    if topic_weight:
        tags.append(item.get("topic_label_zh") or topic)

    channels = sorted({str(c) for c in item.get("source_channels", [])})
    channel_bonus = min(max(len(channels) - 1, 0), 3)
    score += channel_bonus
    if channel_bonus:
        tags.append(f"多引擎交叉命中{len(channels)}路")

    if str(item.get("counterexample_zh", "")).strip():
        score += 2
        tags.append("附具体反例")
    if item.get("has_lean_proof"):
        score += 1
        tags.append("有Lean证明记录")
    if item.get("articles"):
        score += 1
        tags.append("条文定位明确")
    if item.get("priority") == "high":
        score += 1
        tags.append("高优先级线索")
    if practice_alert:
        score += 3
        tags.append("实务初筛风险在案")

    reason = "；".join(tags) if tags else "客观信号较少，暂列后段"
    return score, reason


class ReviewPrioritizer:
    """Stage 1 deterministic annotate + rank, with optional Stage 2 LLM rerank."""

    def __init__(self, registry: NoiseRegistry | None = None, llm: "LlmReranker | None" = None) -> None:
        self.registry = registry if registry is not None else NoiseRegistry()
        self.llm = llm

    def annotate(self, ledger_items, matches=None) -> dict[str, dict[str, Any]]:
        """Return {item_id: annotation} computed only from objective fields."""
        annotations: dict[str, dict[str, Any]] = {}
        for item in ledger_items:
            practice_alert = bool((matches or {}).get(item["primary_id"], {}).get("slug") in {"risk", "exploited"})
            score, reason = score_item(item, practice_alert)
            noise_hits = annotate_item(item, self.registry)
            annotations[item["id"]] = {
                "score": score,
                "rank_reason": reason,
                "noise": bool(noise_hits),
                "noise_reason": "；".join(_noise_reason_text(h.get("kind", ""), h) for h in noise_hits) or None,
                "source_tier": source_tier(item),
            }
        return annotations

    @staticmethod
    def attach_row(row: dict[str, Any], annotation: dict[str, Any]) -> None:
        for key, value in annotation.items():
            if key in ALLOWED_ROW_KEYS:
                row[key] = value

    @staticmethod
    def row_sort_key(row: dict[str, Any]) -> tuple:
        """Noise-free leads first; then LLM tier, score, legal-source hierarchy
        (national law > administrative regulation > judicial interpretation) and
        finally the fixed ID — fully deterministic for identical input."""
        llm = row.get("llm_rerank") or {}
        tier = llm.get("tier") if isinstance(llm, dict) and llm.get("status") in {"ok", "cached"} else None
        return (
            1 if row.get("noise") else 0,
            tier if tier is not None else 99,
            -int(row.get("score", 0)),
            int(row.get("source_tier", UNKNOWN_SOURCE_TIER)),
            str(row.get("id", "")),
        )

    def rerank(self, rows, items_by_id) -> dict[str, Any]:
        """Stage 2. Mutates rows ONLY via the allowlisted `llm_rerank` key."""
        if self.llm is None:
            return {"mode": "deterministic", "degraded": False, "llm": None}
        meta = self.llm.run(rows, items_by_id)
        return {"mode": "llm_rerank", "degraded": meta.get("degraded", False), "llm": meta}


class LlmReranker:
    """OpenAI-compatible batched reranker with incremental cache and fail-safe."""

    def __init__(
        self,
        model: str | None = None,
        api_key: str | None = None,
        base_url: str | None = None,
        batch_size: int = DEFAULT_LLM_BATCH_SIZE,
        max_items: int = 0,
        cache_path: str | Path | None = None,
        timeout: float = DEFAULT_LLM_TIMEOUT,
        transport: Callable[[str, dict[str, Any], str, float], dict[str, Any]] | None = None,
        retry_delay: float = 2.0,
    ) -> None:
        self.model = model or os.environ.get("OPENAI_MODEL", "")
        self.api_key = api_key or os.environ.get("OPENAI_API_KEY", "")
        self.base_url = (base_url or os.environ.get("OPENAI_BASE_URL") or DEFAULT_LLM_BASE_URL).rstrip("/")
        self.batch_size = batch_size
        self.max_items = max_items
        self.cache_path = Path(cache_path) if cache_path else None
        self.timeout = timeout
        self.transport = transport
        self.retry_delay = retry_delay
        self.disabled_reason = ""
        if not self.model:
            self.disabled_reason = "未提供 --llm-model 且环境变量 OPENAI_MODEL 为空"
        elif not self.api_key:
            self.disabled_reason = "未提供 API Key（环境变量 OPENAI_API_KEY 为空）"
        self._cache: dict[str, dict[str, Any]] = {}
        if self.cache_path is not None:
            self._cache = self._load_cache(self.cache_path)

    # ---- cache ----
    @staticmethod
    def _load_cache(path: Path) -> dict[str, dict[str, Any]]:
        try:
            raw = json.loads(path.read_text(encoding="utf-8"))
        except (OSError, ValueError):
            return {}
        if raw.get("prompt_version") != PROMPT_VERSION:
            return {}
        entries = raw.get("entries")
        return dict(entries) if isinstance(entries, dict) else {}

    def _save_cache(self) -> None:
        if self.cache_path is None:
            return
        self.cache_path.parent.mkdir(parents=True, exist_ok=True)
        payload = {"prompt_version": PROMPT_VERSION, "entries": self._cache}
        tmp = self.cache_path.with_suffix(self.cache_path.suffix + ".tmp")
        tmp.write_text(
            json.dumps(payload, ensure_ascii=False, sort_keys=True, indent=1) + "\n", encoding="utf-8"
        )
        tmp.replace(self.cache_path)

    def cache_key(self, item_id: str, digest: str) -> str:
        return sha256_hex("\x00".join((item_id, digest, self.model, PROMPT_VERSION)))

    # ---- prompt ----
    @staticmethod
    def item_digest(item: dict[str, Any], row: dict[str, Any]) -> dict[str, Any]:
        def clip(value, limit):
            text = str(value or "")
            return text[:limit]

        return {
            "item_id": row.get("id", item.get("id", "")),
            "queue": row.get("queue", "review"),
            "department": row.get("department", ""),
            "law_articles": row.get("citation", ""),
            "topic": row.get("topic", ""),
            "claim": clip(item.get("title_zh"), 500),
            "summary": clip(item.get("summary_zh"), 600),
            "counterexample": clip(item.get("counterexample_zh"), 400),
            "verbatim_quote": clip(item.get("quote"), 300),
            "cross_channel_hits": len(set(item.get("source_channels", []))),
            "has_lean_proof": bool(item.get("has_lean_proof")),
            "noise_reason": row.get("noise_reason"),
        }

    def build_prompt(self, batch_digests: list[dict[str, Any]]) -> list[dict[str, str]]:
        schema = (
            '{"items": [{"item_id": "<原样返回 item_id>", "rerank_tier": <1|2|3>, '
            '"one_line_reason": "<基于给定材料的简短理由>", '
            '"focus_question": "<建议复核人核对的关键点>"}]}'
        )
        system = (
            "你是中国法律形式化复核线索的排序助手。给定一批待复核线索，请按对法学复核人的潜在价值排序分档：\n"
            "rerank_tier=1 高价值（具体、可证伪、影响明确）；2 中等（有价值但材料或影响有限）；"
            "3 低优先（材料不足、过于笼统或价值存疑）。\n"
            "硬性要求：只依据给定材料判断；缺乏材料依据时按低档处理并在理由中注明材料不足；"
            "不得编造法条、案例、数据或实务频率；one_line_reason 不超过 60 字；"
            "focus_question 为建议人工核对的一个关键点，不超过 60 字。\n"
            f"输出必须是且仅是这个 JSON 结构（不要包含任何其他文字或代码围栏）：{schema}"
        )
        user = "待评估线索（JSON 数组）：\n" + json.dumps(batch_digests, ensure_ascii=False)
        return [{"role": "system", "content": system}, {"role": "user", "content": user}]

    # ---- transport ----
    def _default_transport(self, url: str, payload: dict[str, Any], api_key: str, timeout: float) -> dict[str, Any]:
        request = urllib.request.Request(
            url,
            data=json.dumps(payload, ensure_ascii=False).encode("utf-8"),
            headers={
                "Content-Type": "application/json",
                "Authorization": f"Bearer {api_key}",
            },
            method="POST",
        )
        with urllib.request.urlopen(request, timeout=timeout) as response:
            return json.loads(response.read().decode("utf-8"))

    def _chat(self, messages: list[dict[str, str]]) -> str:
        payload = {
            "model": self.model,
            "messages": messages,
            "temperature": 0,
        }
        url = f"{self.base_url}/chat/completions"
        transport = self.transport or self._default_transport
        last_error: Exception | None = None
        for attempt in range(2):
            try:
                response = transport(url, payload, self.api_key, self.timeout)
                content = response["choices"][0]["message"]["content"]
                if not isinstance(content, str):
                    raise ValueError("LLM 返回的 message.content 不是字符串")
                return content
            except urllib.error.HTTPError as exc:
                if 400 <= exc.code < 500:
                    raise  # client error (e.g. auth): retrying cannot help
                last_error = exc
            except Exception as exc:  # network / shape errors all degrade
                last_error = exc
            if attempt == 0 and self.retry_delay > 0:
                time.sleep(self.retry_delay)
        raise RuntimeError(f"LLM 调用失败：{last_error}")

    @staticmethod
    def parse_response(content: str, expected_ids: set[str]) -> dict[str, dict[str, Any]]:
        """Strictly parse and validate the fixed schema; return {item_id: entry}."""
        text = content.strip()
        fence = re.match(r"^```(?:json)?\s*(.*?)\s*```$", text, re.S)
        if fence:
            text = fence.group(1).strip()
        data = json.loads(text)
        if isinstance(data, dict):
            data = data.get("items")
        if not isinstance(data, list):
            raise ValueError("LLM 返回的不是 JSON 数组或含 items 数组的对象")
        parsed: dict[str, dict[str, Any]] = {}
        for entry in data:
            if not isinstance(entry, dict):
                raise ValueError("LLM 返回的 items 元素不是对象")
            item_id = entry.get("item_id")
            tier = entry.get("rerank_tier")
            reason = entry.get("one_line_reason")
            if item_id not in expected_ids:
                continue  # stray id: ignore rather than fail the whole batch
            if tier not in (1, 2, 3) or not isinstance(reason, str) or not reason.strip():
                raise ValueError(f"LLM 返回条目不满足固定 schema：{item_id!r}")
            focus = entry.get("focus_question")
            parsed[item_id] = {
                "tier": int(tier),
                "one_line_reason": reason.strip(),
                "focus_question": str(focus or "").strip(),
            }
        return parsed

    # ---- orchestration ----
    def run(self, rows, items_by_id) -> dict[str, Any]:
        """Rerank ALL given rows in batches; every failure falls back silently."""
        meta: dict[str, Any] = {
            "model": self.model,
            "prompt_version": PROMPT_VERSION,
            "requested": 0,
            "batches": 0,
            "evaluated_fresh": 0,
            "cache_hits": 0,
            "fallback_items": 0,
            "cache_path": str(self.cache_path) if self.cache_path else None,
            "degraded": False,
            "status": "ok",
        }
        if self.disabled_reason:
            meta["status"] = "skipped_missing_credentials"
            meta["degraded"] = True
            meta["detail"] = self.disabled_reason
            print(f"[review-prioritizer] LLM 精排未启用（已回退确定性排序）：{self.disabled_reason}", file=sys.stderr)
            return meta

        targets = list(rows)
        if self.max_items > 0:
            targets = targets[: self.max_items]
        meta["requested"] = len(targets)

        rows_by_id: dict[str, dict[str, Any]] = {}
        digests: dict[str, dict[str, Any]] = {}
        keys: dict[str, str] = {}
        for row in targets:
            item_id = str(row.get("id", ""))
            item = items_by_id.get(item_id, {})
            digest_data = self.item_digest(item, row)
            rows_by_id[item_id] = row
            digests[item_id] = digest_data
            keys[item_id] = self.cache_key(item_id, canonical(digest_data))

        pending: list[str] = []
        for row in targets:
            item_id = str(row.get("id", ""))
            cached = self._cache.get(keys[item_id])
            if cached and cached.get("status") == "ok":
                row["llm_rerank"] = {**cached["entry"], "status": "cached"}
                meta["cache_hits"] += 1
            else:
                pending.append(item_id)

        batches = [pending[i : i + self.batch_size] for i in range(0, len(pending), self.batch_size)] if pending else []
        meta["batches"] = len(batches)
        for batch_ids in batches:
            batch_digests = [digests[i] for i in batch_ids]
            try:
                content = self._chat(self.build_prompt(batch_digests))
                parsed = self.parse_response(content, set(batch_ids))
            except Exception as exc:
                meta["degraded"] = True
                meta["status"] = "degraded_batch_failure"
                meta.setdefault("errors", []).append(str(exc))
                print(f"[review-prioritizer] 批次失败，该批 {len(batch_ids)} 条回退确定性排序：{exc}", file=sys.stderr)
                continue
            for item_id in batch_ids:
                entry = parsed.get(item_id)
                if entry is None:
                    rows_by_id[item_id]["llm_rerank"] = {"status": "missing_from_response"}
                    meta["degraded"] = True
                    if meta["status"] == "ok":
                        meta["status"] = "degraded_partial_response"
                    continue
                rows_by_id[item_id]["llm_rerank"] = {**entry, "status": "ok"}
                self._cache[keys[item_id]] = {"entry": entry, "status": "ok"}
                meta["evaluated_fresh"] += 1
            try:
                self._save_cache()
            except OSError as exc:
                meta.setdefault("errors", []).append(f"cache write failed: {exc}")

        fallback_items = 0
        for row in targets:
            llm = row.get("llm_rerank")
            if not (isinstance(llm, dict) and llm.get("status") in {"ok", "cached"}):
                if "llm_rerank" not in row:
                    row["llm_rerank"] = {"status": "fallback"}
                fallback_items += 1
        meta["fallback_items"] = fallback_items
        if meta["degraded"]:
            meta["detail"] = meta.get("detail", "") or "存在批次失败或响应缺失，相关线索回退确定性排序"
        return meta


def default_top() -> int:
    return 15


def positive_int(value: str) -> int:
    number = int(value)
    if number < 1:
        raise argparse.ArgumentTypeError("must be at least 1")
    return number


def nonnegative_int(value: str) -> int:
    number = int(value)
    if number < 0:
        raise argparse.ArgumentTypeError("must be nonnegative")
    return number


def positive_float(value: str) -> float:
    number = float(value)
    if number <= 0:
        raise argparse.ArgumentTypeError("must be positive")
    return number


def build_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--ledger", help="Path to unified_defects_ledger.json; default rebuilds from repo")
    parser.add_argument("--root", help="Repository root; default is the repo containing this script")
    parser.add_argument("--department", help="Exact Chinese department name filter")
    parser.add_argument("--top", type=nonnegative_int, default=default_top(), help="Rows to list; 0 for all")
    parser.add_argument("--json", action="store_true", help="Emit JSON instead of a text table")
    parser.add_argument("--no-noise", action="store_true", help="Hide noise-folded rows from the output")
    stage2 = parser.add_argument_group("stage 2: optional full-coverage LLM rerank")
    stage2.add_argument("--llm-rerank", action="store_true", help="Enable stage 2; implies stage 1 ordering")
    stage2.add_argument("--llm-model", default=os.environ.get("OPENAI_MODEL", ""))
    stage2.add_argument("--llm-batch-size", type=positive_int, default=DEFAULT_LLM_BATCH_SIZE)
    stage2.add_argument("--llm-max-items", type=nonnegative_int, default=0, help="Cap for debugging; 0 = evaluate ALL leads")
    stage2.add_argument("--llm-cache", help="Incremental cache file shared across runs")
    stage2.add_argument("--llm-timeout", type=positive_float, default=DEFAULT_LLM_TIMEOUT)
    stage2.add_argument("--llm-base-url", default=os.environ.get("OPENAI_BASE_URL", DEFAULT_LLM_BASE_URL))
    stage2.add_argument("--llm-api-key", default="")
    return parser


def load_ledger_items(args: argparse.Namespace) -> list[dict[str, Any]]:
    root = Path(args.root).resolve() if args.root else ROOT
    if args.ledger:
        payload = json.loads(Path(args.ledger).read_text(encoding="utf-8"))
        items = payload["items"]
    else:
        if str(root / "scripts") not in sys.path:
            sys.path.insert(0, str(root / "scripts"))
        from build_defect_ledger import build_ledger  # noqa: PLC0415

        items = build_ledger(root, include_source_proofs=True)["items"]
    if args.department:
        items = [i for i in items if i["department"] == args.department]
    return items


def prioritize_items(
    items: list[dict[str, Any]], args: argparse.Namespace, registry: NoiseRegistry | None = None
) -> tuple[list[dict[str, Any]], dict[str, Any]]:
    """Standalone pipeline: annotate + rank (+ optional rerank) over ledger items."""
    registry = registry if registry is not None else load_noise_registry(
        Path(args.root).resolve() if args.root else ROOT)
    llm = None
    if args.llm_rerank:
        llm = LlmReranker(
            model=args.llm_model,
            api_key=args.llm_api_key,
            base_url=args.llm_base_url,
            batch_size=args.llm_batch_size,
            max_items=args.llm_max_items,
            cache_path=args.llm_cache,
            timeout=args.llm_timeout,
        )
    prioritizer = ReviewPrioritizer(registry=registry, llm=llm)
    annotations = prioritizer.annotate(items)
    rows = []
    for item in items:
        row = {
            "id": item["id"],
            "department": item["department"],
            "queue": "review",
            "title": item.get("title_zh", ""),
            "citation": item.get("citation_zh", ""),
            "topic": item.get("topic_class", ""),
            "priority": item.get("priority", ""),
            "proof": bool(item.get("has_lean_proof")),
        }
        prioritizer.attach_row(row, annotations[item["id"]])
        rows.append(row)
    meta: dict[str, Any] = {"mode": "deterministic", "degraded": False, "llm": None}
    if args.llm_rerank:
        meta = prioritizer.rerank(rows, {i["id"]: i for i in items})
    rows.sort(key=prioritizer.row_sort_key)
    return rows, meta


def main(argv: list[str] | None = None) -> int:
    if not sys.stdout.isatty() and hasattr(sys.stdout, "reconfigure"):
        sys.stdout.reconfigure(encoding="utf-8")
    parser = build_parser()
    args = parser.parse_args(argv)
    root = Path(args.root).resolve() if args.root else ROOT
    registry = load_noise_registry(root)
    items = load_ledger_items(args)
    rows, meta = prioritize_items(items, args, registry=registry)
    shown = [r for r in rows if not (args.no_noise and r.get("noise"))]
    listed = shown[: args.top or None]
    noise_count = sum(1 for r in rows if r.get("noise"))
    registry_desc = registry.describe()
    if args.json:
        print(json.dumps({"prioritization": {**meta, "noise_folded": noise_count, "registry": registry_desc},
                          "total": len(rows), "items": listed}, ensure_ascii=False))
        return 0
    status = meta.get("llm", {}) or {}
    print(f"待复核线索优先级 · 共 {len(rows)} 条（降噪折叠 {noise_count} 条，不删除） · 列出 {len(listed)} 条")
    print(f"注册表 {registry_desc} · 排序模式 {meta['mode']}"
          + (f" · LLM {status.get('status')}（评估 {status.get('evaluated_fresh', 0)}，缓存 {status.get('cache_hits', 0)}，回退 {status.get('fallback_items', 0)}）" if status else ""))
    print("降噪与排序仅为分流辅助，不构成法律定性，不写入任何人工裁断字段。")
    for row in listed:
        flag = "【降噪折叠】" if row.get("noise") else ""
        print(f"\n{flag}{row['department']} · {row['citation']} · {row['id']}")
        print(f"待核主张　{row['title']}")
        tier_label = SOURCE_TIER_LABELS.get(row.get("source_tier"))
        level = f" · {tier_label}" if tier_label else ""
        print(f"排序分 {row['score']}{level} · {row['rank_reason']}")
        if row.get("noise"):
            print(f"降噪标注　{row['noise_reason']}")
        llm = row.get("llm_rerank")
        if isinstance(llm, dict) and llm.get("status") in {"ok", "cached"}:
            print(f"LLM 精排　T{llm.get('tier')} · {llm.get('one_line_reason')}")
            if llm.get("focus_question"):
                print(f"复核焦点　{llm.get('focus_question')}")
        elif isinstance(llm, dict) and llm.get("status"):
            print(f"LLM 精排　{llm.get('status')}（已回退确定性排序）")
    return 0


if __name__ == "__main__":
    sys.exit(main())
