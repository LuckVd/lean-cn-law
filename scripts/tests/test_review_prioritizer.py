"""Tests for the two-stage review prioritizer (tracking #3060).

Stage 1 must be deterministic, offline, and purely objective; stage 2 must cover
ALL leads in batches, cache incrementally, degrade gracefully, and never touch
human adjudication fields. The legacy expert-brief behavior must stay intact
when no prioritizer is requested.
"""

from __future__ import annotations

import contextlib
import io
import json
from pathlib import Path
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import export_expert_brief as brief_mod  # noqa: E402
import review_prioritizer as rp  # noqa: E402


def ledger_item(key, *, law="劳动合同法", topic="arithmetic_or_penalty_inversion",
                priority="high", proof=False, counterexample="", articles=(),
                channels=("national_semantic_300",), bucket="candidate_to_review",
                title="待核问题", summary="摘要", citation="《劳动合同法》第1条", **kw):
    channels = list(channels)
    return {**dict(
        id=f"national_semantic_300:{key}", primary_id=key, review_bucket=bucket,
        law=law, articles=list(articles), citation_zh=citation, department="社会法",
        topic_class=topic, topic_label_zh="示例专题", priority=priority,
        title_zh=title, summary_zh=summary, counterexample_zh=counterexample,
        quote="原文引用", has_lean_proof=proof, lean_files=[], lean_theorems=[],
        source_channels=channels,
    ), **kw}


def brief_row(item):
    return brief_mod.candidate(item, None)


def make_rows(items):
    return [brief_row(i) for i in items]


def data(*rows):
    return dict(edition="a" * 40, groups=[list(rows)])


def signal(key, slug):
    return dict(id=f"national_semantic_300:{key}", slug=slug, status="示例", as_of="2026-01-01",
                limits="仅示例", record="https://example.org/")


def registry_with(**overrides):
    registry = rp.NoiseRegistry()
    registry._add_law("合同法", "中华人民共和国合同法", {
        "kind": "subject_law_repealed", "law_full": "中华人民共和国合同法",
        "repealed_on": "2021-01-01", "repealed_by": "《中华人民共和国民法典》第1260条"})
    registry._add_interpretation("最高人民法院关于旧解释若干问题的规定", {
        "kind": "subject_interpretation_repealed", "repealed_on": "2023-09-01",
        "repealed_by": "《新解释》第29条", "ji_status": "repealed"})
    for key, value in overrides.items():
        setattr(registry, key, value)
    return registry


class FakeTransport:
    """Scripted OpenAI-compatible transport for offline stage-2 tests."""

    def __init__(self, reply=None, fail_times=0, error=TimeoutError("net down")):
        self.calls = []
        self.reply = reply
        self.fail_times = fail_times
        self.error = error

    def __call__(self, url, payload, api_key, timeout):
        self.calls.append(payload)
        if self.fail_times > 0:
            self.fail_times -= 1
            raise self.error
        batch = json.loads(payload["messages"][1]["content"].split("：\n", 1)[1])
        content = self.reply(batch) if self.reply else json.dumps({"items": [
            {"item_id": row["item_id"], "rerank_tier": 1 + (i % 3),
             "one_line_reason": f"理由 {row['item_id']}", "focus_question": "焦点"}
            for i, row in enumerate(batch)]}, ensure_ascii=False)
        return {"choices": [{"message": {"content": content}}]}


def stage2_prioritizer(items, llm):
    prioritizer = rp.ReviewPrioritizer(registry=rp.NoiseRegistry(), llm=llm)
    annotations = prioritizer.annotate(items)
    rows = make_rows(items)
    for row, item in zip(rows, items):
        prioritizer.attach_row(row, annotations[item["id"]])
    return prioritizer, rows


class NoiseAnnotationTests(unittest.TestCase):
    def test_repealed_law_is_annotated_with_evidence(self):
        registry = registry_with()
        reasons = rp.annotate_item(ledger_item("a", law="合同法", law_full=None), registry)
        self.assertEqual([r["kind"] for r in reasons], ["subject_law_repealed"])
        text = rp._noise_reason_text(reasons[0]["kind"], reasons[0])
        self.assertIn("2021-01-01", text)
        self.assertIn("民法典", text)

    def test_full_title_and_bracket_variants_match(self):
        registry = registry_with()
        for title in ("中华人民共和国合同法", "《合同法》", "中华人民共和国《合同法》 "):
            reasons = rp.annotate_item(ledger_item("a", law=title), registry)
            self.assertTrue(reasons, title)

    def test_substring_law_names_do_not_match(self):
        registry = registry_with()
        self.assertEqual(rp.annotate_item(ledger_item("a", law="劳动合同法"), registry), [])
        self.assertEqual(rp.annotate_item(ledger_item("a", law="保险法"), registry), [])

    def test_repealed_interpretation_and_offence_signals(self):
        registry = registry_with()
        ji = ledger_item("b", law="《最高人民法院关于旧解释若干问题的规定》")
        self.assertEqual(rp.annotate_item(ji, registry)[0]["kind"], "subject_interpretation_repealed")
        offence = ledger_item("c", law="刑法",
                              title="最高人民检察院关于构成嫖宿幼女罪主观上是否需要具备明知要件的解释")
        self.assertEqual(rp.annotate_item(offence, registry)[0]["kind"], "subject_offence_repealed")

    def test_human_adjudicated_buckets_fold(self):
        registry = rp.NoiseRegistry()
        confirmed = rp.annotate_item(ledger_item("d", bucket="confirmed"), registry)
        dismissed = rp.annotate_item(ledger_item("e", bucket="resolved_false_positive"), registry)
        self.assertEqual(confirmed[0]["kind"], "already_confirmed")
        self.assertEqual(dismissed[0]["kind"], "already_resolved_false_positive")

    def test_clean_item_stays_clean(self):
        self.assertEqual(rp.annotate_item(ledger_item("f"), registry_with()), [])


class Stage1RankingTests(unittest.TestCase):
    def test_score_components_are_objective_and_reason_readable(self):
        plain = ledger_item("a")
        score, reason = rp.score_item(plain)
        self.assertEqual(score, 3 + 1)  # topic weight + priority=high
        self.assertIn("高优先级线索", reason)
        rich = ledger_item("b", counterexample="算例：…", proof=True, articles=[92],
                           channels=("c1", "c2", "c3"))
        score, reason = rp.score_item(rich)
        self.assertEqual(score, 3 + 2 + 2 + 1 + 1 + 1)  # topic + counterexample + 3 channels + proof + articles + high
        for tag in ("多引擎交叉命中3路", "附具体反例", "有Lean证明记录", "条文定位明确"):
            self.assertIn(tag, reason)

    def test_practice_alert_adds_weight(self):
        base, _ = rp.score_item(ledger_item("a"))
        alert, reason = rp.score_item(ledger_item("a"), practice_alert=True)
        self.assertEqual(alert, base + 3)
        self.assertIn("实务初筛风险在案", reason)

    def test_order_is_stable_and_independent_of_input_order(self):
        items = [ledger_item(k, counterexample=f"c{index}") for index, k in enumerate("abcde")]
        prioritizer = rp.ReviewPrioritizer(registry=rp.NoiseRegistry())
        annotations = prioritizer.annotate(items)
        orders = []
        for permutation in (items, list(reversed(items)), items[2:] + items[:2]):
            rows = make_rows(permutation)
            for row, item in zip(rows, permutation):
                prioritizer.attach_row(row, annotations[item["id"]])
            rows.sort(key=prioritizer.row_sort_key)
            orders.append([row["id"] for row in rows])
        self.assertEqual(orders[0], orders[1])
        self.assertEqual(orders[0], orders[2])

    def test_noise_is_folded_last_without_deletion(self):
        registry = registry_with()
        items = [ledger_item("clean", counterexample="c", articles=[1]),
                 ledger_item("noise", law="合同法")]
        prioritizer = rp.ReviewPrioritizer(registry=registry)
        annotations = prioritizer.annotate(items)
        rows = make_rows(items)
        for row, item in zip(rows, items):
            prioritizer.attach_row(row, annotations[item["id"]])
        rows.sort(key=prioritizer.row_sort_key)
        self.assertFalse(rows[0]["noise"])
        self.assertTrue(rows[1]["noise"])
        self.assertIn("2021-01-01", rows[1]["noise_reason"])

    def test_fixed_id_breaks_ties(self):
        prioritizer = rp.ReviewPrioritizer(registry=rp.NoiseRegistry())
        items = [ledger_item(k) for k in ("b", "a", "c")]
        annotations = prioritizer.annotate(items)
        rows = make_rows(items)
        for row, item in zip(rows, items):
            prioritizer.attach_row(row, annotations[item["id"]])
        rows.sort(key=prioritizer.row_sort_key)
        self.assertEqual([row["id"] for row in rows],
                         [f"national_semantic_300:{k}" for k in ("a", "b", "c")])

    def test_source_tier_breaks_same_score_ties(self):
        """owner 拍板「先改1」：同分时全国人大法律 > 行政法规 > 司法解释 > 其他。"""
        prioritizer = rp.ReviewPrioritizer(registry=rp.NoiseRegistry())
        items = [
            ledger_item("ji1", channels=("ji_static_audit",)),
            ledger_item("adm1", channels=("admin_regs_z3",)),
            ledger_item("nat_mix", priority="standard",
                        channels=("national_semantic_300", "admin_regs_z3")),  # 交叉命中+1 恰抵掉 priority，与其余同分
            ledger_item("nat0", channels=("core_deep_audit",)),
            ledger_item("unk1", channels=("future_channel",)),
        ]
        annotations = prioritizer.annotate(items)
        rows = make_rows(items)
        for row, item in zip(rows, items):
            prioritizer.attach_row(row, annotations[item["id"]])
        tiers = {row["id"]: row["source_tier"] for row in rows}
        self.assertEqual(tiers, {
            "national_semantic_300:ji1": 3,
            "national_semantic_300:adm1": 2,
            "national_semantic_300:nat_mix": 1,  # 多通道就高不就低
            "national_semantic_300:nat0": 1,
            "national_semantic_300:unk1": 4,
        })
        rows.sort(key=prioritizer.row_sort_key)
        self.assertEqual([row["id"] for row in rows],
                         [f"national_semantic_300:{k}" for k in ("nat0", "nat_mix", "adm1", "ji1", "unk1")])
        # 同一条目在乱序输入下结果不变
        rows.reverse()
        rows.sort(key=prioritizer.row_sort_key)
        self.assertEqual([row["id"] for row in rows],
                         [f"national_semantic_300:{k}" for k in ("nat0", "nat_mix", "adm1", "ji1", "unk1")])


class Stage2MockLlmTests(unittest.TestCase):
    def _items(self, count=45):
        return [ledger_item(f"k{index:03d}", counterexample=f"c{index}",
                            articles=[index + 1]) for index in range(count)]

    def test_full_coverage_batching_never_truncates(self):
        items = self._items(45)
        transport = FakeTransport()
        prioritizer, rows = stage2_prioritizer(items, rp.LlmReranker(
            model="mock", api_key="k", batch_size=20, transport=transport, retry_delay=0))
        meta = prioritizer.rerank(rows, {i["id"]: i for i in items})["llm"]
        self.assertEqual(meta["requested"], 45)
        self.assertEqual([len(json.loads(c["messages"][1]["content"].split("：\n", 1)[1]))
                          for c in transport.calls], [20, 20, 5])
        self.assertEqual(meta["evaluated_fresh"], 45)
        self.assertEqual(meta["fallback_items"], 0)
        self.assertTrue(all(isinstance(row.get("llm_rerank"), dict)
                            and row["llm_rerank"]["status"] == "ok" for row in rows))
        clean = [row for row in sorted(rows, key=prioritizer.row_sort_key) if not row["noise"]]
        tiers = [row["llm_rerank"]["tier"] for row in clean]
        self.assertEqual(tiers, sorted(tiers))

    def test_cached_rows_keep_tier_in_sorting(self):
        """[P0] cached 条目必须保留 LLM tier：全缓存轮与增量轮顺序均与首轮一致。"""
        items = self._items(6)

        def reply(batch):
            entries = []
            for row in batch:
                tier = (sum(ord(c) for c in row["item_id"]) % 3) + 1  # per-id deterministic
                entries.append({"item_id": row["item_id"], "rerank_tier": tier,
                                "one_line_reason": f"理由 T{tier}", "focus_question": "焦点"})
            return json.dumps({"items": entries}, ensure_ascii=False)

        with tempfile.TemporaryDirectory() as td:
            cache = Path(td) / "cache.json"
            transport = FakeTransport(reply=reply)
            prioritizer = rp.ReviewPrioritizer(registry=rp.NoiseRegistry(), llm=rp.LlmReranker(
                model="mock", api_key="k", batch_size=6, cache_path=cache,
                transport=transport, retry_delay=0))
            annotations = prioritizer.annotate(items)

            def build_rows(source):
                anns = prioritizer.annotate(source)
                rows = make_rows(source)
                for row, item in zip(rows, source):
                    prioritizer.attach_row(row, anns[item["id"]])
                return rows

            rows = build_rows(items)
            prioritizer.rerank(rows, {i["id"]: i for i in items})
            tiers_by_id = {r["id"]: r["llm_rerank"]["tier"] for r in rows}
            self.assertNotEqual(len(set(tiers_by_id.values())), 1)  # mock tiers actually vary
            first_order = [r["id"] for r in sorted(rows, key=prioritizer.row_sort_key)]
            self.assertEqual(
                [tiers_by_id[r["id"]] for r in sorted(rows, key=prioritizer.row_sort_key)],
                sorted(tiers_by_id.values()))

            # 全缓存轮：cached 条目 tier 保留，顺序与首轮一致
            rows2 = build_rows(items)
            meta2 = prioritizer.rerank(rows2, {i["id"]: i for i in items})["llm"]
            self.assertEqual(meta2["cache_hits"], 6)
            rows2_sorted = sorted(rows2, key=prioritizer.row_sort_key)
            self.assertTrue(all(r["llm_rerank"]["status"] == "cached" for r in rows2_sorted))
            self.assertEqual([r["id"] for r in rows2_sorted], first_order)
            self.assertEqual([r["llm_rerank"]["tier"] for r in rows2_sorted], sorted(tiers_by_id.values()))

            # 增量轮：1 条 fresh ok + 5 条 cached，混合状态仍按 tier 升序且与首轮一致
            changed = json.loads(json.dumps(items))
            changed[2]["title_zh"] = "内容已变化的主张"
            transport2 = FakeTransport(reply=reply)
            prioritizer3 = rp.ReviewPrioritizer(registry=rp.NoiseRegistry(), llm=rp.LlmReranker(
                model="mock", api_key="k", batch_size=6, cache_path=cache,
                transport=transport2, retry_delay=0))
            rows3 = build_rows(changed)
            meta3 = prioritizer3.rerank(rows3, {i["id"]: i for i in changed})["llm"]
            self.assertEqual((meta3["cache_hits"], meta3["evaluated_fresh"]), (5, 1))
            rows3_sorted = sorted(rows3, key=prioritizer.row_sort_key)
            self.assertEqual([r["id"] for r in rows3_sorted], first_order)
            statuses = {r["llm_rerank"]["status"] for r in rows3_sorted}
            self.assertEqual(statuses, {"ok", "cached"})
            self.assertEqual([r["llm_rerank"]["tier"] for r in rows3_sorted], sorted(tiers_by_id.values()))

    def test_max_items_caps_only_for_debugging(self):
        items = self._items(10)
        transport = FakeTransport()
        prioritizer, rows = stage2_prioritizer(items, rp.LlmReranker(
            model="mock", api_key="k", batch_size=4, max_items=6,
            transport=transport, retry_delay=0))
        meta = prioritizer.rerank(rows, {i["id"]: i for i in items})["llm"]
        self.assertEqual(meta["requested"], 6)
        self.assertEqual(len(transport.calls), 2)

    def test_incremental_cache_hits_skip_network(self):
        items = self._items(8)
        with tempfile.TemporaryDirectory() as td:
            cache = Path(td) / "cache.json"
            transport = FakeTransport()
            prioritizer, rows = stage2_prioritizer(items, rp.LlmReranker(
                model="mock", api_key="k", batch_size=3, cache_path=cache,
                transport=transport, retry_delay=0))
            prioritizer.rerank(rows, {i["id"]: i for i in items})
            self.assertTrue(cache.is_file())
            saved = json.loads(cache.read_text(encoding="utf-8"))
            self.assertEqual(saved["prompt_version"], rp.PROMPT_VERSION)
            fresh_rows = make_rows(items)
            prioritizer.rerank(fresh_rows, {i["id"]: i for i in items})
            self.assertEqual(len(transport.calls), 3)  # unchanged: no new network calls
            self.assertTrue(all(row["llm_rerank"]["status"] == "cached" for row in fresh_rows))
            # mutating one item re-evaluates exactly that one
            changed = json.loads(json.dumps(items))
            changed[5]["title_zh"] = "内容已变化的主张"
            transport2 = FakeTransport()
            prioritizer2 = rp.ReviewPrioritizer(registry=rp.NoiseRegistry(), llm=rp.LlmReranker(
                model="mock", api_key="k", batch_size=3, cache_path=cache,
                transport=transport2, retry_delay=0))
            rows3 = make_rows(changed)
            for row, item in zip(rows3, changed):
                prioritizer2.attach_row(row, prioritizer2.annotate([item])[item["id"]])
            meta = prioritizer2.rerank(rows3, {i["id"]: i for i in changed})["llm"]
            self.assertEqual(meta["cache_hits"], 7)
            self.assertEqual(meta["evaluated_fresh"], 1)

    def test_cache_is_isolated_per_model(self):
        items = self._items(2)
        with tempfile.TemporaryDirectory() as td:
            cache = Path(td) / "cache.json"
            transport = FakeTransport()
            prioritizer, rows = stage2_prioritizer(items, rp.LlmReranker(
                model="model-a", api_key="k", batch_size=2, cache_path=cache,
                transport=transport, retry_delay=0))
            prioritizer.rerank(rows, {i["id"]: i for i in items})
            transport2 = FakeTransport()
            prioritizer_b, rows_b = stage2_prioritizer(items, rp.LlmReranker(
                model="model-b", api_key="k", batch_size=2, cache_path=cache,
                transport=transport2, retry_delay=0))
            meta = prioritizer_b.rerank(rows_b, {i["id"]: i for i in items})["llm"]
            self.assertEqual(meta["cache_hits"], 0)
            self.assertEqual(meta["evaluated_fresh"], 2)

    def test_invalid_json_degrades_to_stage1_without_crash(self):
        items = self._items(4)
        transport = FakeTransport(reply=lambda batch: "这不是 JSON")
        prioritizer, rows = stage2_prioritizer(items, rp.LlmReranker(
            model="mock", api_key="k", batch_size=2, transport=transport, retry_delay=0))
        fallback_order = sorted(rows, key=prioritizer.row_sort_key)
        meta = prioritizer.rerank(rows, {i["id"]: i for i in items})["llm"]
        self.assertTrue(meta["degraded"])
        self.assertEqual(meta["fallback_items"], 4)
        self.assertTrue(all(row["llm_rerank"]["status"] == "fallback" for row in rows))
        self.assertEqual(sorted(rows, key=prioritizer.row_sort_key), fallback_order)

    def test_network_failure_degrades_after_retry(self):
        items = self._items(2)
        transport = FakeTransport(fail_times=2)
        prioritizer, rows = stage2_prioritizer(items, rp.LlmReranker(
            model="mock", api_key="k", batch_size=2, transport=transport, retry_delay=0))
        meta = prioritizer.rerank(rows, {i["id"]: i for i in items})["llm"]
        self.assertEqual(len(transport.calls), 2)  # one retry, then give up
        self.assertTrue(meta["degraded"])
        self.assertEqual(meta["fallback_items"], 2)

    def test_missing_credentials_skip_stage2_silently(self):
        items = self._items(2)
        for kwargs in ({"model": "mock", "api_key": ""}, {"model": "", "api_key": "k"}):
            transport = FakeTransport()
            prioritizer, rows = stage2_prioritizer(items, rp.LlmReranker(
                batch_size=2, transport=transport, retry_delay=0, **kwargs))
            meta = prioritizer.rerank(rows, {i["id"]: i for i in items})["llm"]
            self.assertEqual(meta["status"], "skipped_missing_credentials")
            self.assertEqual(transport.calls, [])
            self.assertEqual([row for row in rows if "llm_rerank" in row], [])

    def test_partial_response_marks_only_missing_lead(self):
        items = self._items(2)
        def reply(batch):
            first = json.loads(json.dumps(batch))[0]
            return json.dumps({"items": [dict(first, rerank_tier=2, one_line_reason="理由")]},
                              ensure_ascii=False)
        transport = FakeTransport(reply=reply)
        prioritizer, rows = stage2_prioritizer(items, rp.LlmReranker(
            model="mock", api_key="k", batch_size=2, transport=transport, retry_delay=0))
        meta = prioritizer.rerank(rows, {i["id"]: i for i in items})["llm"]
        statuses = sorted(row["llm_rerank"]["status"] for row in rows)
        self.assertEqual(statuses, ["missing_from_response", "ok"])
        self.assertEqual(meta["evaluated_fresh"], 1)
        self.assertEqual(meta["fallback_items"], 1)
        self.assertTrue(meta["degraded"])
        self.assertEqual(meta["status"], "degraded_partial_response")

    def test_schema_violation_fails_the_batch(self):
        items = self._items(2)
        def reply(batch):
            return json.dumps({"items": [
                {"item_id": batch[0]["item_id"], "rerank_tier": 5,
                 "one_line_reason": "越界档位"}]}, ensure_ascii=False)
        transport = FakeTransport(reply=reply)
        prioritizer, rows = stage2_prioritizer(items, rp.LlmReranker(
            model="mock", api_key="k", batch_size=2, transport=transport, retry_delay=0))
        meta = prioritizer.rerank(rows, {i["id"]: i for i in items})["llm"]
        self.assertTrue(meta["degraded"])
        self.assertEqual(meta["fallback_items"], 2)

    def test_stray_ids_are_ignored_but_valid_entries_kept(self):
        content = json.dumps({"items": [
            {"item_id": "ghost:id", "rerank_tier": 1, "one_line_reason": "x"},
            {"item_id": "national_semantic_300:a", "rerank_tier": 2,
             "one_line_reason": "理由", "focus_question": "焦点"},
        ]}, ensure_ascii=False)
        parsed = rp.LlmReranker.parse_response(
            content, {"national_semantic_300:a", "national_semantic_300:b"})
        self.assertEqual(set(parsed), {"national_semantic_300:a"})
        fenced = rp.LlmReranker.parse_response(
            "```json\n" + content + "\n```", {"national_semantic_300:a"})
        self.assertEqual(fenced["national_semantic_300:a"]["tier"], 2)


class RedLineIsolationTests(unittest.TestCase):
    def test_allowlist_excludes_human_adjudication_fields(self):
        self.assertFalse(rp.ALLOWED_ROW_KEYS & rp.HUMAN_ADJUDICATION_FIELDS)

    def test_attach_row_drops_non_allowlisted_keys(self):
        row = {"id": "x", "decision": "human-verdict"}
        rp.ReviewPrioritizer.attach_row(row, {
            "score": 1, "rank_reason": "r", "noise": False, "noise_reason": None,
            "decision": "llm-verdict", "review_bucket": "confirmed"})
        self.assertEqual(row["decision"], "human-verdict")
        self.assertNotIn("review_bucket", row)
        self.assertEqual(row["score"], 1)

    def test_rerank_never_touches_decision_fields(self):
        items = [ledger_item("a"), ledger_item("b")]
        transport = FakeTransport()
        prioritizer, rows = stage2_prioritizer(items, rp.LlmReranker(
            model="mock", api_key="k", batch_size=1, transport=transport, retry_delay=0))
        for row in rows:
            row["decision"] = "人工裁断"
        prioritizer.rerank(rows, {i["id"]: i for i in items})
        self.assertTrue(all(row["decision"] == "人工裁断" for row in rows))
        written = {key for row in rows for key in row if key not in {
            "id", "department", "queue", "title", "citation", "topic", "reference_check",
            "priority", "proof", "proof_files", "theorems", "question_url", "practice",
            "practice_alert", "score", "rank_reason", "noise", "noise_reason",
            "source_tier", "decision"}}
        self.assertEqual(written, {"llm_rerank"})


class ExpertBriefIntegrationTests(unittest.TestCase):
    def _fixture(self):
        items = [ledger_item("noise1", law="合同法"),
                 ledger_item("mid", counterexample="c"),
                 ledger_item("top", counterexample="c", proof=True, articles=[7],
                             channels=("c1", "c2", "c3")),
                 ledger_item("plain", topic="stale_agency_name", priority="standard")]
        ledger = dict(items=items)
        portal = data(*(dict(id=i["primary_id"]) for i in items))
        return ledger, portal, items

    def test_default_behavior_unchanged_without_prioritizer(self):
        ledger, portal, items = self._fixture()
        original = json.dumps(brief_mod.brief(ledger, portal, {}), ensure_ascii=False, sort_keys=True)
        report = brief_mod.brief(ledger, portal, {})
        self.assertNotIn("prioritization", report)
        for row in report["items"]:
            for key in ("score", "rank_reason", "noise", "noise_reason", "source_tier", "llm_rerank"):
                self.assertNotIn(key, row)
        # replicate the legacy rank: (queue, not practice_alert, priority!=high, no proof, id)
        expected = sorted(report["items"], key=brief_mod.rank)
        self.assertEqual([r["id"] for r in report["items"]], [r["id"] for r in expected])
        self.assertEqual(original, json.dumps(brief_mod.brief(ledger, portal, {}), ensure_ascii=False, sort_keys=True))

    def test_prioritize_annotates_and_reorders_rows(self):
        ledger, portal, items = self._fixture()
        prioritizer = rp.ReviewPrioritizer(registry=registry_with())
        report = brief_mod.brief(ledger, portal, {}, prioritizer=prioritizer)
        self.assertTrue(report["prioritization"]["enabled"])
        self.assertEqual(report["prioritization"]["mode"], "deterministic")
        self.assertFalse(report["prioritization"]["degraded"])
        self.assertEqual(report["prioritization"]["noise_folded"], 1)
        rows = report["items"]
        self.assertTrue(rows[-1]["noise"])
        self.assertIn("民法典", rows[-1]["noise_reason"])
        self.assertEqual(rows[0]["id"], "national_semantic_300:top")
        for row in rows[:-1]:
            self.assertFalse(row["noise"])
        self.assertEqual(report["available"], report["matched"])
        self.assertEqual(report["counts"], brief_mod.brief(ledger, portal, {})["counts"])

    def test_queue_filter_limits_stage2_scope(self):
        """[P1] --queue 过滤必须发生在 LLM 调用之前：只发送选中队列的条目。"""
        items = [ledger_item("r1", counterexample="c"),
                 ledger_item("r2", counterexample="c"),
                 ledger_item("f1", topic="stale_agency_name", priority="standard")]
        ledger = dict(items=items)
        portal = data(*(dict(id=i["primary_id"]) for i in items))
        transport = FakeTransport()
        prioritizer = rp.ReviewPrioritizer(registry=rp.NoiseRegistry(), llm=rp.LlmReranker(
            model="mock", api_key="k", batch_size=10, transport=transport, retry_delay=0))
        report = brief_mod.brief(ledger, portal, {}, queue="review", prioritizer=prioritizer)
        sent_ids = set()
        for call in transport.calls:
            batch = json.loads(call["messages"][1]["content"].split("：\n", 1)[1])
            sent_ids.update(row["item_id"] for row in batch)
        self.assertEqual(sent_ids, {i["id"] for i in items[:2]})
        self.assertEqual(report["prioritization"]["llm"]["requested"], 2)
        self.assertEqual(report["prioritization"]["noise_folded"], 0)
        self.assertEqual(report["available"], 3)
        self.assertEqual(report["matched"], 2)

    def test_render_includes_new_lines_only_when_prioritized(self):
        ledger, portal, items = self._fixture()
        plain = "\n".join(brief_mod.render(brief_mod.brief(ledger, portal, {})))
        self.assertNotIn("排序分", plain)
        self.assertNotIn("降噪标注", plain)
        self.assertNotIn("优先级排序", plain)
        prioritizer = rp.ReviewPrioritizer(registry=registry_with())
        rendered = "\n".join(brief_mod.render(brief_mod.brief(ledger, portal, {}, prioritizer=prioritizer)))
        self.assertIn("优先级排序", rendered)
        self.assertIn("排序分", rendered)
        self.assertIn("降噪标注", rendered)
        self.assertIn("仅折叠沉底，不删除线索", rendered)

    def test_render_flags_degradation_when_llm_disabled(self):
        """[P2] 缺 Key 降级时纯文本头部必须明确提示降级并回退阶段1。"""
        ledger, portal, items = self._fixture()
        prioritizer = rp.ReviewPrioritizer(
            registry=rp.NoiseRegistry(),
            llm=rp.LlmReranker(model="mock", api_key="", transport=FakeTransport()))
        report = brief_mod.brief(ledger, portal, {}, prioritizer=prioritizer)
        self.assertTrue(report["prioritization"]["degraded"])
        rendered = "\n".join(brief_mod.render(report))
        self.assertIn("优先级排序", rendered)
        self.assertIn("已降级回退确定性排序", rendered)
        self.assertIn("API Key", rendered)

    def test_parser_defaults_keep_legacy_flags_only(self):
        parser = brief_mod.build_parser()
        args = parser.parse_args([])
        self.assertFalse(args.prioritize)
        self.assertFalse(args.llm_rerank)
        self.assertEqual(args.limit, 100)
        args = parser.parse_args(["--prioritize", "--limit", "5"])
        self.assertTrue(args.prioritize)
        self.assertEqual(args.limit, 5)
        with self.assertRaises(SystemExit):
            parser.parse_args(["--llm-batch-size", "0"])


class StandaloneModuleTests(unittest.TestCase):
    def test_prioritize_items_over_ledger_file(self):
        items = [ledger_item("a", counterexample="c", articles=[1]),
                 ledger_item("b", law="合同法"),
                 ledger_item("c", topic="punctuation_error", priority="standard")]
        with tempfile.TemporaryDirectory() as td:
            ledger_path = Path(td) / "ledger.json"
            ledger_path.write_text(json.dumps({"items": items}, ensure_ascii=False), encoding="utf-8")
            args = rp.build_parser().parse_args(["--ledger", str(ledger_path), "--top", "0", "--json"])
            rows, meta = rp.prioritize_items(items, args)
            self.assertEqual(meta["mode"], "deterministic")
            self.assertEqual([row["noise"] for row in rows], [False, False, True])
            self.assertEqual(rows[0]["id"], "national_semantic_300:a")

    def test_standalone_llm_rerank_is_wired_and_cached(self):
        items = [ledger_item("a", counterexample="c", articles=[1]),
                 ledger_item("b", counterexample="c")]
        with tempfile.TemporaryDirectory() as td:
            ledger_path = Path(td) / "ledger.json"
            ledger_path.write_text(json.dumps({"items": items}, ensure_ascii=False), encoding="utf-8")
            cache_path = Path(td) / "cache.json"
            transport = FakeTransport()
            original = rp.LlmReranker._default_transport
            rp.LlmReranker._default_transport = staticmethod(transport)
            try:
                argv = ["--ledger", str(ledger_path), "--top", "0", "--llm-rerank",
                        "--llm-model", "mock", "--llm-api-key", "test-key",
                        "--llm-cache", str(cache_path),
                        "--llm-batch-size", "1", "--json"]
                with contextlib.redirect_stdout(io.StringIO()):
                    out = rp.main(argv)
            finally:
                rp.LlmReranker._default_transport = original
            self.assertEqual(out, 0)
            self.assertEqual(len(transport.calls), 2)
            self.assertTrue(cache_path.is_file())

    def test_parser_validates_bounds(self):
        parser = rp.build_parser()
        args = parser.parse_args(["--llm-batch-size", "5", "--llm-max-items", "1"])
        self.assertEqual((args.llm_batch_size, args.llm_max_items), (5, 1))
        with self.assertRaises(SystemExit):
            parser.parse_args(["--top", "-1"])
        with self.assertRaises(SystemExit):
            parser.parse_args(["--llm-max-items", "-2"])
        with self.assertRaises(SystemExit):
            parser.parse_args(["--llm-batch-size", "0"])
        with self.assertRaises(SystemExit):
            parser.parse_args(["--llm-timeout", "0"])


class RegistryLoadingTests(unittest.TestCase):
    def test_live_repo_registry_loads_deterministic_sources(self):
        registry = rp.load_noise_registry()
        self.assertTrue(registry.sources)
        self.assertGreaterEqual(len(registry.laws), 60)  # short + full aliases of 31 statutes
        self.assertGreaterEqual(len(registry.interpretations), 100)
        self.assertEqual(registry.unavailable, [])
        repealed = registry.laws.get(rp.normalize_title("合同法"))
        self.assertEqual(repealed["repealed_on"], "2021-01-01")
        unknown = rp.NoiseRegistry()
        self.assertEqual(rp.annotate_item(ledger_item("x"), unknown), [])

    def test_empty_registry_still_ranks(self):
        prioritizer = rp.ReviewPrioritizer(registry=rp.NoiseRegistry())
        annotations = prioritizer.annotate([ledger_item("a")])
        self.assertFalse(annotations["national_semantic_300:a"]["noise"])
        self.assertGreaterEqual(annotations["national_semantic_300:a"]["score"], 0)


if __name__ == "__main__":
    unittest.main()
