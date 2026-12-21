"""Find or refresh display-only original-text labels in formalized_article commands."""

import argparse
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
from sync_registry import is_semantics_test

TAG = "-- AI 层级原文："


CONTENT_ROLES = {"NOUN", "PROPN", "VERB", "ADJ", "NUM"}
STRUCTURAL_ROLES = {"ADP", "ADV", "AUX", "CCONJ", "SCONJ", "DET", "PART"}


def run_article_layer_parser(manifest: Path, env, *, include_style=False):
    driver = manifest.with_name("ArticleLayerDriver.lean")
    driver.write_text("import CnLawNormVerify.ArticleLayers\n#articleLayers\n", encoding="utf-8")
    compiled = subprocess.run(
        ["lake", "build", "CnLawNormVerify.ArticleLayers"],
        cwd=ROOT, capture_output=True, text=True, encoding="utf-8", env=env,
    )
    if compiled.returncode:
        return compiled
    return subprocess.run(
        ["lake", "env", "lean", str(driver)],
        cwd=ROOT, capture_output=True, text=True, encoding="utf-8",
        env={**env, "CNLAW_ARTICLE_LAYER_INPUT": str(manifest),
             "CNLAW_ARTICLE_STYLE": "1" if include_style else "0"},
    )


def report_coverage_inventory(data: dict, *, strict: bool = False) -> None:
    """Inventory all authored articles without claiming semantic completeness."""
    count = unresolved = affected = inherited = 0
    for file, commands in data.items():
        source = Path(file)
        label = source.relative_to(ROOT) if source.is_relative_to(ROOT) else source
        for command in commands:
            count += 1
            rows = command["bareLeaves"]
            content = sum(row["role"] in CONTENT_ROLES for row in rows)
            structural = sum(row["role"] in STRUCTURAL_ROLES for row in rows)
            inherit = sum(row["role"] in CONTENT_ROLES and
                          row.get("reason") == "unverified-inheritance" for row in rows)
            inherited += inherit
            unresolved += content
            affected += bool(content)
            print(f'{label}:{command["start"]}: {command["article"]}: '
                  f'待核绑定 {content} 处（其中 {inherit} 处待验证继承），待核结构作用 {structural} 处')
    if not count:
        raise SystemExit("No formalized_article declarations found; cannot inventory coverage.")
    print(f"{count} formalized_article declarations inventoried. "
          "No article is certified by this structural inventory.")
    if strict and unresolved:
        raise SystemExit(
            f"Semantic coverage blocked: {affected}/{count} articles have {unresolved} "
            f"material source nodes awaiting a binding or verified inherited model; "
            f"{inherited} explicitly request inheritance. "
            "Run --bindings for source locations. These findings are unresolved, "
            "not a claim that every node needs a separate model.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("paths", type=Path, nargs="*", help="default: all tracked Lean sources")
    parser.add_argument("--fix", action="store_true", help="refresh generated comments only")
    parser.add_argument("--bindings", action="store_true",
                        help="list nodes with spelling/POS but no direct formal binding")
    parser.add_argument("--reject-unbound-content", action="store_true",
                        help="fail on unresolved content-word findings after review")
    parser.add_argument("--coverage-inventory", action="store_true",
                        help="inventory every formalized article without claiming it passed")
    parser.add_argument("--require-coverage", action="store_true",
                        help="fail the repository structural gate on unreviewed material nodes")
    args = parser.parse_args()
    args.coverage_inventory = args.coverage_inventory or args.require_coverage
    if args.require_coverage and args.paths:
        parser.error("required repository coverage cannot be restricted to selected paths")
    if args.fix and (args.bindings or args.reject_unbound_content or args.coverage_inventory):
        parser.error("binding audits never edit source")
    if args.coverage_inventory and (args.bindings or args.reject_unbound_content):
        parser.error("choose the inventory or the detailed binding audit")
    pathspec = "CnLaw/**/*.lean" if args.coverage_inventory else "*.lean"
    paths = args.paths
    if not paths:
        listed = subprocess.check_output(
            ["git", "ls-files", "-z", "-co", "--exclude-standard", "--", pathspec], cwd=ROOT)
        paths = sorted(path for p in set(listed.split(b"\0"))
                       if p and (path := ROOT / os.fsdecode(p)).is_file()
                       and not is_semantics_test(path, ROOT))

    candidates = {}
    for path in paths:
        lines = path.read_text(encoding="utf-8").splitlines(keepends=True)
        if any("formalized_article" in line for line in lines):
            candidates[str(path.resolve())] = lines
    if not candidates:
        if args.coverage_inventory:
            raise SystemExit("No formalized_article source files found.")
        print("Reviewed 0 formalized_article commands (non-blocking).")
        return
    with tempfile.TemporaryDirectory() as directory:
        manifest = Path(directory) / "files.txt"
        manifest.write_text("\n".join(candidates), encoding="utf-8")
        parsed = run_article_layer_parser(manifest, os.environ)
        if parsed.returncode:
            raise SystemExit(parsed.stdout + parsed.stderr)
        data = parsed.stdout
    if args.coverage_inventory:
        report_coverage_inventory(json.loads(data), strict=args.require_coverage)
        return
    if args.bindings or args.reject_unbound_content:
        bare_content = bare_structure = 0
        for file, commands in json.loads(data).items():
            source = Path(file)
            label = source.relative_to(ROOT) if source.is_relative_to(ROOT) else source
            for command in commands:
                for row in command["bareLeaves"]:
                    role = row["role"]
                    if role in CONTENT_ROLES:
                        bare_content += 1
                        detail = ("实质词叶：已请求从句法推导，尚未经模型核验"
                                  if row.get("reason") == "unverified-inheritance" else
                                  "实质词叶：无直接模型绑定，核对是否由短语承载")
                    elif role in STRUCTURAL_ROLES:
                        bare_structure += 1
                        detail = "结构词叶：核对作用域及所属关系"
                    else:
                        continue
                    owner = (f' ｜ 上层 {row["ownerLine"]}：{row["ownerText"]}'
                             if row.get("ownerText") else "")
                    windows = "".join(
                        f' ｜ 沿革 {window["from"]}' +
                        (f' 至 {window["through"]}' if window["through"] else " 起")
                        for window in row.get("versionWindows", []))
                    print(f'{label}:{row["line"]}: {detail} [{role}] {row["quotation"]}{owner}{windows}')
        print(f"Direct bindings not found: {bare_content} content and {bare_structure} structural leaves. "
              "Review phrase coverage and rule consumption separately.")
        if args.reject_unbound_content and bare_content:
            raise SystemExit(1)
        return
    articles = labels = 0
    for file, commands in json.loads(data).items():
        source = Path(file)
        label = source.relative_to(ROOT) if source.is_relative_to(ROOT) else source
        lines = candidates[file]
        existing, wanted = set(), {}
        for command in commands:
            articles += 1
            existing.update(i for i in range(command["start"] - 1, command["end"])
                            if lines[i].lstrip().startswith(TAG))
            for row in command["layers"]:
                i = row["line"] - 1
                quote = row["quotation"]
                if not quote or i in wanted:
                    print(f"ADVISORY {label}:{i + 1}: 无法生成唯一、非空的层级原文标注")
                    continue
                ws = re.match(r"[ \t]*", lines[i]).group()
                wanted[i] = f'{ws}{TAG}{row["role"]}｜{quote}\n'
        for i, expected in sorted(wanted.items()):
            if lines[i - 1] != expected:
                print(f"ADVISORY {label}:{i + 1}: "
                      f"原文标注缺失或过时：{expected.strip()[len(TAG):]}")
        for i in sorted(existing - {i - 1 for i in wanted}):
            print(f"ADVISORY {label}:{i + 1}: 孤立的层级原文标注：只标句子和短语，词叶不需此注释")
        labels += len(wanted)
        if args.fix and wanted:
            # Keep prose outside macro commands, including the first sentence's label.
            generated = existing | {i - 1 for i in wanted if lines[i - 1].lstrip().startswith(TAG)}
            output = []
            for i, line in enumerate(lines):
                if i in wanted:
                    output.append(wanted[i])
                if i not in generated:
                    output.append(line)
            source.write_text("".join(output), encoding="utf-8")
    print(f"Reviewed {labels} sentence and phrase labels in {articles} "
          "formalized_article commands (non-blocking).")


if __name__ == "__main__":
    main()
