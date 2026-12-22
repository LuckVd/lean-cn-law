"""Check formal sentence addresses against each registered independent archive."""
from __future__ import annotations

import argparse
from collections import defaultdict
import json
from pathlib import Path
import runpy
import shutil
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "scripts"))

from verification.check_architecture_imports import formalized_modules
from verification.verify import lean_cmd


def formal_rows(modules: list[str], law: str | None, articles: list[str]) -> list[dict]:
    imports = "\n".join(f"import {module}" for module in modules)
    selected_law = "none" if law is None else "(some " + json.dumps(law, ensure_ascii=False) + ")"
    selected_articles = ", ".join(json.dumps(article, ensure_ascii=False) for article in articles)
    driver = f"""import CnLaw.Syntax.SentenceSource
{imports}
open CnLaw CnLaw.Syntax Lean
set_option maxRecDepth 8192 in
set_option maxHeartbeats 9000000 in
#eval show MetaM Unit from do
  let selectedLaw : Option String := {selected_law}
  let selectedArticles : List String := [{selected_articles}]
  let env ← getEnv
  let mut rows : Array Json := #[]
  for idx in [:env.header.moduleNames.size] do
    for decl in articleProjectionTag.ext.getModuleEntries env idx do
      let article ← Meta.evalExpr ArticleProjection (mkConst ``ArticleProjection) (mkConst decl)
      let some first := article.sentences.head?
        | throwError "Empty formal article projection {{decl}}"
      let .registered law := first.source.provision.law
        | throwError "Unregistered law in {{decl}}"
      unless selectedLaw.all (· == law) do continue
      unless selectedArticles.isEmpty || article.sentences.any
          (fun row => selectedArticles.contains row.source.provision.article.key) do continue
      let some sources := article.sentenceSources?
        | throwError "Invalid or duplicate sentence sources in {{decl}}"
      let some located := article.locatedSources?
        | throwError "Missing, foreign or repeated node address in {{decl}}"
      for (sentence, projected) in sources.zip article.sentences do
        let provision := sentence.source.provision
        let position := sentence.address
        unless selectedArticles.isEmpty || selectedArticles.contains provision.article.key do continue
        unless provision.law == .registered law do
          throwError "Foreign sentence source in {{decl}} at {{position}}"
        let items := located.filterMap fun row => do
          let .sentence paragraph ordinal path := row.position | none
          guard (!path.isEmpty && row.source.provision.edition == provision.edition &&
            row.source.provision.article == provision.article &&
            paragraph == provision.paragraph && ordinal == sentence.ordinal)
          return (path, row.source.quotation)
        let printedGroups := if items.isEmpty then [] else
          projected.tree.subtrees.map fun node => node.children.map (String.join ∘ Tree.tokens)
        rows := rows.push (Json.mkObj [
          ("law", toJson law), ("article", toJson provision.article.key), ("edition", toJson provision.edition),
          ("paragraph", toJson provision.paragraph), ("ordinal", toJson sentence.ordinal),
          ("quotation", toJson sentence.source.quotation), ("item_groups", toJson printedGroups),
          ("item_sources", toJson items)])
  IO.println (toJson rows).compress
"""
    command = ["lake", "env", "lean", "--stdin"]
    if not shutil.which("lake"):
        command = lean_cmd("lake env lean --stdin")
    completed = subprocess.run(
        command, cwd=ROOT, input=driver, stdout=subprocess.PIPE,
        text=True, encoding="utf-8", check=False,
    )
    if completed.returncode:
        raise ValueError(f"Cannot export declared sources ({completed.returncode}): {completed.stdout.strip()}")
    return json.loads(completed.stdout)


def verify_positions(rows, projects, archive) -> tuple[int, int]:
    formal = defaultdict(dict)
    formal_items = {}
    formal_item_sources = {}
    expected_item_sources = defaultdict(dict)
    for row in rows:
        key = row["article"], row["edition"], row["paragraph"]
        ordinal = row["ordinal"]
        if ordinal in formal[key]:
            raise ValueError(f"Duplicate declared sentence address {key}[{ordinal}]")
        formal[key][ordinal] = row["quotation"]
        if "item_groups" in row:
            formal_items[key, ordinal] = row["item_groups"]
        if row.get("item_sources"):
            formal_item_sources[key, ordinal] = row["item_sources"]

    expected = set()
    for article in projects:
        for edition in archive(article):
            for paragraph in edition["paragraphs"]:
                key = article, edition["edition"], paragraph["address"]
                if key in expected:
                    raise ValueError(f"Duplicate archive paragraph address {key}")
                expected.add(key)
                sentences = paragraph["sentences"]
                if not sentences:
                    raise ValueError(f"No independent sentence boundaries registered for {key}")
                wanted = dict(enumerate(sentences, start=1))
                actual = formal.get(key, {})
                if actual != wanted:
                    positions = sorted(set(actual) | set(wanted))
                    mismatches = [number for number in positions if actual.get(number) != wanted.get(number)]
                    raise ValueError(f"Source mismatch at {key}, sentence positions {mismatches}")
            for group in edition.get("numbered_groups", ()):
                key = (article, edition["edition"], group["paragraph"])
                sentence = key, group["sentence"]
                items = group["items"]
                groups = formal_items.get(sentence, [])
                if groups.count(items) != 1:
                    raise ValueError(f"Numbered items at {sentence} do not match a unique formal child group")
                parent = group.get("path", [])
                for number, text in enumerate(items, 1):
                    item_path = (*parent, number)
                    if item_path in expected_item_sources[sentence]:
                        raise ValueError(f"Duplicate archive item address at {sentence}{item_path}")
                    expected_item_sources[sentence][item_path] = text
    for sentence in formal_item_sources.keys() | expected_item_sources.keys():
        items = formal_item_sources.get(sentence, [])
        actual = {tuple(path): text for path, text in items}
        if len(actual) != len(items) or actual != expected_item_sources.get(sentence, {}):
            raise ValueError(f"Declared item addresses at {sentence} do not match the archive")
    if extra := set(formal) - expected:
        raise ValueError(f"Unexpected formal sentence parents: {sorted(extra)}")
    return len(formal), len(rows)


def archive_reader(path: Path):
    sys.path.insert(0, str(path.parent))
    try:
        return runpy.run_path(str(path))["sentence_source_evidence"]
    finally:
        sys.path.pop(0)


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--law", help="select one registered law by its corpus identifier")
    parser.add_argument("--article", action="append",
                        help="check selected articles of one law; repeat for multiple articles")
    args = parser.parse_args(argv)
    records = json.loads((ROOT / "corpus/manifest.json").read_text(encoding="utf-8"))
    adapters = {}
    for record in records.get("archived_texts", ()):
        law = record["law_id"]
        adapter = (ROOT / record["local_file"]).parent / "archive_addresses.py"
        if not adapter.is_file():
            continue
        if law in adapters and adapters[law] != adapter:
            raise ValueError(f"More than one source concordance adapter registered for {law}")
        adapters[law] = adapter
    if args.law and args.law not in adapters:
        parser.error(f"no archived address adapter for law {args.law}")
    if args.article and not args.law and len(adapters) == 1:
        args.law = next(iter(adapters))
    if args.article and not args.law:
        parser.error("--article requires --law when multiple laws have archived address adapters")

    modules = formalized_modules(ROOT)
    if not modules:
        raise ValueError("No formal article modules found")
    rows = formal_rows(modules, args.law, args.article or [])
    by_law = defaultdict(list)
    for row in rows:
        by_law[row["law"]].append(row)
    if not by_law:
        raise ValueError("No formal sentence source in the selected scope")
    for law, law_rows in sorted(by_law.items()):
        projects = {row["article"] for row in law_rows}
        if args.article and (missing := set(args.article) - projects):
            parser.error(f"no formal article for {law}: {', '.join(map(str, sorted(missing)))}")
        if law not in adapters:
            raise ValueError(f"Formal source audit needs addressable archive data for {law}")
        archive = archive_reader(adapters[law])
        paragraphs, sentences = verify_positions(law_rows, projects, archive)
        print(f"{law} sentence sources: {len(projects)} articles, {paragraphs} edition-local "
              f"paragraphs, {sentences} sentences; exact archive concordance and unique addresses.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
