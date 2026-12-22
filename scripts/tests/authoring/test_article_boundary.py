"""Author and CI boundary for production article commands."""
import sys
from contextlib import redirect_stderr
from io import StringIO
from unittest.mock import patch
import os
import json
import subprocess
import tempfile
from pathlib import Path
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "verification"))
from verification.article_boundary import ROOT, fingerprint, violations, outside_commands
from verification import check_article_style

CHAPTER = "CnLaw/Semantics/ExampleLaw/1-Intro/"


class ArticleBoundary(unittest.TestCase):
    def test_collection_link_stays_on_its_direct_parent(self):
        fixture = ROOT / "tests/fixtures/authoring/syntax/AuthorMinimalArticle.lean"
        source = fixture.read_text(encoding="utf8")
        marker = '      | CCONJ "&"'
        self.assertEqual(source.count(marker), 1)
        with tempfile.TemporaryDirectory() as folder:
            candidate = Path(folder) / "Link.lean"
            for header, expected in [("| NOUN collect members", 0),
                                     ("| NOUN collect members collect other", 1),
                                     # A grammatical link needs no collection, but it cannot
                                     # substitute for the explicit typed output tested below.
                                     ("| NOUN", 0)]:
                candidate.write_text(source.replace("| NOUN collect members", header), encoding="utf8")
                result = subprocess.run([sys.executable, "scripts/verification/article_layer_advisory.py",
                                         "--bindings", str(candidate)], cwd=ROOT, text=True,
                                        capture_output=True, check=True)
                self.assertEqual(result.stdout.count("[CCONJ] &"), expected, result.stdout)
                if header == "| NOUN":
                    check = subprocess.run(["lake", "env", "lean", str(candidate)], cwd=ROOT,
                                           capture_output=True, text=True)
                    self.assertNotEqual(check.returncode, 0)
                    self.assertIn("Invalid field `members`", check.stdout)
            shared = source.replace(marker, marker + '\n      | NOUN "head"')
            candidate.write_text(shared, encoding="utf8")
            report = subprocess.run([sys.executable, "scripts/verification/article_layer_advisory.py",
                                     "--bindings", str(candidate)], cwd=ROOT, text=True,
                                    capture_output=True, check=True)
            self.assertIn("[CCONJ] &", report.stdout)
            nested = source.replace(marker, '      | NOUN .adjunction\n  ' + marker)
            candidate.write_text(nested, encoding="utf8")
            result = subprocess.run([sys.executable, "scripts/verification/article_layer_advisory.py",
                                     "--bindings", str(candidate)], cwd=ROOT, text=True,
                                    capture_output=True, check=True)
            self.assertIn("[CCONJ] &", result.stdout)
            result = subprocess.run(["lake", "env", "lean", str(candidate)], cwd=ROOT,
                                    capture_output=True, text=True)
            self.assertNotEqual(result.returncode, 0)
            self.assertIn("expected one initial member", result.stdout)
            marker = '      | CCONJ "+",'
            self.assertEqual(source.count(marker), 1)
            misplaced = source.replace(marker, '      | NOUN .adjunction\n  ' + marker)
            candidate.write_text(misplaced, encoding="utf8")
            result = subprocess.run(["lake", "env", "lean", str(candidate)], cwd=ROOT,
                                    capture_output=True, text=True)
            self.assertNotEqual(result.returncode, 0)
            self.assertIn("expected a direct conjunct", result.stdout)

    def test_modifier_does_not_borrow_an_ancestor_attachment(self):
        source = (ROOT / "tests/fixtures/authoring/syntax/AuthorMinimalArticle.lean").read_text(encoding="utf8")
        marker = '        | ADP "of"'
        self.assertEqual(source.count(marker), 1)
        nested = source.replace(marker, '        | NOUN\n  ' + marker)
        with tempfile.TemporaryDirectory() as folder:
            path = Path(folder) / "Modifier.lean"
            for text, count in [(source, 0), (nested, 1)]:
                path.write_text(text, encoding="utf8")
                report = subprocess.run([sys.executable, "scripts/verification/article_layer_advisory.py",
                                         "--bindings", str(path)], cwd=ROOT, text=True,
                                        capture_output=True, check=True)
                self.assertEqual(report.stdout.count("[ADP] of"), count, report.stdout)
                result = subprocess.run(["lake", "env", "lean", str(path)], cwd=ROOT,
                                        capture_output=True, text=True)
                if count:
                    self.assertNotEqual(result.returncode, 0)
                    self.assertIn("qualified.components", result.stdout)
                else:
                    self.assertEqual(result.returncode, 0, result.stdout)

    def test_legacy_is_exact_and_single_use(self):
        row = dict(path="A.lean", line=12, command="def old := 1")
        legacy = {row["path"]: [fingerprint(row)]}
        self.assertEqual(list(violations([row], legacy)), [])
        for extra in [row, dict(row, path="B.lean"), dict(row, command="def old := 2"),
                      dict(row, command="attribute [legal_model] a")]:
            with self.subTest(extra=extra):
                self.assertEqual(len(list(violations([row, extra], legacy))), 1)

    def test_real_commands_and_embedded_comments(self):
        subprocess.run(["lake", "build", "CnLawNormVerify.ArticleBoundary"], cwd=ROOT, check=True)
        driver = r'''import CnLawNormVerify.ArticleBoundary
#eval show Lean.CoreM Unit from do
  let source := "import CnLaw.Syntax.Article\nformalized_article exampleArticle retained_from .first where\n  | S registration source 1 \"1\"\n    | NOUN \"登记\"\n"
  for (name, preText, postText) in [("valid", "", "\n/- def fake := 1 -/"),
      ("model", "private def stray := 1\n", ""),
      ("annotation", "", "\nattribute [legal_model] registration"),
      ("plainType", "", "\ninductive Kind where | token"),
      ("typedAlias", "", "\nabbrev Shape : Type := Nat"),
      ("modelAlias", "", "\nabbrev oldModel := 42"),
      ("markedType", "", "\n@[legal_model] inductive BadType where | one"),
      ("wrapper", "", "\nopen Lean in\ndef stray := 1"),
      ("finiteBudget", "set_option maxHeartbeats 900000 in\n", ""),
      ("nestedBudget", "set_option maxRecDepth 4096 in\nset_option maxHeartbeats 900000 in\n", ""),
      ("unlimitedBudget", "set_option maxHeartbeats 0 in\n", ""),
      ("hiddenDefinition", "", "\nset_option maxHeartbeats 900000 in\ndef stray := 1")] do
    CnLawNormVerify.ArticleBoundary.inspect name (source.replace "formalized_article exampleArticle" (preText ++ "formalized_article exampleArticle") ++ postText)
'''
        result = subprocess.run(["lake", "env", "lean", "--stdin"], input=driver, cwd=ROOT,
                                stdout=subprocess.PIPE, encoding="utf-8", check=True)
        self.assertEqual([json.loads(line)["path"] for line in result.stdout.splitlines()],
                         ["model", "annotation", "modelAlias", "markedType", "wrapper", "unlimitedBudget", "hiddenDefinition"])

    def test_commit_and_ci_reject_handwritten_model_attributes_only_in_articles(self):
        with tempfile.TemporaryDirectory() as folder:
            root = Path(folder)
            subprocess.run(["git", "init", "--quiet", folder], check=True)

            def git(*args):
                return subprocess.check_output(
                    ["git", "-c", "user.name=Fixture", "-c", "user.email=fixture@example.com", *args],
                    cwd=root, encoding="utf-8",
                ).strip()

            def audit(*args):
                stderr = StringIO()
                with patch.object(check_article_style, "ROOT", root), \
                        patch.object(sys, "argv", ["check_article_style.py", *args]), redirect_stderr(stderr):
                    result = check_article_style.main()
                return result, stderr.getvalue()

            chapter = root / CHAPTER
            chapter.mkdir(parents=True)
            legacy = chapter / "Legacy.lean"
            article = chapter / "New.lean"
            legacy.write_text('import CnLaw.Syntax.Article\n@[legal_model] def old := true\n', encoding="utf-8")
            git("add", "--", str(legacy))
            self.assertEqual(audit()[0], 0)
            git("commit", "--quiet", "-m", "Fixture legacy source")
            base = git("rev-parse", "HEAD")
            article.write_text(
                'import CnLaw.Syntax.Article\n'
                'formalized_article fixture retained_from .first where\n'
                '  | S sample source 1 "1"\n    | NOUN "甲"\n'
                '    | CCONJ "和" => (ClauseTree.word { explanation := "旧包装", value := .fromSyntax })\n'
                '    | CCONJ "或", { explanation := "节点注记", value := .fromSyntax }\n'
                '    | PART "的" through .first => ClauseTree.word { explanation := "分版", value := .fromSyntax }\n'
                '    | NOUN "乙" => use_term earlier.term => ClauseTree.word { explanation := "术语", value := .fromSyntax }\n'
                '@[simp, legal_model] inductive OldCategory where | example\n'
                'open Lean in\nattribute [local legal_auxiliary "legacy"] OldCategory\n'
                'attribute [-legal_model] OldCategory\n'
                '/- attribute [legal_auxiliary "comment"] OldCategory -/\n',
                encoding="utf-8",
            )
            git("add", "--", str(article))
            stage_status, stage_error = audit()
            git("commit", "--quiet", "-m", "Fixture invalid article")
            ci_status, ci_error = audit("--base", base)
            self.assertEqual((stage_status, ci_status), (1, 1))
            self.assertEqual(stage_error, ci_error)
            self.assertEqual(stage_error.count("handwritten legal_model attribute"), 2, stage_error)
            self.assertEqual(stage_error.count("handwritten legal_auxiliary attribute"), 1, stage_error)
            self.assertEqual(stage_error.count("redundant ClauseTree.word wrapper"), 2, stage_error)
            self.assertIn("keep the edition range and inherit the relation with []", stage_error)

    def test_author_source_accepts_coordinates_only(self):
        subprocess.run(["lake", "build", "CnLaw.Syntax.Article"], cwd=ROOT, check=True)
        for source in ["(default : Nat)", '.first 7 "1"']:
            with self.subTest(source=source):
                driver = (
                    "import CnLaw.Syntax.Article\n"
                    "formalized_article sample retained_from .first where\n"
                    f"  | S phrase source {source}\n"
                    '    | NOUN "甲"\n'
                )
                result = subprocess.run(["lake", "env", "lean", "--stdin"], input=driver, cwd=ROOT,
                                        encoding="utf-8", capture_output=True)
                self.assertNotEqual(result.returncode, 0)
                self.assertIn("expected articleSourceParagraph or numeral", result.stdout)

    def test_adjacent_query_cannot_hide_in_an_unmarked_file(self):
        with tempfile.TemporaryDirectory() as folder:
            root = Path(folder)
            paths = []
            example = root / CHAPTER / "001-Fixture.lean"
            example.parent.mkdir(parents=True)
            example.write_text("import CnLaw.Syntax.Article\nformalized_article demo where\n", encoding="utf8")
            for directory in (CHAPTER, "CnLaw/Semantics/Shared/"):
                for name, body in [("002-Query", "def querySocial := publicManagement.managementInputsFor"),
                                   ("Imports", "-- no commands")]:
                    path = directory + name + ".lean"
                    paths.append(path)
                    (root / path).parent.mkdir(exist_ok=True, parents=True)
                    (root / path).write_text("import Init\nnamespace Fixture\n" + body + "\nend Fixture\n")
            rows = outside_commands(paths, root)
            self.assertEqual([(r["path"], r["line"]) for r in rows],
                             [(CHAPTER + "002-Query.lean", 3)])

    def test_production_requires_indented_subtrees(self):
        with tempfile.TemporaryDirectory() as folder:
            root = Path(folder)
            path = CHAPTER + "Fixture.lean"
            (root / path).parent.mkdir(parents=True)
            lines = [
                "| ([node_version retained_from .amended2004 => hidden])",
                "| ((| NOUN\n        | ADJ \"平等\"))",
                "| (hidden)",
            ]
            (root / path).write_text(
                "import CnLaw.Syntax.Article\nformalized_article demo retained_from .amended2004 where\n"
                "  | S sample source 2 \"1\"\n    | NOUN .adjunction through .amended2004\n"
                '      | ADJ "平等"\n    | NOUN .adjunction retained_from .amended2018\n'
                '      | ADJ "平等"\n    ' + "\n    ".join(lines) + "\n"
                "/- CNLAW-EMBEDDED-TESTS\n    | (hidden)\nCNLAW-END-TESTS -/\n")
            rows = outside_commands([path], root)
            self.assertEqual([row["command"] for row in rows], lines)
            self.assertEqual(len(list(violations(rows, {}))), 3)

    def test_only_unified_node_model_parses(self):
        driver = r'''import CnLaw.Syntax.Article
open Lean Elab Command
run_cmd do
  let env ← getEnv
  let binding := " sample : Nat := 1 => { explanation := \"fixture\" }"
  unless (Parser.runParserCategory env `term ("model" ++ binding)).isOk do
    throwError "unified model failed to parse"
  let phrase := fun keyword => Parser.runParserCategory env `articlePhraseExport (keyword ++ " parts := (a, b)")
  unless (phrase "model").isOk do
    throwError "phrase-local model failed to parse"
  if (phrase "bind_selected").isOk then
    throwError "obsolete phrase keyword still parses"
  for name in ["model_word", "model_phrase"] do
    if (Parser.runParserCategory env `term (name ++ binding)).isOk then
      throwError "removed model keyword still parses: {name}"
'''
        subprocess.run(["lake", "env", "lean", "--stdin"], input=driver,
                       cwd=ROOT, encoding="utf-8", check=True)

    def test_reject_manual_word_and_relation_anchors(self):
        with tempfile.TemporaryDirectory() as folder:
            root = Path(folder)
            path = CHAPTER + "ManualSlots.lean"
            (root / path).parent.mkdir(parents=True)
            (root / path).write_text(
                "import CnLaw.Syntax.Article\nset_option maxHeartbeats 900000 in\nformalized_article demo retained_from .amended2004 where\n"
                '  | S sample source 2 "1"\n    | NOUN\n'
                '      | ADP "以" [] at_slot intro\n'
                '      | VERB "为" [relation] at_slot link , { explanation := "test" }\n'
                '      | NOUN "基础" => model basis : Nat := 1 at_slot ⟨`basis, .nominal⟩ => exampleNode\n'
                '      | NOUN "at_slot" -- at_slot inside comments is inert\n', encoding="utf-8", newline="\r\n")
            rows = outside_commands([path], root)
            self.assertEqual([row["line"] for row in rows], [6, 7, 8])
            errors = list(violations(rows, {}))
            self.assertEqual(len(errors), 3)
            self.assertTrue(all("owning phrase" in msg for msg in errors))
            self.assertTrue(all("[]" in msg for msg in errors[:2]))
            self.assertIn("inline source", errors[2])
            self.assertIn("extend kernel inference", errors[2])

    def test_collected_term_reuses_only_matching_members(self):
        subprocess.run(["lake", "build", "CnLaw.Syntax.Article", "CnLaw.Syntax.SentenceSource"],
                       cwd=ROOT, check=True)
        header = (ROOT / "tests/fixtures/authoring/editions/RetainedWindows.lean").read_text(
            encoding="utf-8").split("namespace IndexShadow", 1)[0]
        source = header + r'''
formalized_article demo retained_from .amended2004 where
  | S origin source 1 "1" ({ conclusion := "定义", scopeNote := "示例", value := some exampleTerm })
    | NOUN retained_from .amended2004 export_term exampleTerm
      | NOUN "甲" =>
          model firstPart : CnLaw.Objects.ObjectId := ⟨"a"⟩ => { explanation := "甲" }
      | NOUN "乙" =>
          model secondPart : CnLaw.Objects.ObjectId := ⟨"b"⟩ => { explanation := "乙" }
    | PUNCT "。"
  | S reused source 1 "2" ({ conclusion := "复用", scopeNote := "示例", value := some exampleTerm })
    | NOUN "甲乙" retained_from .amended2004 use_term origin.exampleTerm
    | PUNCT "。"
#guard [Edition.amended2004, .amended2018].all fun e =>
  (reused.modelAt e).any (·.expected == [⟨"a"⟩, ⟨"b"⟩])
'''
        for old, new, expected in [
            ("", "", None),
            ("2004 use_term", "2018 use_term", "different category or edition window"),
            ('NOUN "甲乙"', 'VERB "甲乙"', "different category or edition window"),
            ('"甲乙"', '"甲"', "differs from its exported spelling"),
            ('"甲乙"', '"甲甲"', "differs from its exported spelling"),
            ('"甲乙"', '"乙甲"', "differs from its exported spelling"),
            ("origin.exampleTerm", 'origin.exampleTerm, { model := "替换" }', "only a local description"),
            ("origin.exampleTerm", 'origin.exampleTerm, { description := "此处的用法" }', None),
            ("origin.exampleTerm", "origin.missing", "one earlier exported collection"),
        ]:
            with self.subTest(change=new):
                fixture = source.replace(old, new)
                if "此处的用法" in new:
                    fixture += r'''
#guard demo.reviewProjection.sentences.any fun row =>
  row.tree.children.any fun node =>
    (node.value.cat.review.any (·.description == "此处的用法")) && node.children.length == 2
'''
                result = subprocess.run(["lake", "env", "lean", "--stdin"], cwd=ROOT,
                                        input=fixture, capture_output=True, encoding="utf-8")
                if expected is None:
                    self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
                else:
                    self.assertNotEqual(result.returncode, 0)
                    self.assertIn(expected, result.stdout + result.stderr)


        # A lexical modifier is paired with the unique head, even when printed first.
        adjective = source.replace('NOUN "甲"', 'ADJ "甲" .amod').replace(
            'some exampleTerm', 'exampleTerm').replace('[⟨"a"⟩, ⟨"b"⟩]', '(⟨"b"⟩, ⟨"a"⟩)')
        for tag, error in [('NOUN', None), ('VERB', "expected one head")]:
            with self.subTest(head=tag):
                fixture = adjective.replace('NOUN "乙"', tag + ' "乙"')
                result = subprocess.run(["lake", "env", "lean", "--stdin"], cwd=ROOT,
                                        input=fixture, capture_output=True, encoding="utf-8")
                if error:
                    self.assertNotEqual(result.returncode, 0)
                    self.assertIn(error, result.stdout + result.stderr)
                else:
                    self.assertEqual(result.returncode, 0, result.stdout + result.stderr)

    def test_first_conjunct_enters_and_leaves_the_export(self):
        # Use the formal-tree address and the compiled payload reader. A word still
        # printed outside a closed window must not inherit its expired binding.
        subprocess.run(["lake", "build", "CnLawNormVerify.Discovery",
                        "CnLaw.Syntax.SentenceSource"],
                       cwd=ROOT, check=True)
        source = (ROOT / "tests/fixtures/authoring/editions/RetainedWindows.lean").read_text(encoding="utf-8")
        header = source.split("namespace IndexShadow", 1)[0]
        fixture = source.split("namespace IndexShadow\n", 1)[1].split("end IndexShadow", 1)[0]
        reverse = fixture.split('    | NOUN "团结"', 1)[0] + r'''    | NOUN collect qualities
      | NOUN "团结" =>
          model unity : CnLaw.Objects.ObjectId := ⟨"unity"⟩ =>
            { explanation := "共同首项。", value := .term unity }
      | PUNCT "、" through .amended2004
      | NOUN "互助" .conj through .amended2004 =>
          model aid : CnLaw.Objects.ObjectId := ⟨"aid"⟩ =>
            { explanation := "仅旧版参与本组。", value := .term aid }
    | NOUN "互助" retained_from .amended2018
    | ADJ "和谐" retained_from .amended2018
    | NOUN "关系"
    | PUNCT "。"
#guard (varied.modelAt .amended2004).any (·.expected == [⟨"unity"⟩, ⟨"aid"⟩])
#guard (varied.modelAt .amended2018).any (·.expected == [⟨"unity"⟩])
'''
        with tempfile.TemporaryDirectory() as folder:
            path = Path(folder) / "WindowExport.lean"
            path.write_text(header + "namespace Entering\n" + fixture + "\nend Entering\n"
                            + "namespace Leaving\n" + reverse + "\nend Leaving\n", encoding="utf-8")
            subprocess.run(["lake", "env", "lean", f"--root={folder}", "-o",
                            str(path.with_suffix(".olean")), str(path)], cwd=ROOT, check=True)
            env = os.environ.copy()
            env["LEAN_PATH"] = os.pathsep.join(filter(None, [folder, env.get("LEAN_PATH")]))
            result = subprocess.run(["lake", "env", "lean", "--stdin"], cwd=ROOT, env=env,
                                    input='import WindowExport\nimport CnLawNormVerify.Discovery\n'
                                          '#eval show Lean.MetaM Unit from discoverNormVerifyFor ["WindowExport"]\n',
                                    stdout=subprocess.PIPE, encoding="utf-8", check=True)
        rows = [json.loads(line) for line in result.stdout.splitlines() if line.startswith("{")]
        selected = [(r["sentence"], r["edition"], [text for text, bound in r["mappedText"][0]["pieces"] if bound])
                    for r in rows if r["kind"] == "realized_positions" and r["sentence"].endswith(".varied")]
        self.assertCountEqual(selected, [
            ("Entering.varied", "2004-03-14", ["互助"]),
            ("Entering.varied", "2018-03-11", ["互助", "和谐"]),
            ("Leaving.varied", "2004-03-14", ["团结", "互助"]),
            ("Leaving.varied", "2018-03-11", ["团结"]),
        ])

    def test_phrase_windows_against_independent_printings(self):
        subprocess.run(["lake", "build", "CnLaw.Syntax.Article",
                        "CnLaw.Syntax.SentenceSource"], cwd=ROOT, check=True)
        src = (ROOT / "tests/fixtures/authoring/editions/RetainedWindows.lean").read_text(encoding="utf-8")
        body = src.split("namespace ReorderedModifiers\n", 1)[1].split("end ReorderedModifiers", 1)[0]
        header = src.split("namespace IndexShadow", 1)[0]
        first = "retained_from .amended2004 through .amended2004"
        second = "retained_from .amended2018"
        cases = {
            "Correct": body,
            "ShortEnd": body.replace(first, "through .amended2004"),
            "Coexist": body.replace('      | NOUN "关系"', '      | NOUN through .amended2018\n        | NOUN "关系"'),
            "Overlap": body.replace(first, "retained_from .amended2004"),
            "Gap": body.replace("reordered retained_from .amended2004",
                                       "reordered retained_from .amended2003"),
            "WrongEdition": body.replace(first, "LATER").replace(second, first).replace("LATER", second),
            "BadAttachment": body.replace(".adjunction " + second, ".projection " + second),
        }
        # All declarations compile. Only the fixture assertion should reject
        # a wrong window or tree, at the exact line for that mutation.
        driver, expected = header, []
        for name, text in cases.items():
            driver += f"\nnamespace {name}\n"
            if name not in ("Correct", "ShortEnd", "Coexist"):
                expected.append(driver.count("\n") + text.split("#guard", 1)[0].count("\n") + 1)
            driver += text + f"\nend {name}\n"
        result = subprocess.run(["lake", "env", "lean", "--stdin"], input=driver, cwd=ROOT,
                                encoding="utf-8", capture_output=True)
        self.assertNotEqual(result.returncode, 0)
        messages = [line for line in result.stdout.splitlines() if ": error" in line]
        self.assertEqual([int(line.split(":")[1]) for line in messages], expected, result.stdout)
        self.assertEqual(result.stdout.count("did not evaluate to `true`"), len(expected),
                         result.stdout)
