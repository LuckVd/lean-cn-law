"""AI: Protect the local preflight scope and the distinction between local and CI."""
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
import author_preflight as preflight


class AuthorPreflightChecks(unittest.TestCase):
    def test_lean_modules_and_regressions_are_checked_separately(self):
        modules, tests = preflight.check_scope({
            "CnLaw/Semantics/CivilCommercial/Example.lean", "CnLaw/Semantics/Synthetic/Tests/Terminology.lean",
            "docs/authoring.md", "CnLawNormVerify/Inventory.lean",
        })
        self.assertEqual(modules, ["CnLaw.Semantics.CivilCommercial.Example", "CnLawNormVerify.Inventory"])
        self.assertEqual(tests, ["CnLaw/Semantics/Synthetic/Tests/Terminology.lean"])
        self.assertEqual(preflight.quick_commands(modules, tests), [
            ["lake", "build", *modules], ["lake", "env", "lean", tests[0]],
        ])

    @patch.object(preflight, "run")
    @patch.object(preflight, "baseline_sha", return_value="base")
    def test_author_structure_check_reuses_the_gate_and_scopes_binding_diagnostics(self, _base, run):
        article = "CnLaw/Semantics/Synthetic/Example.lean"
        with tempfile.TemporaryDirectory() as directory, patch.object(preflight, "ROOT", Path(directory)):
            path = Path(directory) / article
            path.parent.mkdir(parents=True)
            path.write_text("-- Synthetic article", encoding="utf-8")
            self.assertEqual(preflight.main(["--structure", article]), 0)
        self.assertEqual([call.args for call in run.call_args_list[:3]], [
            (sys.executable, "scripts/verification/check_architecture_imports.py", "--base", "base"),
            ("lake", "build", "CnLaw.Syntax.Article"),
            (sys.executable, "scripts/verification/article_layer_advisory.py",
             "--bindings", "--reject-unbound-content", article),
        ])

    def test_invalid_module_name_is_rejected(self):
        with self.assertRaisesRegex(ValueError, "Unsupported Lean module"):
            preflight.check_scope({"CnLaw/Semantics/Invalid Name.lean"})

    def test_many_build_targets_are_split_below_windows_limit(self):
        modules = ["CnLaw.Semantics." + "A" * 105 + str(i) for i in range(600)]
        batches = preflight.quick_commands(modules, [])
        self.assertGreater(len(batches), 1)
        self.assertEqual([module for batch in batches for module in batch[2:]], modules)

    @patch.object(preflight, "run")
    @patch.object(preflight, "baseline_sha", return_value="base")
    @patch.object(preflight, "changed_files", return_value={"CnLaw/Changed.lean"})
    def test_quick_does_not_run_full_or_fetch_artifacts(self, _changed, _base, run):
        self.assertEqual(preflight.main([]), 0)
        run.assert_called_once_with("lake", "build", "CnLaw.Changed")

    @patch.object(preflight, "run")
    @patch.object(preflight, "baseline_sha", return_value="base")
    @patch.object(preflight, "changed_files", return_value=set())
    def test_empty_quick_check_cannot_pass(self, _changed, _base, run):
        self.assertEqual(preflight.main([]), 1)
        run.assert_not_called()

    @patch.object(preflight, "baseline_sha", return_value="base")
    @patch.object(preflight, "run")
    @patch.object(preflight, "run_selected_embedded_article")
    def test_relative_aliases_preserve_term_checks_and_embedded_selection(self, embedded, run, _base):
        path = preflight.ARTICLE_ROOT + preflight.ARTICLE_TESTS[0]
        aliases = [path, "./" + path, path.replace("/", "//")]
        with tempfile.TemporaryDirectory() as directory, patch.object(preflight, "ROOT", Path(directory)):
            article = Path(directory) / path
            article.parent.mkdir(parents=True)
            article.write_text("use_term stateNature.prcTerm => node", encoding="utf-8")
            for alias in aliases:
                with self.subTest(alias=alias):
                    self.assertEqual(preflight.main([alias]), 1)
            run.assert_not_called()
            embedded.assert_not_called()
            article.write_text("-- No additional commands", encoding="utf-8")
            with patch.object(preflight, "test_imports", return_value=[]), patch.object(
                    preflight, "read_embedded_article_tests", return_value="import Init"):
                self.assertEqual(preflight.main(aliases), 0)
            run.assert_called_once()
            embedded.assert_called_once_with(path)

    def test_selected_embedded_test_runs_with_original_line_numbers(self):
        path = preflight.ARTICLE_ROOT + preflight.ARTICLE_TESTS[0]
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            article = root / path
            article.parent.mkdir(parents=True)
            article.write_text(f"def lemma := 1\n{preflight.START}\n#guard false\n{preflight.END}\n",
                               encoding="utf-8")
            with patch.object(preflight, "ROOT", root), patch.object(preflight.subprocess, "run") as run:
                self.assertEqual(preflight.selected_embedded_articles({path}), [path])
                preflight.run_selected_embedded_article(path)
                run.assert_called_once_with(
                    ["lake", "env", "lean", "--stdin"], cwd=root, check=True,
                    input="\n\n#guard false\n", encoding="utf-8")
                article.write_text("def lemma := 1\n", encoding="utf-8")
                with self.assertRaisesRegex(ValueError, "expected exactly one"):
                    preflight.run_selected_embedded_article(path)

    def test_terminology_preflight_builds_real_regression_dependencies(self):
        paths = ["CnLaw/Semantics/ExampleLaw/First.lean",
                 "CnLaw/Semantics/ExampleLaw/Second.lean"]
        regression = preflight.registered_audits("terminology")[0].file.relative_to(preflight.ROOT).as_posix()
        with patch.object(preflight, "baseline_sha", return_value="base"), \
                patch.object(preflight, "changed_files", return_value=set()), \
                patch.object(preflight.subprocess, "check_output",
                             return_value="\n".join(str(preflight.ROOT / p) for p in paths)) as deps, \
                patch.object(preflight, "run") as run, patch.object(preflight, "terminology"):
            self.assertEqual(preflight.main(["--terminology"]), 0)
            self.assertIn("import CnLaw.Kernel.Interpretation.ParentTransport",
                          deps.call_args.kwargs["input"])
            self.assertEqual(run.call_args_list[0].args, ("lake", "build",
                "CnLaw.Semantics.ExampleLaw.First",
                "CnLaw.Semantics.ExampleLaw.Second"))
            self.assertEqual(run.call_args_list[1].args,
                             ("lake", "env", "lean", regression))

    def test_embedded_imports_are_built_once_including_test_only_dependencies(self):
        chapter = "CnLaw/Semantics/ExampleLaw/1-Intro/"
        article = chapter + "031-Review.lean"
        test_only = "CnLaw/Semantics/ExampleLaw/Tests/Support.lean"
        national = "CnLawNational/N/ExampleLaw/S001/Part001.lean"
        deps = [article, test_only, national, national, ".lake/packages/External/Helper.lean"]
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            source = root / article
            source.parent.mkdir(parents=True)
            source.write_text(
                "import Init\n/- CNLAW-EMBEDDED-TESTS\n"
                "import CnLaw.Semantics.ExampleLaw.«1-Intro».«031-Review»\n"
                "import CnLaw.Semantics.ExampleLaw.Tests.Support\n"
                "import CnLawNational.N.ExampleLaw.S001.Part001\n"
                "#guard true\nCNLAW-END-TESTS -/\n", encoding="utf8")
            with patch.object(preflight, "ROOT", root), \
                    patch.object(preflight, "ARTICLE_ROOT", chapter), \
                    patch.object(preflight, "REGISTERED_EMBEDDED_ARTICLES", {article}), \
                    patch.object(preflight, "baseline_sha", return_value="base"), \
                    patch.object(preflight, "check_term_dependencies"), \
                    patch("verification.article_boundary.check_article_boundary") as boundary, \
                    patch.object(preflight.subprocess, "check_output",
                                 return_value="\n".join(str(root / dep) for dep in deps)) as read, \
                    patch.object(preflight, "run") as build, \
                    patch.object(preflight, "run_selected_embedded_article") as embedded:
                self.assertEqual(preflight.main([article]), 0)
                boundary.assert_called_once_with({article}, root)
                build.assert_called_once_with("lake", "build",
                    "CnLaw.Semantics.ExampleLaw.«1-Intro».«031-Review»",
                    "CnLaw.Semantics.ExampleLaw.Tests.Support",
                    "CnLawNational.N.ExampleLaw.S001.Part001")
                self.assertIn("import CnLaw.Semantics.ExampleLaw.Tests.Support",
                              read.call_args.kwargs["input"])
                embedded.assert_called_once_with(article)

    def test_unregistered_embedded_test_must_not_be_skipped(self):
        path = preflight.ARTICLE_ROOT + "Example.lean"
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            article = root / path
            article.parent.mkdir(parents=True)
            article.write_text(f"{preflight.START}\n#guard false\n{preflight.END}\n", encoding="utf-8")
            with patch.object(preflight, "ROOT", root), self.assertRaisesRegex(ValueError, "not registered"):
                preflight.selected_embedded_articles({path})


if __name__ == "__main__":
    unittest.main()
