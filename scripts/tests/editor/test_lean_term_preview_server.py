import io
from pathlib import Path
import subprocess
import tempfile
import sys
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from check_term_import_cycles import PreviewBuffer
from lean_term_preview_server import PreviewServer, notification, read_message, write_message


class EmbeddedPreviewTests(unittest.TestCase):
    def test_live_article_and_test_positions_survive_both_insertions(self):
        from embedded_test_preview import with_tests, START, END
        from lean_term_preview_protocol import CheckedVersion

        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            chapter = "CnLaw/Semantics/ExampleLaw/1-Intro"
            relative = f"{chapter}/001-Scope.lean"
            helper = f"{chapter}/Support.lean"
            (root / chapter).mkdir(parents=True)
            owner = "CnLaw.Semantics.ExampleLaw.«1-Intro».«001-Scope»"
            support = "CnLaw.Semantics.ExampleLaw.«1-Intro».Support"
            (root / helper).write_text(f"import {owner}\ndef helper := 1\n", encoding="utf8")
            source = (f"import Init\nformalized_article sample where\n"
                      f"  | S clause\n    | NOUN \"例\"\n\n{START}\n"
                      f"import {owner}\nimport {support}\n#guard true\n{END}\n").replace("\n", "\r\n")
            buffer = PreviewBuffer("import Provider\r\n" + source, 0, 1)
            with patch("embedded_test_preview.REGISTERED", {relative}):
                live = with_tests(root, relative, buffer)
        self.assertGreater(live.helper_lines, 0)
        self.assertNotIn(START, live.text)
        self.assertNotIn(END, live.text)
        self.assertNotIn(f"import {owner}", live.text)
        original = source.splitlines()
        visible = live.text.splitlines()
        for i, row in enumerate(original):
            self.assertEqual(live.source_line(live.lean_line(i)), i)
            if row.startswith(("#guard", "formalized_article")):
                self.assertEqual(visible[live.lean_line(i)], row)
        pos = {"line": live.helper_line + 1, "character": 0}
        self.assertIsNone(live.source_line(pos["line"]))
        diag = {"range": {"start": pos, "end": pos}, "message": "broken helper"}
        restored = CheckedVersion(1, 1, live).editor_diagnostics([diag], None)[0]
        self.assertEqual(restored["range"]["start"]["line"], original.index(START))

    def test_transitive_helpers_use_the_live_article(self):
        from embedded_test_preview import _test_imports

        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root / "CnLaw").mkdir()
            helpers = {
                "Bridge": "-- @audit-support\nimport CnLaw.Live\n-- import CnLaw.Decoy\nimport CnLaw.Unrelated\ndef bridge := 1\n",
                "First": "import CnLaw.Bridge\ndef first := bridge\n",
                "Second": "import CnLaw.Bridge\ndef second := bridge",
            }
            for name, source in helpers.items():
                (root / "CnLaw" / (name + ".lean")).write_text(source, encoding="utf-8")
            imports, extra = _test_imports(root, "CnLaw.Live", ["CnLaw.First", "CnLaw.Second"])
            self.assertEqual(imports, ["CnLaw.Unrelated"])
            self.assertEqual([line for line in "".join(extra).splitlines() if line.strip()],
                             ["-- @audit-support", "-- import CnLaw.Decoy", "def bridge := 1",
                              "def first := bridge", "def second := bridge"])

    def test_only_registered_and_well_formed_blocks(self):
        from embedded_test_preview import with_tests, START, END, REGISTERED

        broken = PreviewBuffer(START + "\n#guard false\n" + END, 0, 0)
        self.assertIs(with_tests(self.root, "CnLaw/Other.lean", broken), broken)
        with self.assertRaisesRegex(ValueError, "expected one test import"):
            with_tests(self.root, next(iter(REGISTERED)), broken)

    root = Path(__file__).resolve().parents[3]


class ServerTests(unittest.TestCase):
    def setUp(self):
        self.root = Path("/tmp/preview-test").resolve()
        self.a = (self.root / "CnLaw/A.lean").as_uri()
        self.b = (self.root / "CnLaw/B.lean").as_uri()
        self.lean, self.editor = [], []

        def plan(buffers):
            if len(buffers) == 2 and all("use_term" in text for text in buffers.values()):
                raise ValueError("Term import cycle")
            return {
                relative: PreviewBuffer("import Provider\n" + text, 0, 1)
                if "use_term" in text else PreviewBuffer(text, 0, 0)
                for relative, text in buffers.items()
            }

        self.server = PreviewServer(self.root, plan, self.lean.append, self.editor.append)

    def open(self, uri, text):
        self.server.from_editor(notification("textDocument/didOpen", {"textDocument": {
            "uri": uri, "version": 1, "text": text, "languageId": "lean4",
        }}))

    def change(self, uri, text, version):
        self.server.from_editor(notification("textDocument/didChange", {
            "textDocument": {"uri": uri, "version": version}, "contentChanges": [{"text": text}],
        }))

    def test_mutual_unsaved_cycle_revokes_previous_overlay_and_can_recover(self):
        self.open(self.a, "use_term A")
        self.open(self.b, "second")
        self.assertIn("import Provider", self.lean[0]["params"]["textDocument"]["text"])
        self.change(self.b, "use_term B", 2)
        self.assertIn("Term import cycle", self.editor[-1]["params"]["message"])
        self.assertEqual(self.lean[-2]["params"]["contentChanges"], [{"text": "use_term A"}])
        self.assertEqual(self.lean[-1]["params"]["contentChanges"], [{"text": "use_term B"}])
        self.server.from_editor(notification("textDocument/didClose", {"textDocument": {"uri": self.b}}))
        self.assertIn("import Provider", self.lean[-1]["params"]["contentChanges"][0]["text"])

    def test_old_diagnostics_and_unsupported_workspace_edits_not_forwarded(self):
        self.open(self.a, "use_term A")
        self.change(self.a, "use_term Aa", 2)
        self.server.from_lean(notification("textDocument/publishDiagnostics", {
            "uri": self.a, "version": 1, "diagnostics": [],
        }))
        self.assertEqual(self.editor, [])
        doc = {"uri": self.a}
        original = {"start": {"line": 0, "character": 0}, "end": {"line": 0, "character": 1}}
        self.server.from_editor({"jsonrpc": "2.0", "id": 7, "method": "textDocument/codeAction",
                                 "params": {"textDocument": doc, "range": original,
                                            "context": {"diagnostics": []}}})
        lean_span = self.lean[-1]["params"]["range"]
        self.assertEqual(lean_span["start"]["line"], 1)
        self.server.from_lean({"jsonrpc": "2.0", "id": 7, "result": [
            {"title": "Source edit", "data": {"params": "server coordinates"},
             "edit": {"documentChanges": [{
                "textDocument": {**doc, "version": 2},
                "edits": [{"range": lean_span, "newText": "A"}],
            }]}},
            {"title": "Workspace command", "command": {"command": "editFile"}},
            {"title": "Other file", "edit": {"changes": {self.b: [{"range": lean_span,
                                                                    "newText": "?"}]}}},
            {"title": "Generated text", "edit": {"changes": {self.a: [{"range": original,
                                                                        "newText": "?"}]}}},
        ]})
        result = self.editor[-1]["result"]
        self.assertEqual([action["title"] for action in result], ["Source edit"])
        self.assertNotIn("data", result[0])
        edit = result[0]["edit"]["documentChanges"][0]
        self.assertEqual(edit["textDocument"]["version"], 2)
        self.assertEqual(edit["edits"][0]["range"], original)

    def test_code_action_maps_version_even_without_inserted_lines(self):
        self.open(self.a, "first")
        self.open(self.b, "second")
        state = self.server.checked[self.b]
        self.assertNotEqual(state.lean_version, state.editor_version)
        self.assertEqual(state.overlay.inserted_lines, 0)
        doc = {"uri": self.b}
        span = {"start": {"line": 0, "character": 0}, "end": {"line": 0, "character": 1}}
        self.server.from_editor({"jsonrpc": "2.0", "id": 8, "method": "textDocument/codeAction",
                                 "params": {"textDocument": doc, "range": span,
                                            "context": {"diagnostics": []}}})
        self.server.from_lean({"jsonrpc": "2.0", "id": 8, "result": [
            {"title": "Fix", "edit": {"documentChanges": [{
                "textDocument": {**doc, "version": state.lean_version},
                "edits": [{"range": span, "newText": "B"}],
            }]}}]})
        edit = self.editor[-1]["result"][0]["edit"]["documentChanges"][0]
        self.assertEqual(edit["textDocument"]["version"], state.editor_version)
        self.assertEqual(edit["edits"][0]["range"], span)

    def test_framing_counts_utf8_bytes(self):
        stream = io.BytesIO()
        message = notification("textDocument/test", {"text": "中𠀀"})
        write_message(stream, message)
        stream.seek(0)
        self.assertEqual(read_message(stream), message)
        self.assertIsNone(read_message(stream))

    def test_infoview_term_goal_round_trips_both_positions_and_keeps_reference(self):
        self.open(self.a, "use_term A")
        doc = {"uri": self.a}
        point = {"line": 0, "character": 3}
        self.server.from_editor({"jsonrpc": "2.0", "id": 8, "method": "$/lean/rpc/call",
                                 "params": {"textDocument": doc, "position": point, "sessionId": "3",
                                            "method": "Lean.Widget.getInteractiveTermGoal",
                                            "params": {"textDocument": doc, "position": point}}})
        sent = self.lean[-1]["params"]
        self.assertEqual(sent["position"]["line"], 1)
        self.assertEqual(sent["params"]["position"]["line"], 1)
        self.assertEqual(sent["sessionId"], "3")
        remote_ref = {"p": "lean-owned"}
        span = {"start": sent["position"], "end": sent["position"]}
        self.server.from_lean({"jsonrpc": "2.0", "id": 8,
                               "result": {"range": span, "term": remote_ref}})
        self.assertEqual(self.editor[-1]["result"], {
            "range": {"start": point, "end": point}, "term": remote_ref,
        })

    def test_infoview_diagnostics_preserve_rich_content_and_filter_source_lines(self):
        self.open(self.a, "use_term A")
        doc = {"uri": self.a}
        point = {"line": 0, "character": 3}
        self.server.from_editor({"jsonrpc": "2.0", "id": 9, "method": "$/lean/rpc/call",
                                 "params": {"textDocument": doc, "position": point, "sessionId": "3",
                                            "method": "Lean.Widget.getInteractiveDiagnostics",
                                            "params": {"lineRange": {"start": 0, "end": 1}}}})
        self.assertEqual(self.lean[-1]["params"]["params"]["lineRange"], {"start": 1, "end": 2})
        rich = {"tag": [{"expr": {"p": "lean-owned"}}, {"text": ""}]}
        at = {"line": 1, "character": 3}
        self.server.from_lean({"jsonrpc": "2.0", "id": 9, "result": [{
            "range": {"start": at, "end": at}, "message": rich,
        }]})
        self.assertEqual(self.editor[-1]["result"], [{
            "range": {"start": point, "end": point}, "message": rich,
        }])

    def test_infoview_click_does_not_shift_a_provider_file(self):
        self.open(self.a, "use_term A")
        point = {"line": 0, "character": 3}
        provider = (self.root / "CnLaw/Provider.lean").as_uri()
        request = {"kind": "definition", "info": {"p": "lean-owned"}}
        self.server.from_editor({"jsonrpc": "2.0", "id": 10, "method": "$/lean/rpc/call",
                                 "params": {"textDocument": {"uri": self.a}, "position": point,
                                            "sessionId": "3", "method": "Lean.Widget.getGoToLocation",
                                            "params": request}})
        self.assertEqual(self.lean[-1]["params"]["params"], request)
        lean_pos = self.lean[-1]["params"]["position"]
        self.assertEqual(lean_pos["line"], 1)
        target = {"start": {"line": 9, "character": 1}, "end": {"line": 9, "character": 6}}
        self.server.from_lean({"jsonrpc": "2.0", "id": 10, "result": [{
            "targetUri": provider, "targetRange": target, "targetSelectionRange": target,
            "originSelectionRange": {"start": lean_pos, "end": lean_pos},
        }]})
        item = self.editor[-1]["result"][0]
        self.assertEqual(item["targetRange"], target)
        self.assertEqual(item["originSelectionRange"]["start"], point)

    def test_semantic_tokens_skip_hidden_header_and_reencode_relative_positions(self):
        self.open(self.a, "use_term A")
        self.server.from_editor({"jsonrpc": "2.0", "id": 11,
                                 "method": "textDocument/semanticTokens/full/delta",
                                 "params": {"textDocument": {"uri": self.a}, "previousResultId": "x"}})
        self.assertEqual(self.lean[-1]["method"], "textDocument/semanticTokens/full")
        self.assertNotIn("previousResultId", self.lean[-1]["params"])
        self.server.from_lean({"jsonrpc": "2.0", "id": 11, "result": {
            "resultId": "overlay", "data": [0, 0, 6, 1, 0, 1, 2, 3, 2, 0, 0, 4, 1, 3, 0],
        }})
        self.assertEqual(self.editor[-1]["result"], {"data": [0, 2, 3, 2, 0, 0, 4, 1, 3, 0]})


    def test_editor_never_opens_full_json_on_the_hot_path(self):
        proc = subprocess.run([sys.executable,
            str(Path(__file__).resolve().parents[2] / "lean_term_preview_server.py"),
            "--index", "large-full-catalogue.json", "--revision", "a" * 40,
            "--", sys.executable, "-c", "raise SystemExit(77)"],
            text=True, capture_output=True)
        self.assertEqual(proc.returncode, 2)
        self.assertIn("requires the indexed .sqlite catalogue", proc.stderr)
