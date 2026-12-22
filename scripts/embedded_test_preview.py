"""Elaborate registered EOF tests in the editor's unsaved Lean document."""

from pathlib import Path, PurePosixPath

from check_term_import_cycles import PreviewBuffer, import_insertion
from lean_module_path import module_name_for_path, source_path_for_module, valid_module_name
from verification.embedded_article_inventory import ARTICLE_TESTS, SEMANTICS_TEST_ROOT
from verification.embedded_article_tests import START, END, extract_embedded_tests

REGISTERED = {f"{SEMANTICS_TEST_ROOT}/{name}" for name in ARTICLE_TESTS}


def _imports(lines: list[str]) -> list[str]:
    """Remove only a leading run of single-module imports, keeping line numbers."""
    names = []
    for index, line in enumerate(lines):
        text = line.strip()
        if not text or text.startswith("--"):
            continue
        if not text.startswith("import "):
            break
        name = text[7:].strip()
        if not valid_module_name(name):
            raise ValueError(f"unsupported embedded import: {text}")
        names.append(name)
        lines[index] = line[len(line.rstrip("\r\n")):]
    return names


def _test_imports(root: Path, owner: str, modules: list[str]) -> tuple[list[str], list[str]]:
    """Inline test dependencies that would otherwise load the saved article."""
    dependencies: dict[str, tuple[list[str], list[str]]] = {}
    active: set[str] = set()
    needs_live_article = {owner: True}

    def reaches_owner(name: str) -> bool:
        if name in active:
            raise ValueError(f"cyclic embedded test dependency: {name}")
        if name not in needs_live_article:
            path = root / source_path_for_module(name)
            if name.startswith(("CnLaw.", "CnLawNormVerify.")) and path.is_file():
                source = path.read_text(encoding="utf-8").splitlines(keepends=True)
                imports = _imports(source)
                dependencies[name] = imports, source
                active.add(name)
                children_use_article = [reaches_owner(child) for child in imports]
                needs_live_article[name] = any(children_use_article)
                active.remove(name)
            else:
                needs_live_article[name] = False
        return needs_live_article[name]

    imports, extras = [], []
    visited = {owner}

    def add(name: str) -> None:
        if name in visited:
            return
        visited.add(name)
        if reaches_owner(name):
            children, source = dependencies[name]
            for child in children:
                add(child)
            extras.extend(("".join(source) + "\n").splitlines(keepends=True))
        else:
            imports.append(name)

    for module in modules:
        add(module)
    return imports, extras


def with_tests(root: Path, relative: str, buffer: PreviewBuffer) -> PreviewBuffer:
    if relative not in REGISTERED:
        return buffer
    extract_embedded_tests(buffer.text)
    lines = buffer.text.splitlines(keepends=True)
    start = next(i for i, line in enumerate(lines) if line.rstrip("\r\n") == START)
    stop = next(i for i, line in enumerate(lines) if line.rstrip("\r\n") == END)
    header, body = lines[:start], lines[start+1:stop]
    owner = module_name_for_path(PurePosixPath(relative))
    modules = _imports(body)
    if modules.count(owner) != 1:
        raise ValueError(f"expected one test import of {owner}")
    modules.remove(owner)
    imports, extras = _test_imports(root, owner, modules)
    prefix = "".join(header)
    at, added = import_insertion(prefix, imports)
    line = prefix[:at].count("\n") if added else buffer.insertion_line
    if added and buffer.inserted_lines and line != buffer.insertion_line:
        raise ValueError("incompatible editor import positions")
    hidden = added.count("\n") + buffer.inserted_lines
    text = prefix[:at] + added + prefix[at:] + "".join(extras) + "\n" + "".join(body) + "\n"
    return PreviewBuffer(text, line, hidden, start + added.count("\n"), len(extras))
