"""Check original formalized_article commands, independently of generated declarations."""
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
import subprocess

from verification.check_architecture_imports import module_roles
from sync_registry import is_semantics_test

ROOT = Path(__file__).resolve().parents[2]
FROZEN = Path(__file__).with_name("article_boundary_legacy.json")


def formalized_chapters(root):
    return tuple(sorted({
        path.parent.relative_to(root).as_posix() + "/"
        for path in (root / "CnLaw/Semantics").rglob("*.lean")
        if path.parent.name[:1].isdigit() and not is_semantics_test(path, root)
        and module_roles(path.relative_to(root), path.read_text(encoding="utf8"))[0]
    }))


def outside_commands(paths, root=ROOT):
    chapters = formalized_chapters(root)
    candidates = sorted({Path(p).as_posix() for p in paths
                         if Path(p).as_posix().startswith("CnLaw/Semantics/")
                         and Path(p).suffix == ".lean"
                         and not is_semantics_test(root / p, root)
                         and (Path(p).as_posix().startswith(chapters) or
                              "formalized_article" in (root / p).read_text(encoding="utf-8"))})
    if not candidates:
        return []
    subprocess.run(["lake", "build", "CnLawNormVerify.ArticleBoundary"], cwd=ROOT, check=True)
    inspected = ", ".join(
        f"({json.dumps(path, ensure_ascii=False)}, {str(path.startswith(chapters)).lower()})"
        for path in candidates
    )
    driver = f"""import CnLawNormVerify.ArticleBoundary
#eval show Lean.CoreM Unit from do
  for (path, migratedChapter) in [{inspected}] do
    let source ← IO.FS.readFile (System.FilePath.mk {json.dumps(root.as_posix(), ensure_ascii=False)} / path)
    CnLawNormVerify.ArticleBoundary.inspect path source migratedChapter
"""
    result = subprocess.run(["lake", "env", "lean", "--stdin"], cwd=ROOT, check=True,
                            input=driver, stdout=subprocess.PIPE, encoding="utf-8")
    return [json.loads(line) for line in result.stdout.splitlines()]


def fingerprint(row):
    return sha256(row["command"].replace("\r\n", "\n").encode()).hexdigest()


def violations(rows, legacy):
    # A frozen command is usable once, only in its original module. Moving,
    # editing or duplicating a legacy adapter cannot grant a new exemption.
    allowed = Counter((path, digest) for path, entries in legacy.items() for digest in entries)
    for row in rows:
        key = row["path"], fingerprint(row)
        if allowed[key]:
            allowed[key] -= 1
            continue
        issue = ("put retained_from / through on the phrase root and indent its children"
                 if row["command"].startswith(("|", "(|", "node_version")) else
                 "command outside formalized_article")
        if "at_slot" in row["command"]:
            hint = ("use a word model under its selected phrase in an inline source, "
                    "or extend kernel inference first if the reader is unsupported"
                    if row["command"].startswith("model") else
                    "inherit the owning phrase relation with [] on its markers")
            issue = f"derive the binding from the owning phrase instead of writing at_slot ({hint})"
        yield f'{row["path"]}:{row["line"]}: {issue}: {row["command"][:90]}'


def check_article_boundary(paths, root=ROOT):
    rows = outside_commands(paths, root)
    errors = list(violations(rows, json.loads(FROZEN.read_text(encoding="utf-8"))))
    if errors:
        raise ValueError("Put legal relationships inside formalized_article and tests in the "
                         "embedded test block. NormVerify discovers compiled mappings.\n" + "\n".join(errors))
