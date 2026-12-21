"""Reject article-authoring style findings in changed production files."""

import argparse
from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

from article_layer_advisory import CONTENT_ROLES, ROOT, STRUCTURAL_ROLES, run_article_layer_parser
from check_term_import_cycles import header_imports
from sync_registry import is_semantics_test


def git(*args, check=True):
    return subprocess.run(["git", *args], cwd=ROOT, capture_output=True, check=check)


def changed_articles(base, head):
    revisions = [base, head] if base else ["--cached"]
    paths = git(
        "diff", *revisions, "--name-only", "-z", "--no-renames", "--diff-filter=ACM",
        "--", "CnLaw/Semantics",
    ).stdout.decode("utf-8").split("\0")
    for path in paths:
        if not path.endswith(".lean") or is_semantics_test(ROOT / path, ROOT):
            continue
        after = git("show", f"{head if base else ''}:{path}").stdout
        before = git("show", f"{base or 'HEAD'}:{path}", check=False).stdout
        if b"formalized_article" in after or b"formalized_article" in before:
            yield path, after


def rollout_base(base, branch):
    policy = Path(__file__).resolve().relative_to(ROOT).as_posix()
    if git("cat-file", "-e", f"{base}:{policy}", check=False).returncode == 0:
        return base
    initial = git("log", "--first-parent", "--diff-filter=A", "--reverse",
                  "--format=%H", branch, "--", policy).stdout.decode().splitlines()
    if len(initial) != 1:
        raise ValueError("Cannot locate a unique article style policy introduction on the PR branch")
    return git("rev-parse", "--verify", f"{initial[0]}^1").stdout.decode().strip()


def findings(document):
    if not document["articles"]:
        return []
    rows = list(document["style"])
    for article in document["articles"]:
        for leaf in article["bareLeaves"]:
            if leaf["role"] in CONTENT_ROLES | STRUCTURAL_ROLES:
                rows.append({
                    "line": leaf["line"], "kind": leaf["reason"],
                    "text": leaf["quotation"],
                    "scope": leaf.get("ownerText"),
                })
    return rows


DEPRECATION_KINDS = {
    "Lean.Linter.deprecatedAttr",
    "linter.deprecated.syntax",
    "linter.deprecated.module",
}


def deprecation_errors(path, candidate, env):
    # Lake builds the candidate's imports; Lean elaborates the staged bytes.
    # Only diagnostics for the candidate count, never warnings emitted while
    # building its dependencies.
    output = subprocess.run(
        ["lake", "lean", str(candidate), "--", "--json",
         "-Dlinter.deprecated=true", "-Dlinter.deprecated.syntax=true",
         "-Dlinter.deprecated.module=true"],
        cwd=ROOT, capture_output=True, text=True, encoding="utf-8", env=env,
    )
    failures = []
    for line in output.stdout.splitlines():
        if not line.startswith("{"):
            continue
        try:
            diagnostic = json.loads(line)
        except json.JSONDecodeError:
            continue
        if Path(diagnostic.get("fileName", "")).resolve() != candidate.resolve():
            continue
        if diagnostic["severity"] == "error" or diagnostic["kind"] in DEPRECATION_KINDS:
            message = diagnostic["data"].partition("\n")[0]
            finding = f'{path}:{diagnostic["pos"]["line"]}: {message}'
            if finding not in failures:
                failures.append(finding)
    if output.returncode and not failures:
        detail = (output.stderr or output.stdout).strip().splitlines()
        failures.append(f"{path}: Lean deprecation audit could not elaborate the candidate")
        failures.extend(detail[-12:])
    return failures


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--base", help="compare committed revisions instead of staged changes")
    parser.add_argument("--head", default="HEAD", help="candidate revision when using --base")
    parser.add_argument("--rollout-branch", help="PR head for the first policy rollout")
    args = parser.parse_args()
    if args.rollout_branch and not args.base:
        parser.error("--rollout-branch requires --base")
    if args.head != "HEAD" and not args.base:
        parser.error("--head requires --base")
    base = rollout_base(args.base, args.rollout_branch) if args.rollout_branch else args.base
    articles = list(changed_articles(base, args.head))
    if not articles:
        return 0
    with TemporaryDirectory() as tmp:
        directory = Path(tmp)
        inputs = []
        for number, (path, staged) in enumerate(articles):
            after = directory / f"{number}-staged.lean"
            after.write_bytes(staged)
            inputs.append((path, after))
        manifest = directory / "inputs.txt"
        manifest.write_text(
            "\n".join(str(after) for _, after in inputs),
            encoding="utf-8",
        )
        # A Git hook inherits index and worktree variables. Lake may launch Git
        # in a dependency checkout, where those variables refer to the wrong repo.
        git_environment = set(git("rev-parse", "--local-env-vars").stdout.decode().split())
        parser_environment = {k: v for k, v in os.environ.items() if k not in git_environment}
        output = run_article_layer_parser(manifest, parser_environment, include_style=True)
        if output.returncode:
            print(output.stdout + output.stderr, file=sys.stderr, end="")
            print("Article style audit failed. Build CnLaw.Syntax.Article and retry.", file=sys.stderr)
            return 1
        documents = json.loads(output.stdout)

        failed = False
        for path, candidate in inputs:
            document = documents[str(candidate)]
            if document["parseError"]:
                print(f"{path}: cannot parse the candidate article for style audit", file=sys.stderr)
                failed = True
                continue
            for row in findings(document):
                first_line = next((line.strip() for line in row["text"].splitlines() if line.strip()), "")
                print(f'{path}:{row["line"]}: {row["kind"]}: {first_line[:130]}', file=sys.stderr)
                failed = True
        if failed:
            return 1

        def audit(entry):
            return deprecation_errors(*entry, parser_environment)

        if len(inputs) > 1:
            # Build shared dependencies once before overlapping read-only elaboration
            # of the distinct staged documents.
            dependencies = set().union(*header_imports(
                ROOT, [str(candidate) for _, candidate in inputs], native=True))
            import_root = directory / "deprecation-imports.lean"
            import_root.write_text(
                "".join(f"import {module}\n" for module in sorted(dependencies)), encoding="utf-8")
            setup = subprocess.run(
                ["lake", "lean", str(import_root)],
                cwd=ROOT, capture_output=True, text=True, encoding="utf-8",
                env=parser_environment,
            )
            if setup.returncode:
                print(setup.stdout + setup.stderr, file=sys.stderr, end="")
                return 1

        with ThreadPoolExecutor(max_workers=min(4, len(inputs))) as workers:
            for messages in workers.map(audit, inputs):
                for message in messages:
                    print(message, file=sys.stderr)
                    failed = True
        return int(failed)


if __name__ == "__main__":
    raise SystemExit(main())
