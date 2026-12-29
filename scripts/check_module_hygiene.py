#!/usr/bin/env python3
"""Enforce deterministic Rust module size and zero lint-suppression guardrails.

Keeps production source files modular and forbids any #[allow(...)], #![allow(...)],
or #[expect(...)] suppression across both src/ and tests/.
"""

from __future__ import annotations

import argparse
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
SRC_DIR = ROOT / "src"
TESTS_DIR = ROOT / "tests"

DEFAULT_MAX_PROD_LINES = 850
DEFAULT_MAX_LINT_SUPPRESSIONS = 0
LINT_SUPPRESSION_RE = re.compile(r"#!?\s*\[\s*(?:allow|expect)\s*\(")
TOO_MANY_ARGS_RE = re.compile(r"#!?\s*\[\s*(?:allow|expect)\s*\([^]]*clippy::too_many_arguments[^]]*\)\]")


def is_test_file(path: Path) -> bool:
    name = path.name
    if name == "tests.rs" or name.endswith("_tests.rs"):
        return True
    return "tests" in path.relative_to(SRC_DIR).parts


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--max-prod-lines",
        type=int,
        default=DEFAULT_MAX_PROD_LINES,
        help=f"Maximum allowed lines in any production src/**/*.rs file (default: {DEFAULT_MAX_PROD_LINES})",
    )
    parser.add_argument(
        "--max-too-many-args",
        type=int,
        default=DEFAULT_MAX_LINT_SUPPRESSIONS,
        help=f"Maximum allowed clippy::too_many_arguments suppressions across src/ and tests/ (default: {DEFAULT_MAX_LINT_SUPPRESSIONS})",
    )
    parser.add_argument(
        "--max-lint-suppressions",
        type=int,
        default=DEFAULT_MAX_LINT_SUPPRESSIONS,
        help=f"Maximum allowed #[allow]/#![allow]/#[expect] occurrences across src/ and tests/ (default: {DEFAULT_MAX_LINT_SUPPRESSIONS})",
    )
    parser.add_argument(
        "--warn-only-size",
        action="store_true",
        help="Report oversized files without failing (only for bootstrap before refactor).",
    )
    args = parser.parse_args()

    oversized: list[tuple[int, Path]] = []
    too_many_args_hits: list[tuple[Path, int, str]] = []
    suppression_hits: list[tuple[Path, int, str]] = []
    prod_files = 0
    scanned_files = 0

    rs_files: list[Path] = []
    for scan_dir in (SRC_DIR, TESTS_DIR):
        if scan_dir.is_dir():
            rs_files.extend(sorted(scan_dir.rglob("*.rs")))

    for path in rs_files:
        text = path.read_text(encoding="utf-8")
        lines = text.splitlines()
        rel = path.relative_to(ROOT)
        scanned_files += 1

        for lineno, line in enumerate(lines, 1):
            stripped = line.lstrip()
            if stripped.startswith("//"):
                continue
            if LINT_SUPPRESSION_RE.search(line):
                suppression_hits.append((rel, lineno, stripped))
            if TOO_MANY_ARGS_RE.search(line):
                too_many_args_hits.append((rel, lineno, stripped))

        if not path.is_relative_to(SRC_DIR) or is_test_file(path):
            continue

        prod_files += 1
        if len(lines) > args.max_prod_lines:
            oversized.append((len(lines), rel))

    failed = False
    if oversized:
        level = "WARNING" if args.warn_only_size else "ERROR"
        print(f"{level}: {len(oversized)} production file(s) exceed {args.max_prod_lines} lines:")
        for count, rel in sorted(oversized, reverse=True):
            print(f"  {count:>5} lines  {rel}")
        if not args.warn_only_size:
            failed = True

    if len(suppression_hits) > args.max_lint_suppressions:
        print(
            f"ERROR: lint suppression count regressed (#[allow]/#![allow]/#[expect]): "
            f"{len(suppression_hits)} > {args.max_lint_suppressions}"
        )
        for rel, lineno, content in suppression_hits:
            print(f"  {rel}:{lineno}: {content}")
        failed = True

    if len(too_many_args_hits) > args.max_too_many_args:
        print(
            f"ERROR: #[allow(clippy::too_many_arguments)] count regressed: "
            f"{len(too_many_args_hits)} > {args.max_too_many_args}"
        )
        failed = True

    print(
        f"module-hygiene: checked {prod_files} production file(s) ({scanned_files} total in src/ + tests/); "
        f"oversized={len(oversized)} (limit={args.max_prod_lines}); "
        f"lint_suppressions={len(suppression_hits)} (limit={args.max_lint_suppressions}); "
        f"too_many_arguments={len(too_many_args_hits)} (limit={args.max_too_many_args})"
    )
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
