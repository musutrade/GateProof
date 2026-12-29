#!/usr/bin/env python3
"""Enforce deterministic Rust module size and lint-suppression guardrails.

Keeps production source files modular and prevents creeping clippy suppressions
independently of the upcoming CRAP collector gate (GateProbes#111).
"""

from __future__ import annotations

import argparse
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
SRC_DIR = ROOT / "src"

DEFAULT_MAX_PROD_LINES = 850
DEFAULT_MAX_TOO_MANY_ARGS = 39
TOO_MANY_ARGS_RE = re.compile(r"#\[allow\([^]]*clippy::too_many_arguments[^]]*\)\]")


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
        default=DEFAULT_MAX_TOO_MANY_ARGS,
        help=f"Maximum allowed #[allow(clippy::too_many_arguments)] occurrences across src/ (default: {DEFAULT_MAX_TOO_MANY_ARGS})",
    )
    parser.add_argument(
        "--warn-only-size",
        action="store_true",
        help="Report oversized files without failing (only for bootstrap before refactor).",
    )
    args = parser.parse_args()

    oversized: list[tuple[int, Path]] = []
    too_many_args_hits: list[tuple[Path, int]] = []
    prod_files = 0

    for path in sorted(SRC_DIR.rglob("*.rs")):
        text = path.read_text(encoding="utf-8")
        lines = text.splitlines()
        rel = path.relative_to(ROOT)

        for lineno, line in enumerate(lines, 1):
            if TOO_MANY_ARGS_RE.search(line):
                too_many_args_hits.append((rel, lineno))

        if is_test_file(path):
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

    if len(too_many_args_hits) > args.max_too_many_args:
        print(
            f"ERROR: #[allow(clippy::too_many_arguments)] count regressed: "
            f"{len(too_many_args_hits)} > {args.max_too_many_args}"
        )
        failed = True

    print(
        f"module-hygiene: checked {prod_files} production file(s); "
        f"oversized={len(oversized)} (limit={args.max_prod_lines}); "
        f"too_many_arguments={len(too_many_args_hits)} (limit={args.max_too_many_args})"
    )
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
