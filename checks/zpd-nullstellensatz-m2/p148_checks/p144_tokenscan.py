#!/usr/bin/env python3
"""P144 strict nested-`by` and forbidden-token source checker.

This extends the tested P143 enclosing-command-indentation scanner with the
missing type-ascripted inline form, e.g. `(by omega : 3 ≤ n)`. Comments and
strings are removed before scanning. The closer list includes `field_simp`
and `norm_num`.
"""
import importlib.util
import pathlib
import re
import sys

HERE = pathlib.Path(__file__).resolve().parent
SPEC = importlib.util.spec_from_file_location(
    "p143_tokenscan", HERE / "p143_tokenscan.py")
BASE = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(BASE)
TYPE_ASCRIPTED = re.compile(
    r"\bby\s+(?:" + "|".join(BASE.CLOSERS) + r")\s*:")


def scan_text(raw: str, name: str = "<memory>") -> list[str]:
    """Return base-scan violations plus type-ascripted inline closers."""
    bad = BASE.scan_text(raw, name)
    code = BASE.strip_comments_strings(raw)
    for match in TYPE_ASCRIPTED.finditer(code):
        line = code.count("\n", 0, match.start()) + 1
        bad.append(f"{name}:{line}: bare closing tactic in type-ascripted inline by-block")
    return bad


def self_test() -> None:
    """Run the P143 tests and the P144 type-ascription regression test."""
    BASE.self_test()
    bad = "theorem bad : 3 ≤ 3 := (by omega : 3 ≤ 3)\n"
    assert scan_text(bad), "missed type-ascripted inline omega"
    good = "theorem ok : 3 ≤ 3 := (by omega; done : 3 ≤ 3)\n"
    assert not scan_text(good), scan_text(good)
    print("P144 type-ascription token-scan self-test passed")


def main() -> None:
    args = sys.argv[1:]
    if args == ["--self-test"]:
        self_test()
        return
    if not args:
        print("usage: p144_tokenscan.py FILE... | --self-test", file=sys.stderr)
        sys.exit(2)
    bad = []
    for filename in args:
        bad.extend(scan_text(pathlib.Path(filename).read_text(), filename))
    if bad:
        print("P144 STRICT TOKEN SCAN FAILED")
        print("\n".join(bad[:100]))
        sys.exit(1)
    print(f"P144 strict token scan clean on {len(args)} modules")


if __name__ == "__main__":
    main()
