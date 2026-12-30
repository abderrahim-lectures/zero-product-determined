#!/usr/bin/env python3
"""P145 strict nested-`by` and forbidden-closing-tactic checker.

The scan reuses the tested P144 enclosing-command indentation logic, which
computes each proof block's end from its enclosing command rather than from
the `by` token.  It therefore covers nested, one-line, and type-ascripted
forms such as `(by omega : 3 ≤ n)`.  The self-test explicitly exercises every
forbidden closer, including `field_simp` and `norm_num`.
"""
import importlib.util
import pathlib
import sys

HERE = pathlib.Path(__file__).resolve().parent
SPEC = importlib.util.spec_from_file_location(
    "p144_tokenscan", HERE / "p144_tokenscan.py")
BASE = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(BASE)
REQUIRED = ("simp", "aesop", "omega", "decide", "tauto", "field_simp", "norm_num")


def scan_text(raw: str, name: str = "<memory>") -> list[str]:
    """Return every strict closing-tactic violation in one source file."""
    return BASE.scan_text(raw, name)


def self_test() -> None:
    """Exercise nested blocks and every required inline closer."""
    BASE.self_test()
    for closer in REQUIRED:
        bad = f"theorem bad : 3 ≤ 3 := (by {closer} : 3 ≤ 3)\n"
        assert scan_text(bad), f"missed type-ascripted {closer}"
    nested = """theorem bad : True := by
  have h : 3 ≤ 3 := by
    norm_num
  trivial
"""
    assert scan_text(nested), "missed nested norm_num closer"
    good = "theorem ok : 3 ≤ 3 := (by omega; done : 3 ≤ 3)\n"
    assert not scan_text(good), scan_text(good)
    print("P145 all-closer and nested-block token-scan self-test passed")


def main() -> None:
    args = sys.argv[1:]
    if args == ["--self-test"]:
        self_test()
        return
    if not args:
        print("usage: p145_tokenscan.py FILE... | --self-test", file=sys.stderr)
        sys.exit(2)
    bad = []
    for filename in args:
        bad.extend(scan_text(pathlib.Path(filename).read_text(), filename))
    if bad:
        print("P145 STRICT TOKEN SCAN FAILED")
        print("\n".join(bad[:100]))
        sys.exit(1)
    print(f"P145 strict token scan clean on {len(args)} modules")


if __name__ == "__main__":
    main()
