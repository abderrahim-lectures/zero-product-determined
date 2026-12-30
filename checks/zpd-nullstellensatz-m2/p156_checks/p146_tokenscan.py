#!/usr/bin/env python3
"""P146 strict nested-`by` and forbidden-closing-tactic checker.

The underlying P145/P144 scanner computes a proof block's end from its
enclosing command indentation, not from the `by` token.  It checks the last
nonblank, non-comment line of nested, inline, and type-ascripted proof blocks.
P146's self-test repeats every required closer and adds comment/named-proof
regressions, including `field_simp` and `norm_num`.
"""
import importlib.util
import pathlib
import sys

HERE = pathlib.Path(__file__).resolve().parent
SPEC = importlib.util.spec_from_file_location(
    "p145_tokenscan", HERE / "p145_tokenscan.py")
BASE = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(BASE)
REQUIRED = ("simp", "aesop", "omega", "decide", "tauto", "field_simp", "norm_num")


def scan_text(raw: str, name: str = "<memory>") -> list[str]:
    """Return every strict closing-tactic violation in one source file."""
    return BASE.scan_text(raw, name)


def self_test() -> None:
    """Exercise all closers, nested comments, indentation, and named steps."""
    BASE.self_test()
    for closer in REQUIRED:
        bad = f"theorem bad : 3 ≤ 3 := (by {closer} : 3 ≤ 3)\n"
        assert scan_text(bad), f"P146 missed type-ascripted {closer}"
    nested_comment = """theorem bad : True := by
  have h : 3 ≤ 3 := by
    norm_num -- a comment does not move the closing tactic
  trivial
"""
    assert scan_text(nested_comment), "P146 missed a commented nested norm_num"
    named = """theorem ok : 3 ≤ 3 := by
  have h : 3 ≤ 3 := by omega; done
  exact h
"""
    assert not scan_text(named), scan_text(named)
    enclosing = """theorem ok : True := by
  have h : True := by
    trivial
  exact h
"""
    assert not scan_text(enclosing), scan_text(enclosing)
    print("P146 enclosing-command, inline, comment, and named-step self-tests passed")


def main() -> None:
    args = sys.argv[1:]
    if args == ["--self-test"]:
        self_test()
        return
    if not args:
        print("usage: p146_tokenscan.py FILE... | --self-test", file=sys.stderr)
        sys.exit(2)
    bad = []
    for filename in args:
        bad.extend(scan_text(pathlib.Path(filename).read_text(), filename))
    if bad:
        print("P146 STRICT TOKEN SCAN FAILED")
        print("\n".join(bad[:100]))
        sys.exit(1)
    print(f"P146 strict token scan clean on {len(args)} modules")


if __name__ == "__main__":
    main()
