#!/usr/bin/env python3
"""P152 strict forbidden-token and nested/inline `by` closing-tactic audit.

The tested P151 engine computes each proof block's end from its enclosing
command indentation, checks the last nonblank/non-comment line, and includes
`norm_num` and `field_simp`.  P152 retains every nested/inline check and adds a command-continuation regression.
"""
import importlib.util
import pathlib
import sys

HERE = pathlib.Path(__file__).resolve().parent
SPEC = importlib.util.spec_from_file_location(
    "p150_tokenscan", HERE / "p150_tokenscan.py")
BASE = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(BASE)
REQUIRED = ("simp", "aesop", "omega", "decide", "tauto", "field_simp", "norm_num")


def scan_text(raw: str, name: str = "<memory>") -> list[str]:
    """Return every forbidden-token and strict closing-tactic violation."""
    return BASE.scan_text(raw, name)


def self_test() -> None:
    """Exercise inherited checks and P152's explicit inline-ascription case."""
    BASE.self_test()
    for closer in REQUIRED:
        inline = f"""theorem bad (n : ℕ) : True := by
  have h : 3 ≤ n := (by {closer} : 3 ≤ n)
  trivial
"""
        assert scan_text(inline), f"P152 missed inline ascription {closer}"
        nested = f"""theorem bad : True := by
  refine (show True from ?_)
  have h : 2 ≤ 3 := by
    {closer}
  trivial
"""
        assert scan_text(nested), f"P152 missed nested closer {closer}"
    good = """theorem ok (n : ℕ) (h : 3 ≤ n) : 3 ≤ n := by
  have h_two : 2 ≤ 3 := by omega; done
  exact h
"""
    assert not scan_text(good), scan_text(good)
    continuation = """theorem bad (n : ℕ) : True :=
  by
    have h : 3 ≤ n := (by omega : 3 ≤ n)
    trivial
"""
    assert scan_text(continuation), "P152 missed command-continuation inline omega"
    print("P152 nested-by, enclosing-command, inline-ascription, continuation, field_simp/norm_num self-tests passed")


def main() -> None:
    args = sys.argv[1:]
    if args == ["--self-test"]:
        self_test()
        return
    if not args:
        print("usage: p152_tokenscan.py FILE... | --self-test", file=sys.stderr)
        sys.exit(2)
    bad = []
    for filename in args:
        bad.extend(scan_text(pathlib.Path(filename).read_text(), filename))
    if bad:
        print("P152 STRICT TOKEN SCAN FAILED")
        print("\n".join(bad[:100]))
        sys.exit(1)
    print(f"P152 strict token scan clean on {len(args)} modules")


if __name__ == "__main__":
    main()
