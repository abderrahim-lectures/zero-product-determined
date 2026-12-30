#!/usr/bin/env python3
"""P155 strict forbidden-token and nested/inline `by` closing-tactic audit.

The P153 engine computes proof-block ends from the enclosing command's
indentation, checks the last nonblank/non-comment line of every block, and
includes `norm_num` and `field_simp`.  P155 adds its own command-continuation
and type-ascripted nested-block regressions.
"""
import importlib.util
import pathlib
import sys

HERE = pathlib.Path(__file__).resolve().parent
SPEC = importlib.util.spec_from_file_location(
    "p153_tokenscan", HERE / "p153_tokenscan.py")
BASE = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(BASE)
REQUIRED = ("simp", "aesop", "omega", "decide", "tauto", "field_simp", "norm_num")


def scan_text(raw: str, name: str = "<memory>") -> list[str]:
    """Return every forbidden-token and strict closing-tactic violation."""
    return BASE.scan_text(raw, name)


def self_test() -> None:
    """Exercise inherited checks and P155 enclosing-command regressions."""
    BASE.self_test()
    for closer in REQUIRED:
        continuation = f"""theorem bad (n : ℕ) : True :=
  by
    have h : 3 ≤ n := by
      {closer}
    trivial
"""
        assert scan_text(continuation), f"P155 missed continuation block {closer}"
        nested_inline = f"""theorem bad (n : ℕ) : True := by
  refine (show True from ?_)
  have h : 3 ≤ n := (show 3 ≤ n from (by {closer} : 3 ≤ n))
  trivial
"""
        assert scan_text(nested_inline), f"P155 missed nested inline {closer}"
    good = """theorem ok (n : ℕ) (h : 3 ≤ n) : True := by
  have h_two : 2 ≤ 3 := by omega; done
  have h_three : 3 ≤ n := (by omega; done : 3 ≤ n)
  trivial
"""
    assert not scan_text(good), scan_text(good)
    print("P155 enclosing-command, nested-inline, ascription, field_simp/norm_num self-tests passed")


def main() -> None:
    args = sys.argv[1:]
    if args == ["--self-test"]:
        self_test()
        return
    if not args:
        print("usage: p155_tokenscan.py FILE... | --self-test", file=sys.stderr)
        sys.exit(2)
    bad = []
    for filename in args:
        bad.extend(scan_text(pathlib.Path(filename).read_text(), filename))
    if bad:
        print("P155 STRICT TOKEN SCAN FAILED")
        print("\n".join(bad[:100]))
        sys.exit(1)
    print(f"P155 strict token scan clean on {len(args)} modules")


if __name__ == "__main__":
    main()
