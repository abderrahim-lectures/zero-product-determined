#!/usr/bin/env python3
"""P150 strict source and nested-`by` closing-tactic audit.

The tested P149 engine strips nested comments and strings, computes each proof
block's end from its enclosing command indentation (not the `by` token's
indentation), and checks the last nonblank, non-comment line.  P150 reruns all
inherited regressions and adds an explicit nested type-ascription regression.
"""
import importlib.util
import pathlib
import sys

HERE = pathlib.Path(__file__).resolve().parent
SPEC = importlib.util.spec_from_file_location(
    "p149_tokenscan", HERE / "p149_tokenscan.py")
BASE = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(BASE)
REQUIRED = ("simp", "aesop", "omega", "decide", "tauto", "field_simp", "norm_num")


def scan_text(raw: str, name: str = "<memory>") -> list[str]:
    """Return every forbidden-token and strict closing-tactic violation."""
    return BASE.scan_text(raw, name)


def self_test() -> None:
    """Exercise inherited checks and P150's nested inline-ascription case."""
    BASE.self_test()
    for closer in REQUIRED:
        nested_inline = f"""theorem bad : True := by
  refine (show True from ?_)
  have h : 3 ≤ 3 := (by {closer} : 3 ≤ 3)
  trivial
"""
        assert scan_text(nested_inline), f"P150 missed nested inline {closer}"
        continuation = f"""theorem bad : 3 ≤ 3 :=
    by
  have h : 2 ≤ 3 := by
    {closer}
  exact h
"""
        assert scan_text(continuation), f"P150 missed nested continuation {closer}"
    good = """theorem ok : 3 ≤ 3 := by
  have h_two : 2 ≤ 3 := by omega; done
  have h_final : 3 ≤ 3 := by omega; done
  exact h_final
"""
    assert not scan_text(good), scan_text(good)
    print("P150 nested-by, command-indentation, inline-ascription, and forbidden-token self-tests passed")


def main() -> None:
    args = sys.argv[1:]
    if args == ["--self-test"]:
        self_test()
        return
    if not args:
        print("usage: p150_tokenscan.py FILE... | --self-test", file=sys.stderr)
        sys.exit(2)
    bad = []
    for filename in args:
        bad.extend(scan_text(pathlib.Path(filename).read_text(), filename))
    if bad:
        print("P150 STRICT TOKEN SCAN FAILED")
        print("\n".join(bad[:100]))
        sys.exit(1)
    print(f"P150 strict token scan clean on {len(args)} modules")


if __name__ == "__main__":
    main()
