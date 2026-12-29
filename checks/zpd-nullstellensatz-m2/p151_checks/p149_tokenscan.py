#!/usr/bin/env python3
"""P149 strict source and nested-`by` closing-tactic audit.

The tested P146 engine strips nested comments and strings, computes every
proof block's end from its enclosing command indentation, and checks the last
nonblank, non-comment line.  P149 adds explicit regressions for trust-bypassing
declarations, nested `refine` blocks, continuation-line `by`, and every
type-ascripted closer, including `field_simp` and `norm_num`.
"""
import importlib.util
import pathlib
import sys

HERE = pathlib.Path(__file__).resolve().parent
SPEC = importlib.util.spec_from_file_location(
    "p146_tokenscan", HERE / "p146_tokenscan.py")
BASE = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(BASE)
REQUIRED = ("simp", "aesop", "omega", "decide", "tauto", "field_simp", "norm_num")


def scan_text(raw: str, name: str = "<memory>") -> list[str]:
    """Return all forbidden-token and strict closing-tactic violations."""
    return BASE.scan_text(raw, name)


def self_test() -> None:
    """Exercise the inherited engine and every P149-required regression."""
    BASE.self_test()
    for closer in REQUIRED:
        inline = f"theorem bad : 3 ≤ 3 := (by {closer} : 3 ≤ 3)\n"
        assert scan_text(inline), f"P149 missed type-ascripted {closer}"
        nested = f"""theorem bad : True := by
  refine (show True from ?_)
  have h : True := by
    {closer}
  exact h
"""
        assert scan_text(nested), f"P149 missed nested refine/{closer}"
    continuation = """theorem bad : True :=
    by
  norm_num
"""
    assert scan_text(continuation), "P149 missed enclosing-command indentation"
    for declaration in ("axiom bad : True", "constant bad : True"):
        assert scan_text(declaration), f"P149 missed {declaration.split()[0]}"
    for token in ("sorry", "admit", "native_decide", "unsafe", "opaque", "implemented_by"):
        assert scan_text(f"theorem bad : True := by\n  {token}\n"), token
    good = """theorem ok : 3 ≤ 3 := by
  have h : 3 ≤ 3 := by omega; done
  exact h
"""
    assert not scan_text(good), scan_text(good)
    print("P149 nested-by, enclosing-indentation, inline-ascription, and forbidden-token self-tests passed")


def main() -> None:
    args = sys.argv[1:]
    if args == ["--self-test"]:
        self_test()
        return
    if not args:
        print("usage: p149_tokenscan.py FILE... | --self-test", file=sys.stderr)
        sys.exit(2)
    bad = []
    for filename in args:
        bad.extend(scan_text(pathlib.Path(filename).read_text(), filename))
    if bad:
        print("P149 STRICT TOKEN SCAN FAILED")
        print("\n".join(bad[:100]))
        sys.exit(1)
    print(f"P149 strict token scan clean on {len(args)} modules")


if __name__ == "__main__":
    main()
