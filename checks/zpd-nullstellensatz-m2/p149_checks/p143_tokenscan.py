#!/usr/bin/env python3
"""P143 strict Lean source audit, with nested-`by` self-tests.

Reject forbidden trust-bypassing declarations and any bare closing automation
on the last nonblank, noncomment line of every `by` block.  The closer list
includes `field_simp` and `norm_num`.  Nested comments and strings are removed
before scanning, so examples in documentation do not cause false positives.
"""
import pathlib
import re
import sys

CLOSERS = ("simp", "simp_all", "aesop", "omega", "decide", "tauto", "field_simp", "norm_num")
BARE = re.compile(r"^(?:·\s*)?(?:" + "|".join(CLOSERS) + r")\s*$")
FORBIDDEN = ("sorry", "admit", "native_decide", "unsafe", "opaque", "implemented_by")
COMMAND = re.compile(
    r"^(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable|unsafe|partial|scoped|local)\s+)*"
    r"(?:lemma|theorem|def|example|abbrev|instance|structure|class|inductive|"
    r"have|show|suffices|let|refine|apply|exact|calc|case|constructor|intro|rintro|"
    r"obtain|rcases|cases|induction|match|fun|by|·)\b|^·\s"
)


def strip_comments_strings(text: str) -> str:
    """Replace comments and strings by spaces, preserving lines and columns."""
    out = []
    i = 0
    depth = 0
    while i < len(text):
        if depth:
            if text.startswith("/-", i):
                depth += 1
                out.extend("  ")
                i += 2
            elif text.startswith("-/", i):
                depth -= 1
                out.extend("  ")
                i += 2
            elif text.startswith("--", i):
                j = text.find("\n", i)
                j = len(text) if j < 0 else j
                out.extend(" " * (j - i))
                i = j
            else:
                out.append("\n" if text[i] == "\n" else " ")
                i += 1
        elif text.startswith("/-", i):
            depth = 1
            out.extend("  ")
            i += 2
        elif text.startswith("--", i):
            j = text.find("\n", i)
            j = len(text) if j < 0 else j
            out.extend(" " * (j - i))
            i = j
        elif text.startswith('"', i):
            out.append(" ")
            i += 1
            while i < len(text):
                if text[i] == "\\" and i + 1 < len(text):
                    out.extend("  ")
                    i += 2
                elif text[i] == '"':
                    out.append(" ")
                    i += 1
                    break
                else:
                    out.append("\n" if text[i] == "\n" else " ")
                    i += 1
        else:
            out.append(text[i])
            i += 1
    return "".join(out)


def scan_text(raw: str, name: str = "<memory>") -> list[str]:
    """Return all source-policy violations in one Lean source string."""
    code = strip_comments_strings(raw)
    bad = []
    for token in FORBIDDEN:
        if re.search(r"\b" + re.escape(token) + r"\b", code):
            bad.append(f"{name}: forbidden token {token}")
    if re.search(r"^\s*(?:(?:private|protected)\s+)?axiom\b", code, re.M):
        bad.append(f"{name}: axiom declaration")
    if re.search(r"^\s*(?:(?:private|protected)\s+)?constant\b", code, re.M):
        bad.append(f"{name}: constant declaration")
    if re.search(r"^\s*(?:def|abbrev|theorem|lemma)\s+Statement_", code, re.M):
        bad.append(f"{name}: local Statement definition")

    lines = code.splitlines()
    for line_number, line in enumerate(lines, 1):
        for match in re.finditer(r"\bby\b", line):
            inline = line[match.end():].strip()
            if re.match(r"^(?:" + "|".join(CLOSERS) + r")\s*[)\]},]+", inline):
                bad.append(
                    f"{name}:{line_number}: bare closing tactic in inline by-block: {inline}"
                )
            base = len(line) - len(line.lstrip(" "))
            if not line[:match.start()].strip() or not COMMAND.match(line.strip()):
                # A continuation-line `by` inherits its enclosing command's
                # indentation, rather than the indentation of the `by` token.
                current = base
                for previous in range(line_number - 2, -1, -1):
                    if not lines[previous].strip():
                        break
                    indentation = len(lines[previous]) - len(lines[previous].lstrip(" "))
                    if indentation < current:
                        base = indentation
                        break
            last = None
            for index in range(line_number - 1, len(lines)):
                following = lines[index]
                if not following.strip():
                    continue
                if index == line_number - 1:
                    after = line[match.end():].strip()
                    if after:
                        last = (index + 1, after)
                    continue
                indentation = len(following) - len(following.lstrip(" "))
                if indentation <= base:
                    break
                last = (index + 1, following.strip())
            if last and BARE.match(last[1]):
                bad.append(
                    f"{name}:{last[0]}: bare closing tactic {last[1]} "
                    f"(by block at line {line_number})"
                )
    return bad


def scan_file(path: pathlib.Path) -> list[str]:
    return scan_text(path.read_text(), str(path))


def self_test() -> None:
    """Exercise nested `have`/`refine` blocks and every forbidden closer."""
    good = """theorem ok : True := by
  have h : True := by
    trivial
  refine h
"""
    assert not scan_text(good), scan_text(good)
    for closer in CLOSERS:
        bad_source = f"""theorem bad : True := by
  have h : True := by
    {closer}
  exact h
"""
        assert scan_text(bad_source), f"missed nested closer {closer}"
    assert scan_text("theorem bad : True := by decide\n"), "missed one-line by-decide"
    assert scan_text("theorem bad : 1 < 2 := (by omega)\n"), \
        "missed parenthesized inline by-block"
    assert scan_text("theorem bad : True := by\n  norm_num -- closing arithmetic\n"), \
        "missed closer before a trailing comment"
    continuation = """theorem bad : True :=
    by
  norm_num
"""
    assert scan_text(continuation), "missed enclosing-command indentation"
    nested_calc = """theorem bad : True := by
  have h : True := by
    exact True.intro
  calc
    True = True := by simp
"""
    assert scan_text(nested_calc), "missed inline nested calc by-block"
    commented = """/- documentation: `sorry` and a line `by\n  norm_num` -/
theorem ok : True := by
  trivial
"""
    assert not scan_text(commented), scan_text(commented)
    print(f"P143 token-scan self-test passed ({len(CLOSERS)} nested closers, one-line blocks, comments)")


def main() -> None:
    args = sys.argv[1:]
    if args == ["--self-test"]:
        self_test()
        return
    if not args:
        print("usage: p143_check_tokens.py FILE... | --self-test", file=sys.stderr)
        sys.exit(2)
    bad = []
    for filename in args:
        bad.extend(scan_file(pathlib.Path(filename)))
    if bad:
        print("P143 STRICT TOKEN SCAN FAILED")
        print("\n".join(bad[:100]))
        sys.exit(1)
    print(f"P143 strict token scan clean on {len(args)} modules")


if __name__ == "__main__":
    main()
