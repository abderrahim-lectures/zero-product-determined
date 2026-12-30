#!/usr/bin/env python3
"""Independent finite arithmetic check of the P156 mixed-parity budget.

This supplements, but does not replace, the Lean proof and axiom audit.
Natural-number subtraction is modeled explicitly.
"""
from itertools import product


def terminal(ns):
    return sum(n // 2 for n in ns) + 3


def nat_sub(a, b):
    return max(0, a - b)


checked = 0
for ns in product(range(9), repeat=4):
    parity = sum(n % 2 for n in ns)
    for offset in range(5):
        for d in range(19):
            source = sum(ns) + offset < nat_sub(2 * d, 3)
            assert not (3 <= parity + offset and source) or terminal(ns) < d
            checked += 1
        at_terminal = sum(ns) + offset < nat_sub(2 * terminal(ns), 3)
        assert at_terminal == (parity + offset < 3), (ns, offset)
        checked += 1

# Two odd lengths need offset one; one odd length needs offset two.
assert (3 + 3 + 4 + 4 < 2 * 9 - 3) and terminal((3, 3, 4, 4)) == 9
assert (3 + 4 + 4 + 4 + 1 < 2 * 10 - 3) and terminal((3, 4, 4, 4)) == 10
print(f"P156 MIXED-PARITY ARITHMETIC OK ({checked} exact finite checks)")
