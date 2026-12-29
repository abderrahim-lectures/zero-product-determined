#!/usr/bin/env python3
"""Exhaustive parity check for the fixed-tail source-range dimension budget."""
checked = 0
for n1 in range(3, 35):
    for n2 in range(3, 35):
        for r in range(35):
            for d in range(1, 50):
                if n1 + n2 + (r + 1) < 2 * (d + 1) - 3:
                    checked += 1
                    assert n1 // 2 + 1 + n2 // 2 + (r + 2) // 2 <= d, (n1, n2, r, d)
print(f"TWO-CYCLE FIXED-TAIL SOURCE-RANGE ARITHMETIC OK cases={checked}")
