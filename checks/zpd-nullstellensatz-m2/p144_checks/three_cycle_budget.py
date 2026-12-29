#!/usr/bin/env python3
"""Exact integer checks for the three-interval vertex-budget arithmetic."""

strong_cases = 0
odd_cases = 0
literal_failures = []
for n1 in range(3, 25):
    for n2 in range(3, 25):
        for n3 in range(3, 25):
            total = n1 + n2 + n3
            terminal = n1 // 2 + n2 // 2 + n3 // 2 + 2
            for d in range(1, 37):
                literal = total < 2 * d - 3
                if literal and terminal >= d:
                    literal_failures.append((n1, n2, n3, d, terminal))
                if total + 1 < 2 * d - 3:
                    strong_cases += 1
                    assert terminal < d, (n1, n2, n3, d, terminal)
                if literal and n1 % 2 == n2 % 2 == n3 % 2 == 1:
                    odd_cases += 1
                    assert terminal < d, (n1, n2, n3, d, terminal)
assert (4, 4, 4, 8, 8) in literal_failures
print(f"THREE-CYCLE STRONG-BUDGET CHECK OK cases={strong_cases}")
print(f"THREE-ODD-CYCLE LITERAL-RANGE CHECK OK cases={odd_cases}")
print(f"literal-range non-odd budget obstructions found={len(literal_failures)}")
print(f"first obstruction={literal_failures[0]}; specified obstruction={(4, 4, 4, 8, 8)}")
