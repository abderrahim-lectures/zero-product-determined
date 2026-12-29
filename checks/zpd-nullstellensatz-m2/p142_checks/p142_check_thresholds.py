#!/usr/bin/env python3
"""Exact integer checks for the finite-field support thresholds."""
def counting_condition(n: int, q: int) -> bool:
    # The Lean corollaries split n <= 16 off before applying the strict bound.
    return n <= 16 or (n - 16) * q < n


for n in range(0, 65):
    assert counting_condition(n, 2) == (n < 32), (n, 2)
    assert counting_condition(n, 3) == (n < 24), (n, 3)
    assert counting_condition(n, 4) == (n < 22), (n, 4)

expected_max = {2: 31, 3: 23, 4: 21, 5: 19, 6: 19,
                7: 18, 8: 18, 9: 17, 10: 17, 11: 17,
                12: 17, 13: 17, 14: 17, 15: 17, 16: 17}
for q, maximum in expected_max.items():
    assert all(counting_condition(n, q) for n in range(maximum + 1)), q
    assert not counting_condition(maximum + 1, q), q
    # All larger n in the checked range fail as well for these q <= 16.
    assert all(not counting_condition(n, q) for n in range(maximum + 1, 65)), q

for q in range(2, 17):
    maximum = expected_max[q]
    print(f"q={q:2d}: counting condition holds through N={maximum}; fails at N={maximum + 1}")
print("FINITE-FIELD COUNTING THRESHOLDS OK (N=0..64, q=2..16)")
