#!/usr/bin/env python3
"""Exact integer checks for the odd depth-five ratio-fiber thresholds."""

# For N > 32 the criterion is (N-32)*|F| < N.  Exhaustively locate the
# first failure and verify monotonicity well beyond all stated boundaries.
for field_size in range(2, 17):
    first_failure = min(
        n for n in range(33, 1000) if not ((n - 32) * field_size < n)
    )
    for n in range(33, first_failure):
        assert (n - 32) * field_size < n
    for n in range(first_failure, 1000):
        assert not ((n - 32) * field_size < n)
    print(
        f"|F|={field_size}: ratio criterion closes 33<=N<{first_failure}; "
        f"first failure N={first_failure}"
    )

# These are the exact bounds used by the three Lean corollaries.  Smaller
# supports are discharged independently by the canonical 32-word theorem.
for field_size, bound in ((2, 64), (3, 48), (4, 43)):
    for n in range(0, bound):
        assert n <= 32 or (n - 32) * field_size < n
    assert not ((bound - 32) * field_size < bound)
    assert (bound - 32) * field_size >= bound

print("ODD DEPTH-FIVE EXACT THRESHOLD CHECKS OK (N=0..999, |F|=2..16)")
