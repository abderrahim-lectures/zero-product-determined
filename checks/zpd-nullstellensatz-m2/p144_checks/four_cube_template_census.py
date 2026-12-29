#!/usr/bin/env python3
"""Independent exact census of the six-code depth-three templates."""
from itertools import product
from collections import Counter

choices = list(product((0, 1), repeat=3))

def hit(code, choice):
    if code == 6:
        return False
    i, bit = divmod(code, 2)
    return choice[i] == bit

hist = Counter()
valid_count = 0
for flat in product(range(7), repeat=6):
    retained = [c for c in flat if c < 6]
    if len(set(retained)) != len(retained):
        continue
    valid_count += 1
    pairs = (flat[:2], flat[2:4], flat[4:])
    covers = [x for x in choices
              if all(any(hit(c, x) for c in pair) for pair in pairs)]
    card = len(covers)
    assert card in (0, 1, 2, 4, 8), (flat, covers)
    if card < 8:
        assert card <= 4, (flat, covers)
    hist[card] += 1

assert valid_count == 13327, valid_count
assert hist == Counter({0: 5023, 1: 4992, 2: 2688, 4: 576, 8: 48}), hist
print(f"VALID TEMPLATE CENSUS OK valid={valid_count} " +
      "histogram=" + repr(dict(sorted(hist.items()))))
