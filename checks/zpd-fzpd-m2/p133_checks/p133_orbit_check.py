#!/usr/bin/env python3
"""Exact check of the P133 canonical-orbit certificate for the 467 masks.

`masks_467.json` holds the ten chunked mask lists of
`FzpdM2TraceZeroMasks.lean` (47 masks in each of chunks 0-8, 44 in chunk 9).
`affine_block_48.json` holds the 48 word permutations `certificates i .tau`
of `FzpdM2F2Deg4Orbits.lean`.

For a 24-bit mask m the explicit affine orbit is the union of the images
`permuteMask tau m` over the 48 permutations, of their 24-bit complements, and
of `m` itself.  The Lean modules `FzpdM2TraceZeroOrbitChunk0..9` prove that
each recorded mask is the minimum of its own orbit; distinct minima then
separate the corrected orbit classes.  This script recomputes that minimum
exactly for all 467 masks with Python integers.
"""
import json
import pathlib

HERE = pathlib.Path(__file__).resolve().parent
MASK24 = (1 << 24) - 1


def permute(tau, m):
    """Bit j of the result is bit tau[j] of m."""
    out = 0
    for j, src in enumerate(tau):
        if (m >> src) & 1:
            out |= 1 << j
    return out


def main():
    chunks = json.loads((HERE / "masks_467.json").read_text())["chunks"]
    taus = json.loads((HERE / "affine_block_48.json").read_text())["taus"]
    assert [len(c) for c in chunks] == [47] * 9 + [44], "unexpected chunk sizes"
    assert len(taus) == 48 and all(sorted(t) == list(range(24)) for t in taus)
    masks = [m for c in chunks for m in c]
    assert len(masks) == 467 and len(set(masks)) == 467, "masks not distinct"
    assert all(bin(m).count("1") % 2 == 0 for m in masks), "odd-weight mask"
    minima = []
    for m in masks:
        orbit = {m & MASK24}
        for tau in taus:
            p = permute(tau, m)
            orbit.add(p)
            orbit.add((~p) & MASK24)
        mn = min(orbit)
        assert mn == m, f"mask {hex(m)} is not canonical: orbit min {hex(mn)}"
        minima.append(mn)
    assert len(set(minima)) == 467
    print("P133 ORBIT CHECK OK: 467 distinct even-weight masks, each the minimum of its 96-element affine orbit")


if __name__ == "__main__":
    main()
