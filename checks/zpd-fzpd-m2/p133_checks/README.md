# P133 exact certificates and checks

Exact finite checks for the P130/P132/P133 Lean report on `zpd-fzpd-m2` v3
(the report itself is not part of this repository). They verify the P133
canonical-orbit certificate for the 467 binary negative masks, the rejection
of one proposed output-rank artifact, and the axiom-audit tally. They are
finite evidence only: they do not prove that the 467 masks are negative, that
they are exhaustive, or any of the open counts 467, 13, 230, 432, 24 and 6,
and they do not prove `thm:f2-trace-zero`.

## Dependencies

Python 3 standard library only. No Lean, SymPy or third-party packages are
needed.

## Reproduction

Run from this directory:

```bash
bash run_checks.sh
```

The command checks `SHA256SUMS`, then:

- `p133_orbit_check.py` reads `masks_467.json` (the ten mask chunks of
  `FzpdM2TraceZeroMasks.lean`: 47 masks in chunks 0-8 and 44 in chunk 9) and
  `affine_block_48.json` (the 48 word permutations `certificates i .tau` of
  `FzpdM2F2Deg4Orbits.lean`). It checks that the 467 masks are distinct and
  have even weight, and that each mask equals the minimum of its 96-element
  explicit affine orbit (48 permuted masks, their 24-bit complements, and the
  mask itself). This recomputes exactly the numerical content of the Lean
  canonical-form chunk certificates and gives pairwise distinct corrected
  orbit classes.
- `p132_check_52753.py` evaluates the packed binary quartic mask `0x52753` at
  the four proposed rank witnesses and shows that all four output rows are
  zero, so the proposed `imageInv` is not a left inverse and the late
  positivity wrapper for that mask is rejected. It is an arithmetic audit
  only, not a claim about the mask's negativity.
- `p133_audit_check.py` validates `fzpd_m2_axioms.lean` and
  `fzpd_m2_axioms.audit.txt`: 10245 `#print axioms` commands and 10497 output
  lines, 8906 declarations with `[propext, Classical.choice, Quot.sound]`,
  860 with `[propext]`, 70 with `[propext, Classical.choice]`, 170 with
  `[propext, Quot.sound]` and 239 axiom-free, no `sorryAx`; it also checks
  the package arithmetic `120 + 84 + 182` and `9859 + 120 + 84 + 182 = 10245`.

The certificate data are `masks_467.json`, `affine_block_48.json`,
`fzpd_m2_axioms.lean` and `fzpd_m2_axioms.audit.txt`, all listed in `SHA256SUMS`.
This check is a standalone archive and is not part of the Lean library in `lean/`.
