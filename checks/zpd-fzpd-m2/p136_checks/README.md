# P136 exact certificates and checks

Exact finite checks for the P136 Lean report on `zpd-fzpd-m2` v3
(the report itself is not part of this repository). They verify the
mask-`0x6` negative certificate data and the P136 axiom-audit tally. They are
finite evidence only: they do not prove that the other 464 recorded masks are
negative, that the 467 masks are exhaustive, or any of the open counts 467,
13, 230, 432, 24 and 6, and they do not prove `thm:f2-trace-zero`.

## Dependencies

Python 3 standard library only. No Lean, SymPy or third-party packages are
needed.

## Reproduction

Run from this directory:

```bash
bash run_checks.sh
```

The command checks `SHA256SUMS`, then:

- `p136_check_mask6.py` reads `mask6_data.json`, the exact `table1`
  certificate data of `F2NegTableData1Core.lean` (mask `0x6`, the twelve
  coordinate monomials `[1, 4, 9, 13, 19, 22, 27, 31, 36, 37, 54, 55]`, the
  four points `X`, the point `Y`, the relation `C`, and the packed
  row-factor integer). It evaluates the quartic mask on all $16^4 = 65536$
  quadruples over $\mathbb F_2$, checks that all 34432 zero quadruples are
  zeros of the candidate functional, checks the four output rows have rank
  four and satisfy the explicit relation, and checks all 4096 fourth-slot
  row-factor systems with the `rowCombB u M r = XOR_s (u_s AND M s r)`
  orientation. The packed factor table has 16378 significant bits.
- `p136_audit_check.py` validates `fzpd_m2_axioms.lean` and
  `fzpd_m2_axioms.audit.txt`: 11373 `#print axioms` commands and 11683
  output lines, 9865 declarations with `[propext, Classical.choice,
  Quot.sound]`, 918 with `[propext]`, 131 with `[propext, Classical.choice]`,
  176 with `[propext, Quot.sound]` and 283 axiom-free, no `sorryAx`; it also
  checks the package arithmetic `25 + 14 + 47 + 10 + 146 + 54 + 46 + 76 + 433
  + 277 = 1128` and `10245 + 1128 = 11373`.

The certificate data are `mask6_data.json`, `fzpd_m2_axioms.lean` and
`fzpd_m2_axioms.audit.txt`, all listed in `SHA256SUMS`.
This check is a standalone archive and is not part of the Lean library in `lean/`.
