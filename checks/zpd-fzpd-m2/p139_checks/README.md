# P139 exact finite checks

Exact finite checks for the P139 Lean modules on `zpd-fzpd-m2` v3. They verify
two P139 certificates (the mask-`0x7` universal-prefix data and the positive
`V0/F4` representative-zero data) and the complete 950-declaration axiom audit
of the five P139 packages. They are finite evidence only; they do not prove
the remaining 690 `V0/F4` statuses, the filtered negative count 230, the other
open numerical inputs, or `thm:f2-trace-zero`.

## Dependencies

Python 3 standard library and `sha256sum`. The two certificate checkers read
the canonical Lean source files in `lean/Research/Zpd/` (copies of
`p139_check_mask7.py` and `p139_check_v0f4_pos0.py` with only the root path
changed from `parents[2]` to `parents[3]`). No SymPy, C compiler or Lean is
needed for `run_checks.sh`. The archived `p139_*_axioms.lean` files require
Lean 4.37.0 and Mathlib v4.37.0 to rebuild, but the audit check parses the
exact output `p139_*.audit.txt`.

## Reproduction

Run from this directory:

```bash
bash run_checks.sh
```

The command checks `SHA256SUMS`, then runs:

- `p139_check_mask7.py`: parses `F2UniversalCoreMask7Data.lean` and
  `F2UniversalCoreData.lean`, checks all 81 zero evaluations, the 47-row
  universal prefix and all 6561 inverse entries of the mask-`0x7` completion;
- `p139_check_v0f4_pos0.py`: parses `V0F4Positive0Data.lean` and
  `V0F4Positive0Rank.lean`, checks all 252 coded zeros, 31878 lower-triangular
  and diagonal dual pairings, the 1761 dual terms and the anti-diagonal 4x4
  image matrix;
- `p139_audit_check.py`: validates the five audit outputs:
  115 + 288 + 58 + 263 + 226 = 950 declarations (739 with
  `[propext, Classical.choice, Quot.sound]`, 31 with `[propext]`, 170 with
  `[propext, Classical.choice]`, 1 with `[propext, Quot.sound]`, 9 axiom-free;
  no `sorryAx`), and the package module counts 12 + 14 + 19 + 61 + 192 = 298.

The certificate data are the five `p139_*_axioms.lean` and
`p139_*_axioms.audit.txt` pairs, all listed in `SHA256SUMS`. This check is a
standalone archive and is not part of the Lean library in `lean/`.
