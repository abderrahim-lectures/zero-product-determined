# Check for zpd-nullstellensatz-m3-d5

Exact certificate and standalone checker for the paper
*Degree-Five Multilinear Polynomials on $M_3(F)$: Identities and Support Inclusion*.

## Dependencies

Python 3 with the standard library only. No Lean or Mathlib is needed.
The checker uses only integer arithmetic and exact permutation enumeration.

## Reproduction

Run from this directory:

```bash
python3 p26_deg5_check.py
```

The command prints `ALL P26 CHECKS PASSED` and exits with code 0. It checks
all 120 words at the isolating tuple $T=(E_{00},E_{01},E_{11},E_{12},E_{22})$,
the chain conditions of Lemma `lem:chain` on all 120 permutations, the
relabelled tuple $T_\pi$ on all 120 words for every $\pi\in S_5$, and the
coefficient identity $f(T_\pi)=f(\pi)E_{02}$ on integer coefficient vectors.
The word values at $T$ and the permutation signs are listed in
`certificate.tsv`.

The files are listed in `SHA256SUMS`. This check is a standalone archive and
is not part of the Lean library in `lean-omm/`.
