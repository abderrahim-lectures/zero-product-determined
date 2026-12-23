# Checks

This folder holds the exact certificates and standalone verifiers for the programme papers. Each checker lives in `checks/<slug>/` with a `README.md` that lists its dependencies and one reproduction command.

- `zpd-char2-nonunital/` — multiplication tables, zero-product tensor spans, kernel ranks and idempotent identities for the paper *Zero Jordan Product Determined Algebras in Characteristic Two and Outside the Unital Class* (v1). Dependencies: Lean 4.36.0 only. Reproduction from the directory: `~/.elan/bin/lean Check.lean`.
- `zpd-lie-h2/` — bracket table, cocycle and coboundary data for the paper *Zero Product Determined Lie Algebras and Vanishing Second Cohomology* (v1). Dependencies: Lean 4.36.0 only. Reproduction from the directory: `~/.elan/bin/lean Check.lean`.
- `zpd-nonunital-matrix/` — multiplication table, associativity, the n = 2 matrix counterexample and the d = 3 rank lemma for the paper *Nonunital Matrix Algebras and Ideal Closure in Zero Product Determined Algebras* (v1). Dependencies: Lean 4.36.0 only. Reproduction from the directory: `~/.elan/bin/lean Check.lean`.
- `zpd-nullstellensatz-m2/` — degree-three evaluation templates, the exceptional plane, the degree-four minor of determinant minus one and the F_2 exhaustive check for the paper *The Multilinear Nullstellensatz for 2 by 2 Matrices and the Sharp Bound N(2)=4* (v1). Dependencies: Python 3 and SymPy. Reproduction from the directory: `python3 p2_a13_n2_check.py`.
- `zpd-minimal-nonunital/` — benchmark F_2 invariants, family thresholds, exhaustive tables and subspace scans for the paper *Minimal Nonunital Matrix Counterexamples and the R_n-Filtration in Zero Product Determined Algebras* (v1). Dependencies: Python 3 and gcc. Reproduction from the directory: `python3 p7_check.py`.
