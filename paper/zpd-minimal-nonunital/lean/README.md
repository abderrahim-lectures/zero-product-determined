# Lean formalization of zpd-minimal-nonunital

The paper is formalized in `lean/Research/Zpd/PaperMinimalNonunital.lean` (namespace `Zpd.PaperMinimalNonunital`) and the eight modules `MinimalNonunitalFiltration.lean`, `MinimalNonunitalGenRank.lean`, `MinimalNonunitalExamples.lean`, `MinimalNonunitalSmallAlgebras.lean`, `MinimalNonunitalMatrixSpace.lean`, `MinimalNonunitalAffineRank.lean`, `MinimalNonunitalF.lean` and `MinimalNonunitalItem10.lean`, on top of `NonunitalBase.lean` and `NonunitalPart2.lean`–`NonunitalPart7.lean`. The modules build with `lake build Research.Zpd.PaperMinimalNonunital` at Lean 4.37.0 and Mathlib v4.37.0 (exit 0, no `sorry`).

The OMM report `p53-lean-minimal-nonunital` audits 449 explicit declarations with `#print axioms`; every axiom set lies inside `[propext, Classical.choice, Quot.sound]`, and `sorryAx` does not occur. The token scan is clean on the nine new modules. The single reproduction command in the OMM project is `bash results/scripts/p53_repro.sh`.

Of the 16 theorem, proposition and corollary items, 14 are proved in full. Two items are partial: `thm:general-bounds` proves `d_min(K) ≤ 8` and the dimension-≤7 data `n0 = 3`, `dim A² ≥ 5`, while `7 ≤ d_min(K)` and the dimension-7 structure statement remain open; `thm:dmin-eight` is conditional on that structure statement. The supporting lemmas `lem:rank-recall` and `lem:nilpotent-gen` are proved, `lem:peirce` and `lem:peirce-defect` are partial, and `lem:nilpotent-corners` and `lem:no-idempotent` are not formalized. The exact status is recorded in `ledger/projects/zpd-minimal-nonunital/formalization-debt.md`.

The local copy uses `open Research.Zpd` in place of the OMM project's `open Zpd`, and Mathlib's `Matrix.rank_submatrix_le` in place of the OMM alias `rank_submatrix_le_of_finite_width`. The declaration names are unchanged.

The exact certificates and the standalone checker are published in the mirror repository under `checks/zpd-minimal-nonunital/`. The checker uses Python 3 and gcc; it is an archive outside the Lean library.
