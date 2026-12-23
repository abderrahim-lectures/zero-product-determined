# Lean formalization of zpd-char2-nonunital

The characteristic-two results are formalized in `lean/Research/Zpd/Foundation.lean` in the research repository (namespace `Research.Zpd`, section "Characteristic-two extension"). The file builds with Lean 4.36.0 and Mathlib v4.36.0 (`lake build Research.Zpd.Foundation`, exit 0, no `sorry`, standard axioms).

The declarations are:
- `jordanBilin_eq_lieBilin_of_charP_two` and `isZJPDAlgebra_iff_isZLPDAlgebra_of_charP_two` (Lemma `lem:char2-jordan-lie`);
- `isZJPDAlgebra_of_commutative_of_charP_two` and `isZJPDAlgebra_of_commutative_ring_of_charP_two` (Theorem `thm:comm-char2`);
- `dualNumber_isZJPDAlgebra`, `dualNumber_not_isZPDAlgebra`, `dualNumber_Z2Algebra` and `dualNumber_witness_ker_not_Z2` (Corollary `cor:dual-char2`).

The remaining results of the paper are recorded in `ledger/projects/zpd-char2-nonunital/formalization-debt.md`. The public mirror copies this file at `lean-omm/Research/Zpd/Foundation.lean`.
