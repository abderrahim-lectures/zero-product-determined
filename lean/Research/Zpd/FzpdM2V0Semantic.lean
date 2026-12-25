/-!
# Semantic characterization of `V_0`

This file proves that a quartic form is scalar-blind (`MemV0`) exactly when all
its contraction coefficients vanish.  It isolates each coefficient with the
matrix-unit triple `x12`, completing the semantic step of `lem:v0-dim`.
-/

import Research.Zpd.FzpdM2V0Eval

open scoped BigOperators
open Matrix

namespace Zpd.FZPDM2.V0Dim

variable {F : Type*} [Field F]

/-- Evaluation at the accepted isolating triple `x12 (w i)` reads off coefficient `i`. -/
lemma evalP3_contract_x12 (α : Zpd.FzpdM2.P4c F) (i : Fin 4) (j : Fin 6) :
    Zpd.evalP3 (contractPerm α i)
        (Zpd.FZPDM2.PaperDeg3.x12 (Zpd.w j)) =
      contractCoeff α i j • (Zpd.E 0 1 : Zpd.M2 F) := by
  rw [Zpd.evalP3_eq_sum6]
  simp only [contractPerm, Equiv.symm_apply_apply,
    Zpd.FZPDM2.PaperDeg3.wordEval_x12]
  rw [Fin.sum_univ_six]
  fin_cases j <;>
    simp only [Fin.reduceEq, Fin.reduceFinMk, ite_true, ite_false,
      zero_smul, smul_zero, add_zero, zero_add]

/-- If all single contractions vanish semantically, every contracted coefficient is zero.
The matrix-unit triple `x12` isolates each of the six coefficients. -/
lemma contractCoeff_eq_zero_of_memV0 (α : Zpd.FzpdM2.P4c F)
    (hα : Zpd.FzpdM2.MemV0 F α) (i : Fin 4) (j : Fin 6) :
    contractCoeff α i j = 0 := by
  have hz := hα i (Zpd.FZPDM2.PaperDeg3.x12 (Zpd.w j))
  rw [singleContraction4_eq_evalP3_contract, evalP3_contract_x12] at hz
  exact Zpd.smul_E_eq_zero hz

/-- Vanishing of all 24 contracted coefficients implies semantic membership in `V0`.
This direction uses the fiber-sum evaluation identity directly. -/
lemma memV0_of_contractCoeff_eq_zero (α : Zpd.FzpdM2.P4c F)
    (h : ∀ i : Fin 4, ∀ j : Fin 6, contractCoeff α i j = 0) :
    Zpd.FzpdM2.MemV0 F α := by
  intro i x
  rw [singleContraction4_eq_evalP3_contract, Zpd.evalP3_eq_sum6]
  apply Finset.sum_eq_zero
  intro j _
  rw [contractPerm, Equiv.symm_apply_apply, h i j, zero_smul]

/-- Exact coefficient characterization of the semantic scalar-blind subspace. -/
lemma memV0_iff_contractCoeff_eq_zero (α : Zpd.FzpdM2.P4c F) :
    Zpd.FzpdM2.MemV0 F α ↔ ∀ i : Fin 4, ∀ j : Fin 6, contractCoeff α i j = 0 := by
  constructor
  · exact contractCoeff_eq_zero_of_memV0 α
  · exact memV0_of_contractCoeff_eq_zero α

end Zpd.FZPDM2.V0Dim
