import Research.Zpd.FzpdM2StatementsFixes
import Research.Zpd.FzpdM2SwarmSymmetry

/-!
# Invariance of `IsFZPD3` under the paper's `G_3 = S_3 × C_2` action

The ledger module `FzpdM2StatementsFixes` defines the corrected left
relabelling action `paperRelabel3 π α` (`α'_i = α_{π⁻¹ σ_i}` with
`σ_i = paperPerm3 i = Zpd.w (lexInv3 i)`), the word reversal `paperRev3`
and the one-step orbit relation `g3StepPaper` generating
`SameG3OrbitPaper` on paper-lexicographic coefficient vectors.

In this file we show that `coeffP3` intertwines these three operations with
the coefficient-function operations `permCoeffGen`, `revCoeffGen` and
`scalarCoeff` of `FzpdM2SwarmSymmetry` (namespace `Zpd.FZPDM2.M8`), for which
the preservation of `IsFZPDGen` is already proved.  Consequently `IsFZPD3`
is invariant under `SameG3OrbitPaper`: this is the coefficient-vector form
of `lem:symmetry` needed to transfer positivity/negativity between forms in
the same `G_3`-orbit (e.g. for `thm:f2-deg3`, `prop:f2-extend`,
`thm:uniform-deg3`).
-/

open scoped BigOperators

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Zpd.FzpdM2.G3Invariance

open Zpd.FzpdM2

variable {F : Type*} [Field F]

/-! ## Coefficient-vector intertwining lemmas -/

/-- `coeffP3` intertwines the paper's left relabelling `paperRelabel3` with
the coefficient-function left action `permCoeffGen`. -/
lemma coeffP3_paperRelabel3 (π : Equiv.Perm (Fin 3)) (α : P3c F) :
    coeffP3 (paperRelabel3 π α) = Zpd.FZPDM2.M8.permCoeffGen π (coeffP3 α) := by
  funext τ
  simp only [coeffP3, paperRelabel3, Zpd.FZPDM2.M8.permCoeffGen_apply, paperPerm3]
  -- `lexInv3 (lexPos3 x) = x` and `w (w.symm τ) = τ`
  rw [lexInv3_lexPos3, Equiv.apply_symm_apply]

/-- `coeffP3` intertwines the paper's word reversal `paperRev3` with the
coefficient-function reversal `revCoeffGen`. -/
lemma coeffP3_paperRev3 (α : P3c F) :
    coeffP3 (paperRev3 α) = Zpd.FZPDM2.M8.revCoeffGen (coeffP3 α) := by
  funext τ
  simp only [coeffP3, paperRev3, Zpd.FZPDM2.M8.revCoeffGen_apply, paperPerm3]
  rw [lexInv3_lexPos3, Equiv.apply_symm_apply]

/-- `coeffP3` intertwines scalar multiplication. -/
lemma coeffP3_smul (c : F) (α : P3c F) :
    coeffP3 (c • α) = Zpd.FZPDM2.M8.scalarCoeff c (coeffP3 α) := by
  funext τ
  simp only [coeffP3, Pi.smul_apply, Zpd.FZPDM2.M8.scalarCoeff_apply, smul_eq_mul]

/-! ## Preservation of `IsFZPD3` by the three generators -/

/-- Left relabelling by `π` preserves `IsFZPD3`. -/
theorem isFZPD3_paperRelabel3_iff (π : Equiv.Perm (Fin 3)) (α : P3c F) :
    IsFZPD3 (paperRelabel3 π α) ↔ IsFZPD3 α := by
  unfold IsFZPD3
  rw [coeffP3_paperRelabel3]
  exact Zpd.FZPDM2.M8.isFZPDGen_permCoeffGen_iff π (coeffP3 α)

/-- Word reversal preserves `IsFZPD3`. -/
theorem isFZPD3_paperRev3_iff (α : P3c F) :
    IsFZPD3 (paperRev3 α) ↔ IsFZPD3 α := by
  unfold IsFZPD3
  rw [coeffP3_paperRev3]
  exact Zpd.FZPDM2.M8.isFZPDGen_revCoeffGen_iff (coeffP3 α)

/-- Multiplication by a nonzero scalar preserves `IsFZPD3`. -/
theorem isFZPD3_smul_iff {c : F} (hc : c ≠ 0) (α : P3c F) :
    IsFZPD3 (c • α) ↔ IsFZPD3 α := by
  unfold IsFZPD3
  rw [coeffP3_smul]
  exact Zpd.FZPDM2.M8.isFZPDGen_scalarCoeff_iff c hc (coeffP3 α)

/-! ## Invariance under the orbit relation -/

/-- Every generating step of `SameG3OrbitPaper` preserves `IsFZPD3`. -/
theorem isFZPD3_iff_of_g3Step {α β : P3c F} (h : g3StepPaper F α β) :
    IsFZPD3 α ↔ IsFZPD3 β := by
  rcases h with ⟨c, hc, rfl⟩ | ⟨π, rfl⟩ | rfl
  · exact (isFZPD3_smul_iff hc α).symm
  · exact (isFZPD3_paperRelabel3_iff π α).symm
  · exact (isFZPD3_paperRev3_iff α).symm

/-- `IsFZPD3` is invariant under the corrected projective `G_3`-orbit
relation `SameG3OrbitPaper`. -/
theorem isFZPD3_of_sameG3Orbit {α β : P3c F} (h : SameG3OrbitPaper α β) :
    IsFZPD3 α ↔ IsFZPD3 β := by
  unfold SameG3OrbitPaper at h
  induction h with
  | rel x y hstep => exact isFZPD3_iff_of_g3Step hstep
  | refl x => exact Iff.rfl
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih1 ih2 => exact ih1.trans ih2

end Zpd.FzpdM2.G3Invariance
