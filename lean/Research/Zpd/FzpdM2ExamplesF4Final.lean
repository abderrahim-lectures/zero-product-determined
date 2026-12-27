import Research.Zpd.FzpdM2ExamplesF4Transport

/-!
# Proof of `prop:examples-f4`

The upper bounds come from five independent zero-preserving forms.  The lower
bounds are the transported 251-row triangular zero-tensor certificates.
-/

open scoped BigOperators
open Matrix
open Zpd Zpd.FzpdM2 Zpd.FZPDM2
open Module

namespace Zpd.FzpdM2.ExamplesF4

open F4Arithmetic F4Arithmetic.F4 ExamplesF4Code

/-- `prop:examples-f4`: both explicit forms over every four-element field of
characteristic two are negative, with `dim E_f = 251` and `dim U_f = 4`. -/
theorem paper_prop_examples_f4 : Statement_examples_f4 := by
  intro F _field _char _fintype ω hcard hω
  obtain ⟨e, he⟩ := exists_f4RingEquiv hcard ω hω
  have hfsE : finrank F (Ef (coeffP4 (fScoeff F))) = 251 :=
    Nat.le_antisymm finrank_Ef_fs_le_251 (finrank_Ef_fs_ge_of_ringEquiv e)
  have hfpE : finrank F (Ef (coeffP4 (fSprimecoeff F ω))) = 251 := by
    apply Nat.le_antisymm (finrank_Ef_fp_le_251 ω hω)
    have hlow := finrank_Ef_fp_ge_of_ringEquiv e
    rw [he] at hlow
    exact hlow
  exact ⟨⟨not_isFZPD4_fs, hfsE, finrank_Uf_fs⟩,
    ⟨not_isFZPD4_fp ω hω, hfpE, finrank_Uf_fp ω hω⟩⟩

end Zpd.FzpdM2.ExamplesF4
