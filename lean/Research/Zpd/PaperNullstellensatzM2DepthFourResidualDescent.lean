import Research.Zpd.PaperNullstellensatzM2DepthFourResidual
import Research.Zpd.PaperNullstellensatzM2TwoColorResidual
import Research.Zpd.PaperNullstellensatzM2DepthFourReduction

/-!
# Low-margin residual descent at the first open boundary

A partition residual inherits the low-margin kernel from its two source
vectors.  At `(m,d) = (10,7)`, subtracting the local scalar at a minimal
detected four-set also strictly reduces coefficient support.  The resulting
package is the exact counterexample descent available in the mixed rank-four /
rank-five case: a non-proportional pair yields a nonzero depth-four residual
with strictly smaller support, while retaining the original partition and
detection interfaces.

This is a structural reduction, not a proof of `DepthFourPartitionProperty`:
local proportionality in the opposite direction can fail on partitions where
the residual vanishes but the original vector does not.
-/

open scoped BigOperators
open Classical

namespace Zpd.PaperM2.DepthFourResidualDescent

open Zpd.PaperM2.PartitionKernel
open Zpd.PaperM2.CubeFiltrationKernel

universe u

variable {F : Type u} [Field F]

/-- A residual of a partition pair inherits every low-margin kernel already
possessed by the first vector. -/
theorem lowMarginKernel_residual_of_partitionProp {m d t : ℕ}
    {α β : Equiv.Perm (Fin m) → F} (ht : t ≤ d)
    (hP : PartitionProp α β d) (hK : LowMarginKernel α t) (lam : F) :
    LowMarginKernel (residual α β lam) t := by
  have hKβ : LowMarginKernel β t := by
    intro U hU σ
    have hUd : U.card < d := lt_of_lt_of_le hU ht
    obtain ⟨lamU, hlamU⟩ := hP U hUd
    rw [hlamU σ, hK U hU σ, mul_zero]
  intro U hU σ
  rw [partSum_residual, hK U hU σ, hKβ U hU σ, mul_zero, sub_zero]

/-- The full residual package obtained from a minimal detected four-set at
`(m,d) = (10,7)`. -/
theorem residual_descent_of_minimalDetected_card_four
    {α β : Equiv.Perm (Fin 10) → F} (hP : PartitionProp α β 7)
    (hK : LowMarginKernel α 4) {A : Finset (Fin 10)}
    (hAcard : A.card = 4) (hAmin : MinimalDetected α A) {lam : F}
    (hA : ∀ σ, partSum β A σ = lam * partSum α A σ) :
    coeffSupport (residual α β lam) ⊂ coeffSupport α ∧
      LowMarginKernel (residual α β lam) 4 ∧
      PartitionProp α (residual α β lam) 7 ∧
      ∀ V : Finset (Fin 10), V.card < 7 →
        Detected (residual α β lam) V → Detected α V := by
  have ht : 4 ≤ 7 := of_decide_eq_true rfl
  have hsub : coeffSupport (residual α β lam) ⊂ coeffSupport α :=
    Zpd.PaperM2.DepthFourLower.coeffSupport_residual_ssubset_of_minimalDetected_card_four
      hP hAcard hAmin hA
  have hresK : LowMarginKernel (residual α β lam) 4 :=
    lowMarginKernel_residual_of_partitionProp ht hP hK lam
  have hresP : PartitionProp α (residual α β lam) 7 :=
    partitionProp_residual hP lam
  have hresDet : ∀ V : Finset (Fin 10), V.card < 7 →
      Detected (residual α β lam) V → Detected α V := by
    intro V hVcard hVdet
    exact detected_alpha_of_detected_residual hP hVcard hVdet
  exact ⟨hsub, hresK, hresP, hresDet⟩

/-- If the original pair is not globally proportional, the residual descent is
nonzero.  Thus every minimal detected four-set yields a smaller-support,
nonzero depth-four vector attached to the same counterexample data. -/
theorem nonzero_residual_descent_of_not_exists_smul
    {α β : Equiv.Perm (Fin 10) → F} (hP : PartitionProp α β 7)
    (hK : LowMarginKernel α 4) {A : Finset (Fin 10)}
    (hAcard : A.card = 4) (hAmin : MinimalDetected α A)
    (hnot : ¬ ∃ lam : F, β = lam • α) :
    ∃ γ : Equiv.Perm (Fin 10) → F, γ ≠ 0 ∧
      coeffSupport γ ⊂ coeffSupport α ∧ LowMarginKernel γ 4 ∧
      PartitionProp α γ 7 ∧
      ∀ V : Finset (Fin 10), V.card < 7 → Detected γ V → Detected α V := by
  have hAallowed : A.card < 7 := by
    rw [hAcard]
    exact of_decide_eq_true rfl
  obtain ⟨lam, hA⟩ := hP A hAallowed
  let γ : Equiv.Perm (Fin 10) → F := residual α β lam
  have hγne : γ ≠ 0 := by
    intro hγzero
    apply hnot
    refine ⟨lam, ?_⟩
    funext σ
    have hσ := congrFun hγzero σ
    change β σ - lam * α σ = 0 at hσ
    change β σ = lam * α σ
    exact sub_eq_zero.mp hσ
  have hpackage : coeffSupport γ ⊂ coeffSupport α ∧ LowMarginKernel γ 4 ∧
      PartitionProp α γ 7 ∧
      ∀ V : Finset (Fin 10), V.card < 7 → Detected γ V → Detected α V := by
    dsimp only [γ]
    exact residual_descent_of_minimalDetected_card_four
      hP hK hAcard hAmin hA
  exact ⟨γ, hγne, hpackage⟩

end Zpd.PaperM2.DepthFourResidualDescent
