import Research.Zpd.PaperNullstellensatzM2DepthFourLower
import Research.Zpd.PaperNullstellensatzM2ComplementScalar
import Research.Zpd.PaperNullstellensatzM2ResidualGap
import Research.Zpd.PaperNullstellensatzM2ResidualRunCover
import Research.Zpd.PaperNullstellensatzM2RunGap

/-!
# Mixed minimal ranks at the ten-label boundary

A minimal detected set and any disjoint detected set have a common local
scalar when all three partitions are allowed.  In addition, unequal scalars
at a minimal four-set and a minimal five-set force an exact residual
run-cover equality at every good support word of the four-set.
-/

open scoped BigOperators
open Classical

namespace Zpd.PaperM2.DepthFourMixed

open Zpd.PaperM2.PartitionKernel
open Zpd.PaperM2.CubeFiltrationKernel

variable {F : Type*} [Field F]
variable {α β : Equiv.Perm (Fin 10) → F}

/-- Two detected sets at `(d,m) = (7,10)` whose union has at most six labels
have the same local scalar.  This is the cardinality-specialized form of
`scalar_eq_of_detected_union`. -/
lemma scalar_eq_of_union_card_le_six
    (hP : PartitionProp α β 7) {T V : Finset (Fin 10)}
    (hTdet : Detected α T) (hVdet : Detected α V)
    (hunion : (T ∪ V).card ≤ 6) {lamT lamV : F}
    (hT : ∀ σ, partSum β T σ = lamT * partSum α T σ)
    (hV : ∀ σ, partSum β V σ = lamV * partSum α V σ) : lamT = lamV := by
  have hallowed : (T ∪ V).card < 7 := by omega
  exact scalar_eq_of_detected_union hP hTdet hVdet hallowed hT hV

/-- A minimal detected set and any disjoint detected set at `(d,m) = (7,10)`
have a common scalar whenever the three partitions are in the allowed range.
The disjoint set need not be minimal and may have rank four or five. -/
lemma scalar_eq_of_disjoint_minimalDetected_qFive
    (hP : PartitionProp α β 7) {T V : Finset (Fin 10)}
    (hTcard : T.card < 7) (hVcard : V.card < 7) (hCcard : Tᶜ.card < 7)
    (hTmin : MinimalDetected α T) (hVdet : Detected α V)
    (hdisj : Disjoint T V) {lamT lamV : F}
    (hT : ∀ σ, partSum β T σ = lamT * partSum α T σ)
    (hV : ∀ σ, partSum β V σ = lamV * partSum α V σ) : lamT = lamV := by
  obtain ⟨lam, hTlam, hVlam⟩ :=
    Zpd.PaperM2.ComplementScalar.exists_common_scalar_of_disjoint_minimalDetected
      hP hTcard hVcard hCcard hTmin hVdet hdisj
  obtain ⟨σ, hσ⟩ := hTmin.1
  obtain ⟨τ, hτ⟩ := hVdet
  have hleft : lamT = lam := lam_eq_of_subset (Finset.Subset.refl T) hT hTlam σ hσ
  have hright : lamV = lam := lam_eq_of_subset (Finset.Subset.refl V) hV hVlam τ hτ
  exact hleft.trans hright.symm

/-- Unequal scalars at a minimal four-set `A` and a minimal five-set `T`
force the exact residual run-cover equality at every `A`-good support word:
the run-cover bound at `T` is seven and exactly one `T`-gap is odd.  This is
an obstruction certificate, not an incompatibility claim. -/
theorem runCover_eq_seven_and_oddGapCount_eq_one_of_lam_ne
    (hP : PartitionProp α β 7) {A T : Finset (Fin 10)}
    (hAmin : MinimalDetected α A) (hTmin : MinimalDetected α T)
    (hTcard : T.card = 5) {lamA lamT : F}
    (hA : ∀ σ, partSum β A σ = lamA * partSum α A σ)
    (hT : ∀ σ, partSum β T σ = lamT * partSum α T σ)
    (hne : lamA ≠ lamT) {τ : Equiv.Perm (Fin 10)}
    (hτ : α τ ≠ 0) (hbound : runCoverBound τ A < 7) :
    runCoverBound τ T = 7 ∧ oddGapCount T τ = 1 := by
  have hβτ : β τ = lamA * α τ := by
    have hz := Zpd.PaperM2.ResidualRunCover.residual_apply_eq_zero_of_runCoverBound_lt
      hP hAmin.1 hA hbound
    change β τ - lamA * α τ = 0 at hz
    exact sub_eq_zero.mp hz
  have hres : residual α β lamT τ ≠ 0 := by
    change β τ - lamT * α τ ≠ 0
    rw [hβτ, ← sub_mul]
    exact mul_ne_zero (sub_ne_zero.mpr hne) hτ
  have hge : 7 ≤ runCoverBound τ T :=
    Zpd.PaperM2.ResidualRunCover.le_runCoverBound_of_residual_apply_ne_zero
      hP hTmin.1 hT hres
  have hle := runCoverBound_le_parity τ T
  rw [hTcard] at hle
  have heq : runCoverBound τ T = 7 := by omega
  refine ⟨heq, ?_⟩
  have hid := Zpd.PaperM2.RunGap.two_mul_runCoverBound_add_oddGapCount τ T
  rw [hTcard, heq] at hid
  have hfinal : oddGapCount T τ = 1 := by omega
  exact hfinal

end Zpd.PaperM2.DepthFourMixed
