import Research.Zpd.PaperNullstellensatzM2MixedRankScalar
import Research.Zpd.PaperNullstellensatzM2DepthFourResidual
import Research.Zpd.PaperNullstellensatzM2DepthFourResidualDescent

/-!
# Non-proportionality and minimality in a split-two residual

A residual formed at a minimal detected four-set cannot be proportional to
its source: the strengthened detecting-block theorem supplies a source support
word on which the residual vanishes.  In the split-two case the original
balanced set `T` is itself minimal detected in the residual.  These are
structural reductions only; they do not assert the open mixed-rank theorem.
-/

open scoped BigOperators
open Classical

namespace Zpd.PaperM2.ResidualMixed

open Zpd.PaperM2.PartitionKernel
open Zpd.PaperM2.CubeFiltrationKernel
open Zpd.PaperM2.DepthFourLower

variable {F : Type*} [Field F]
variable {α β : Equiv.Perm (Fin 10) → F}

/-- A nonzero residual at a minimal detected four-set is not a scalar multiple
of the source.  The obstruction is an `A`-good source support word: its
run-cover bound makes the residual coefficient zero while the source
coefficient is nonzero. -/
theorem residual_not_exists_smul_of_ne_zero
    (hP : PartitionProp α β 7) {A : Finset (Fin 10)}
    (hAcard : A.card = 4) (hAmin : MinimalDetected α A) {lam : F}
    (hA : ∀ σ, partSum β A σ = lam * partSum α A σ)
    (hres : residual α β lam ≠ 0) :
    ¬ ∃ mu : F, residual α β lam = mu • α := by
  obtain ⟨τ, hατ, hbound⟩ :=
    exists_support_runCoverBound_lt_seven_of_minimalDetected_card_four
      hAcard hAmin
  have hzero : residual α β lam τ = 0 :=
    Zpd.PaperM2.ResidualRunCover.residual_apply_eq_zero_of_runCoverBound_lt
      hP hAmin.1 hA hbound
  rintro ⟨mu, hmu⟩
  have happ : residual α β lam τ = mu * α τ := by
    rw [hmu]
    rfl
  rw [hzero] at happ
  have hmu0 : mu = 0 := (mul_eq_zero.mp happ.symm).resolve_right hατ
  apply hres
  rw [hmu, hmu0, zero_smul]

/-- A minimal detected set remains minimal in the residual whenever its local
scalar differs from the subtracted scalar.  Residual detection on an allowed
set implies source detection, so a proper residual-detected subset would
contradict source minimality. -/
theorem minimalDetected_residual_of_scalar_ne
    (hP : PartitionProp α β 7) {T : Finset (Fin 10)}
    (hTmin : MinimalDetected α T) (hTcard : T.card < 7) {lam lamT : F}
    (hT : ∀ σ, partSum β T σ = lamT * partSum α T σ)
    (hne : lamT ≠ lam) :
    MinimalDetected (residual α β lam) T := by
  have hTres : Detected (residual α β lam) T :=
    (detected_residual_iff_scalar_ne hTmin.1 hT).mpr hne
  refine ⟨hTres, ?_⟩
  intro S hSsub hSdet
  have hScard : S.card < 7 := by
    have hlt := Finset.card_lt_card hSsub
    have hfinal : S.card < 7 := lt_trans hlt hTcard
    exact hfinal
  exact hTmin.2 S hSsub (detected_alpha_of_detected_residual hP hScard hSdet)

/-- In the split-two scalar-gap case, the balanced set `T` remains minimal
detected after subtracting the four-set scalar. -/
theorem minimalDetected_residual_of_splitTwo
    (hP : PartitionProp α β 7) {T : Finset (Fin 10)}
    (hTmin : MinimalDetected α T) (hTcard : T.card = 5) {lamA lamT : F}
    (hT : ∀ σ, partSum β T σ = lamT * partSum α T σ)
    (hne : lamA ≠ lamT) :
    MinimalDetected (residual α β lamA) T := by
  have hallowed : T.card < 7 := by
    rw [hTcard]
    exact of_decide_eq_true rfl
  exact minimalDetected_residual_of_scalar_ne hP hTmin hallowed hT hne.symm

/-- The split-two residual reduction: the original balanced set stays minimal
in the residual, while the residual remains non-proportional to the source.
No connectivity or mixed-rank persistence claim is hidden in this statement. -/
theorem splitTwo_residual_reduction
    (hP : PartitionProp α β 7) {A T : Finset (Fin 10)}
    (hAmin : MinimalDetected α A) (hTmin : MinimalDetected α T)
    (hAcard : A.card = 4) (hTcard : T.card = 5) {lamA lamT : F}
    (hA : ∀ σ, partSum β A σ = lamA * partSum α A σ)
    (hT : ∀ σ, partSum β T σ = lamT * partSum α T σ)
    (hne : lamA ≠ lamT) :
    MinimalDetected (residual α β lamA) T ∧
      ¬ ∃ mu : F, residual α β lamA = mu • α := by
  have hTres : Detected (residual α β lamA) T :=
    (detected_residual_iff_scalar_ne hTmin.1 hT).mpr hne.symm
  have hres : residual α β lamA ≠ 0 := by
    intro hzero
    obtain ⟨σ, hσ⟩ := hTres
    apply hσ
    rw [hzero]
    exact partSum_zero T σ
  exact ⟨minimalDetected_residual_of_splitTwo hP hTmin hTcard hT hne,
    residual_not_exists_smul_of_ne_zero hP hAcard hAmin hA hres⟩

/-- Full split-two descent package.  Besides strict support descent and the
canonical forward residual interfaces, it records that `T` stays minimal in
the residual and that the residual cannot be proportional to the source.
The remaining problem is precisely the further mixed connectivity or scalar
synchronization needed beyond this package. -/
theorem splitTwo_residual_descent_package
    (hP : PartitionProp α β 7) (hK : LowMarginKernel α 4)
    {A T : Finset (Fin 10)}
    (hAmin : MinimalDetected α A) (hTmin : MinimalDetected α T)
    (hAcard : A.card = 4) (hTcard : T.card = 5) {lamA lamT : F}
    (hA : ∀ σ, partSum β A σ = lamA * partSum α A σ)
    (hT : ∀ σ, partSum β T σ = lamT * partSum α T σ)
    (hne : lamA ≠ lamT) :
    coeffSupport (residual α β lamA) ⊂ coeffSupport α ∧
      LowMarginKernel (residual α β lamA) 4 ∧
      PartitionProp α (residual α β lamA) 7 ∧
      (∀ V : Finset (Fin 10), V.card < 7 →
        Detected (residual α β lamA) V → Detected α V) ∧
      MinimalDetected (residual α β lamA) T ∧
      ¬ ∃ mu : F, residual α β lamA = mu • α := by
  have hdesc :=
    Zpd.PaperM2.DepthFourResidualDescent.residual_descent_of_minimalDetected_card_four
      hP hK hAcard hAmin hA
  have hred := splitTwo_residual_reduction hP hAmin hTmin hAcard hTcard
    hA hT hne
  exact ⟨hdesc.1, hdesc.2.1, hdesc.2.2.1, hdesc.2.2.2, hred.1, hred.2⟩

end Zpd.PaperM2.ResidualMixed
