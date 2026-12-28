import Research.Zpd.PaperNullstellensatzM2SupportedParityPath
import Research.Zpd.PaperNullstellensatzM2ExchangeBridge

/-!
# Scalar synchronization along detected middle paths

`lam_eq_of_unionPath` propagates staircase partition scalars along union
steps.  This file supplies the analogous transport for `MiddleStep` paths,
and specializes it to the explicit parity paths attached to a support word.
Only the endpoints' local equations are needed; the intermediate equations
are obtained from `PartitionProp`.
-/

open scoped BigOperators
open Classical

namespace Zpd.PaperM2.MiddleScalar

open Zpd.PaperM2.PartitionKernel

variable {m d q u : ℕ} {F : Type*} [Field F]
variable {α β : Equiv.Perm (Fin m) → F}

/-- One detected middle step identifies the two local partition scalars as
soon as its union bound is allowed by `PartitionProp`. -/
theorem lam_eq_of_middleStep
    (hP : PartitionProp α β d) (hu : u < d)
    {T V : Finset (Fin m)} (hstep : MiddleStep α q u T V)
    {lamT lamV : F}
    (hT : ∀ σ, partSum β T σ = lamT * partSum α T σ)
    (hV : ∀ σ, partSum β V σ = lamV * partSum α V σ) :
    lamT = lamV := by
  rcases hstep with ⟨_hTcard, _hVcard, hTdet, hVdet, hunion⟩
  have hunionAllowed : (T ∪ V).card < d := lt_of_le_of_lt hunion hu
  exact scalars_eq_of_detected_union_lt hP hunionAllowed hTdet hVdet hT hV

/-- Scalar equality transports along an entire detected middle path. -/
theorem lam_eq_of_middlePath
    (hP : PartitionProp α β d) (hu : u < d)
    {T V : Finset (Fin m)}
    (hpath : Relation.ReflTransGen (MiddleStep α q u) T V)
    (hVdet : Detected α V) {lamT lamV : F}
    (hT : ∀ σ, partSum β T σ = lamT * partSum α T σ)
    (hV : ∀ σ, partSum β V σ = lamV * partSum α V σ) :
    lamT = lamV := by
  revert lamT
  induction hpath using Relation.ReflTransGen.head_induction_on with
  | refl =>
      intro lamT hT
      obtain ⟨σ, hσ⟩ := hVdet
      have hmul : lamT * partSum α V σ = lamV * partSum α V σ := by
        rw [← hT σ, ← hV σ]
      exact mul_right_cancel₀ hσ hmul
  | @head A C hAC hCV ih =>
      intro lamA hA
      rcases hAC with ⟨hAcard, hCcard, _hAdet, hCdet, hunion⟩
      have hqUnion : q ≤ (A ∪ C).card := by
        rw [← hAcard]
        exact Finset.card_le_card Finset.subset_union_left
      have hCallowed : C.card < d := by
        rw [hCcard]
        exact lt_of_le_of_lt (hqUnion.trans hunion) hu
      obtain ⟨lamC, hC⟩ := hP C hCallowed
      have hstep : MiddleStep α q u A C :=
        ⟨hAcard, hCcard, ‹Detected α A›, hCdet, hunion⟩
      have hAClam : lamA = lamC :=
        lam_eq_of_middleStep hP hu hstep hA hC
      have hCVlam : lamC = lamV := ih hC
      exact hAClam.trans hCVlam

/-- The two ends of any supported-word parity path carry the same local
partition scalar at the even boundary. -/
theorem lam_eq_of_detected_parityCover_path
    {q : ℕ} {α β : Equiv.Perm (Fin (2 * q)) → F}
    (hP : PartitionProp α β (q + 2)) (σ : Equiv.Perm (Fin (2 * q)))
    (hσ : α σ ≠ 0) {k l : ℕ} (hk : k ≤ q) (hl : l ≤ q)
    {lamK lamL : F}
    (hK : ∀ τ, partSum β (Zpd.PaperM2.SupportedParityPath.parityCover σ k) τ =
      lamK * partSum α (Zpd.PaperM2.SupportedParityPath.parityCover σ k) τ)
    (hL : ∀ τ, partSum β (Zpd.PaperM2.SupportedParityPath.parityCover σ l) τ =
      lamL * partSum α (Zpd.PaperM2.SupportedParityPath.parityCover σ l) τ) :
    lamK = lamL := by
  have hu : q + 1 < q + 2 := Nat.lt_succ_self (q + 1)
  have hpath := Zpd.PaperM2.SupportedParityPath.detected_parityCover_path_of_le
    (α := α) σ hσ hk hl
  have hLdet : Detected α (Zpd.PaperM2.SupportedParityPath.parityCover σ l) :=
    Zpd.PaperM2.SupportedParityPath.detected_parityCover σ l hσ
  exact lam_eq_of_middlePath hP hu hpath hLdet hK hL

/-- In particular, the forward and odd covers of every nonzero support word
have the same scalar, without any minimality or global-connectivity premise. -/
theorem lam_eq_baseForward_baseOdd_of_apply_ne_zero
    {q : ℕ} {α β : Equiv.Perm (Fin (2 * q)) → F}
    (hP : PartitionProp α β (q + 2)) (σ : Equiv.Perm (Fin (2 * q)))
    (hσ : α σ ≠ 0) {lamF lamO : F}
    (hF : ∀ τ, partSum β (baseForward σ) τ = lamF * partSum α (baseForward σ) τ)
    (hO : ∀ τ, partSum β (baseOdd σ) τ = lamO * partSum α (baseOdd σ) τ) :
    lamF = lamO := by
  have hu : q + 1 < q + 2 := Nat.lt_succ_self (q + 1)
  have hpath := Zpd.PaperM2.SupportedParityPath.detected_baseParity_path
    (α := α) σ hσ
  have hOdet : Detected α (baseOdd σ) := by
    rw [← Zpd.PaperM2.SupportedParityPath.parityCover_baseOdd σ]
    exact Zpd.PaperM2.SupportedParityPath.detected_parityCover σ q hσ
  exact lam_eq_of_middlePath hP hu hpath hOdet hF hO

end Zpd.PaperM2.MiddleScalar
