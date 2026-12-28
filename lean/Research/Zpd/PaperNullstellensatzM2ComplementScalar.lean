import Research.Zpd.PaperNullstellensatzM2ComplementBoundary
import Research.Zpd.PaperNullstellensatzM2CubeFiltration

/-!
# Scalar propagation through detected complements

If `T` is inclusion-minimal detected, the canonical complement theorem
synchronizes its local partition scalar with the scalar on `Tᶜ`.  Any
detected set disjoint from `T` is a subset of `Tᶜ`, so the same scalar
propagates to it whenever the three relevant partitions are allowed.
This is a complement analogue of `PartitionKernel.lam_eq_of_unionStep`.
-/

open scoped BigOperators
open Classical

namespace Zpd.PaperM2.ComplementScalar

open Zpd.PaperM2.PartitionKernel
open Zpd.PaperM2.CubeFiltrationKernel
open Zpd.PaperM2.ComplementBoundary

variable {m d : ℕ} {F : Type*} [Field F]
variable {α β : Equiv.Perm (Fin m) → F}

/-- A detected set at the first nonzero low-margin level is
inclusion-minimal detected. -/
theorem minimalDetected_of_card_eq_of_lowMarginKernel
    {t : ℕ} {T : Finset (Fin m)} (hK : LowMarginKernel α t)
    (hTcard : T.card = t) (hTdet : Detected α T) :
    MinimalDetected α T := by
  refine ⟨hTdet, ?_⟩
  intro A hAT hAdet
  obtain ⟨σ, hσ⟩ := hAdet
  have hAcard_lt : A.card < t := by
    have hlt : A.card < T.card := Finset.card_lt_card hAT
    exact hTcard ▸ hlt
  have hzero := hK A hAcard_lt σ
  exact hσ hzero

/-- A minimal detected `T` and any detected `S` disjoint from it have a
common partition scalar, provided `T`, `S`, and `Tᶜ` are all allowed.
The proof uses `T ⊆ Sᶜ` only in the equivalent form `S ⊆ Tᶜ`. -/
theorem exists_common_scalar_of_disjoint_minimalDetected
    (hP : PartitionProp α β d) {T S : Finset (Fin m)}
    (hTcard : T.card < d) (hScard : S.card < d)
    (hCcard : Tᶜ.card < d) (hTmin : MinimalDetected α T)
    (hSdet : Detected α S) (hdisj : Disjoint T S) :
    ∃ lam : F,
      (∀ σ, partSum β T σ = lam * partSum α T σ) ∧
      (∀ σ, partSum β S σ = lam * partSum α S σ) := by
  obtain ⟨lamT, hT⟩ := hP T hTcard
  obtain ⟨lamC, hC⟩ := hP Tᶜ hCcard
  obtain ⟨lamS, hS⟩ := hP S hScard
  have hTC : lamT = lamC :=
    Zpd.PaperM2.ComplementBoundary.scalar_eq_compl_of_minimalDetected
      hTmin.1 (Zpd.PaperM2.ComplementBoundary.not_detected_erase_of_minimalDetected hTmin)
      hT hC
  have hST : S ⊆ Tᶜ := by
    intro a haS
    rw [Finset.mem_compl]
    intro haT
    exact Finset.disjoint_left.mp hdisj haT haS
  obtain ⟨σ, hσ⟩ := hSdet
  have hSC : lamS = lamC := lam_eq_of_subset hST hS hC σ hσ
  refine ⟨lamT, hT, ?_⟩
  intro τ
  rw [hS τ, hSC, ← hTC]

/-- At the first open even boundary `(d,m) = (7,10)`, any two disjoint
detected four-sets have a common partition scalar when no smaller set is
detected. -/
theorem exists_common_scalar_four_of_disjoint_qFive
    {α β : Equiv.Perm (Fin 10) → F} (hP : PartitionProp α β 7)
    (hK : LowMarginKernel α 4) {T S : Finset (Fin 10)}
    (hTfour : T.card = 4) (hSfour : S.card = 4)
    (hTdet : Detected α T) (hSdet : Detected α S)
    (hdisj : Disjoint T S) :
    ∃ lam : F,
      (∀ σ, partSum β T σ = lam * partSum α T σ) ∧
      (∀ σ, partSum β S σ = lam * partSum α S σ) := by
  have hfour : (4 : ℕ) < 7 := of_decide_eq_true rfl
  have hsix : (6 : ℕ) < 7 := of_decide_eq_true rfl
  have hTcard : T.card < 7 := hTfour.symm ▸ hfour
  have hScard : S.card < 7 := hSfour.symm ▸ hfour
  have hCsix : Tᶜ.card = 6 := by
    rw [Finset.card_compl, Fintype.card_fin, hTfour]
  have hCcard : Tᶜ.card < 7 := hCsix.symm ▸ hsix
  have hTmin : MinimalDetected α T :=
    minimalDetected_of_card_eq_of_lowMarginKernel hK hTfour hTdet
  exact exists_common_scalar_of_disjoint_minimalDetected
    hP hTcard hScard hCcard hTmin hSdet hdisj

/-- In the low-margin kernel through depth `q-1`, any two complementary
detected balanced sets carry the same local partition scalar.  Minimality is
not assumed. -/
theorem scalar_eq_compl_of_lowMarginKernel_pred {q : ℕ} (hq : 1 ≤ q)
    {α β : Equiv.Perm (Fin (2 * q)) → F}
    (hK : LowMarginKernel α (q - 1)) (hP : PartitionProp α β (q + 2))
    {T : Finset (Fin (2 * q))} (hTcard : T.card = q)
    (hTdet : Detected α T) (hCdet : Detected α Tᶜ)
    {lamT lamC : F}
    (hT : ∀ σ, partSum β T σ = lamT * partSum α T σ)
    (hC : ∀ σ, partSum β Tᶜ σ = lamC * partSum α Tᶜ σ) :
    lamT = lamC := by
  by_cases hmin : ∀ a ∈ T, ¬ Detected α (T.erase a)
  · exact scalar_eq_compl_of_minimalDetected_balanced
      hTcard hTdet hmin hT hC
  · push Not at hmin
    obtain ⟨a, ha, hSdet⟩ := hmin
    let S : Finset (Fin (2 * q)) := T.erase a
    have hST : S ⊆ T := by
      dsimp only [S]
      exact Finset.erase_subset a T
    have hScard : S.card = q - 1 := by
      dsimp only [S]
      rw [Finset.card_erase_of_mem ha, hTcard]
    have hCsub : Tᶜ ⊆ Sᶜ := by
      exact Finset.compl_subset_compl.mpr hST
    have hSmin : ∀ b ∈ S, ¬ Detected α (S.erase b) := by
      intro b hb hdet
      have hq1 : 0 < q - 1 := by
        rw [← hScard]
        exact Finset.card_pos.mpr ⟨b, hb⟩
      have hcardlt : (S.erase b).card < q - 1 := by
        rw [Finset.card_erase_of_mem hb, hScard]
        exact Nat.sub_lt hq1 Nat.zero_lt_one
      obtain ⟨σ, hσ⟩ := hdet
      exact hσ (hK (S.erase b) hcardlt σ)
    have hSrange : S.card < q + 2 := by
      rw [hScard]
      have harith : q - 1 < q + 2 := by omega
      exact harith
    have hScComplCard : Sᶜ.card = q + 1 := by
      rw [Finset.card_compl, Fintype.card_fin, hScard]
      have harith : 2 * q - (q - 1) = q + 1 := by omega
      exact harith
    have hScRange : Sᶜ.card < q + 2 := by
      rw [hScComplCard]
      exact Nat.lt_succ_self (q + 1)
    obtain ⟨lamS, hS⟩ := hP S hSrange
    obtain ⟨lamSC, hSC⟩ := hP Sᶜ hScRange
    have hlamSSC : lamS = lamSC :=
      scalar_eq_compl_of_minimalDetected hSdet hSmin hS hSC
    obtain ⟨σ, hσ⟩ := hSdet
    have hlamST : lamS = lamT :=
      lam_eq_of_subset hST hS hT σ hσ
    obtain ⟨τ, hτ⟩ := hCdet
    have hlamCSC : lamC = lamSC :=
      lam_eq_of_subset hCsub hC hSC τ hτ
    calc
      lamT = lamS := hlamST.symm
      _ = lamSC := hlamSSC
      _ = lamC := hlamCSC.symm

/-- First-open-case form at `(q,d,m) = (5,7,10)`. -/
theorem scalar_eq_compl_of_depthFour_five
    {α β : Equiv.Perm (Fin 10) → F}
    (hK : LowMarginKernel α 4) (hP : PartitionProp α β 7)
    {T : Finset (Fin 10)} (hTcard : T.card = 5)
    (hTdet : Detected α T) (hCdet : Detected α Tᶜ)
    {lamT lamC : F}
    (hT : ∀ σ, partSum β T σ = lamT * partSum α T σ)
    (hC : ∀ σ, partSum β Tᶜ σ = lamC * partSum α Tᶜ σ) :
    lamT = lamC := by
  have hmain := scalar_eq_compl_of_lowMarginKernel_pred
    (F := F) (q := 5) (of_decide_eq_true rfl) hK hP hTcard hTdet hCdet hT hC
  exact hmain

end Zpd.PaperM2.ComplementScalar
