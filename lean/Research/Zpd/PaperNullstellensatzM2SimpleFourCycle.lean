import Research.Zpd.PaperNullstellensatzM2FourCycleRepairGeneral

/-!
# A three-index uniform repair of the four-cycle gadget

This is the length-four instance of the arbitrary-single-cycle construction in
`single-cycle-proof.md`. It uses only `E00`, `E01`, `E12`, and the sum
`E22 + γ E00`. The detour matrix in `FourCycleRepairGeneral` is unnecessary.
Only its permutation names and exact-distance computations are reused.
-/

open scoped BigOperators
open Matrix
open Classical

namespace Zpd.PaperM2.SimpleFourCycle

noncomputable section

set_option linter.unusedSimpArgs false

variable {F : Type*} [Field F]

/-- The three basis indices needed by the uniform gadget. -/
def i0 (d : ℕ) (hd : 3 ≤ d) : Fin d := ⟨0, by omega⟩
def i1 (d : ℕ) (hd : 3 ≤ d) : Fin d := ⟨1, by omega⟩
def i2 (d : ℕ) (hd : 3 ≤ d) : Fin d := ⟨2, by omega⟩

/-- First path matrix. -/
def A (d : ℕ) (hd : 3 ≤ d) : Matrix (Fin d) (Fin d) F :=
  mu F d (i0 d hd) (i0 d hd)

/-- Second path matrix. -/
def B (d : ℕ) (hd : 3 ≤ d) : Matrix (Fin d) (Fin d) F :=
  mu F d (i0 d hd) (i1 d hd)

/-- Third path matrix; unlike the printed gadget, there is no `E11` summand. -/
def C (d : ℕ) (hd : 3 ≤ d) : Matrix (Fin d) (Fin d) F :=
  mu F d (i1 d hd) (i2 d hd)

/-- The final diagonal is shifted to `E22`; the only other summand is the
parametric loop at the origin. -/
def D (d : ℕ) (hd : 3 ≤ d) (γ : F) : Matrix (Fin d) (Fin d) F :=
  γ • mu F d (i0 d hd) (i0 d hd) + mu F d (i2 d hd) (i2 d hd)

/-- The uniform four-variable tuple. -/
def tuple (d : ℕ) (hd : 3 ≤ d) (γ : F) : Fin 4 → Matrix (Fin d) (Fin d) F :=
  ![A d hd, B d hd, C d hd, D d hd γ]

/-- The same four-cycle and strict lens as in the canonical repair. -/
def cycle : Equiv.Perm (Fin 4) := FourCycleRepair.cycle
def lens : Equiv.Perm (Fin 4) := FourCycleRepair.lens

lemma perm4_zero : RepairedJoinGadget.perm4 0 = 1 := FourCycleRepair.perm4_zero
lemma perm4_eighteen : RepairedJoinGadget.perm4 18 = cycle := rfl
lemma perm4_four : RepairedJoinGadget.perm4 4 = lens := rfl

/-- Identity evaluation. -/
theorem eval_id (d : ℕ) (hd : 3 ≤ d) (γ : F) :
    wordEvalPm F 4 d 1 (tuple d hd γ) = mu F d (i0 d hd) (i2 d hd) := by
  rw [← perm4_zero]
  exact by
    simp [wordEvalPm, wordProd, tuple, A, B, C, D, i0, i1, i2, mu_mul,
      mul_add, add_mul, smul_add, smul_smul, mul_assoc,
      RepairedJoinGadget.perm4, Zpd.M2Deg4.w4, Zpd.M2Deg4.tr4]

/-- Four-cycle evaluation. -/
theorem eval_cycle (d : ℕ) (hd : 3 ≤ d) (γ : F) :
    wordEvalPm F 4 d cycle (tuple d hd γ) = γ • mu F d (i0 d hd) (i2 d hd) := by
  change wordEvalPm F 4 d (RepairedJoinGadget.perm4 18) (tuple d hd γ) = _
  exact by
    simp [wordEvalPm, wordProd, tuple, A, B, C, D, i0, i1, i2, mu_mul,
      mul_add, add_mul, smul_add, smul_smul, mul_assoc,
      RepairedJoinGadget.perm4, Zpd.M2Deg4.w4, Zpd.M2Deg4.tr4]

/-- Strict-lens evaluation, with the same scalar as the four-cycle. -/
theorem eval_lens (d : ℕ) (hd : 3 ≤ d) (γ : F) :
    wordEvalPm F 4 d lens (tuple d hd γ) = γ • mu F d (i0 d hd) (i2 d hd) := by
  change wordEvalPm F 4 d (RepairedJoinGadget.perm4 4) (tuple d hd γ) = _
  exact by
    simp [wordEvalPm, wordProd, tuple, A, B, C, D, i0, i1, i2, mu_mul,
      mul_add, add_mul, smul_add, smul_smul, mul_assoc,
      RepairedJoinGadget.perm4, Zpd.M2Deg4.w4, Zpd.M2Deg4.tr4]

/-- Exact `S₄` classification: no fourth word survives. -/
theorem eval_eq_zero_of_ne (d : ℕ) (hd : 3 ≤ d) (γ : F)
    (σ : Equiv.Perm (Fin 4)) (hσ : σ ≠ 1) (hρ : σ ≠ cycle) (hη : σ ≠ lens) :
    wordEvalPm F 4 d σ (tuple d hd γ) = 0 := by
  obtain ⟨j, rfl⟩ := RepairedJoinGadget.perm4_bijective.2 σ
  fin_cases j <;>
    simp [wordEvalPm, wordProd, tuple, A, B, C, D, i0, i1, i2, mu_mul,
      mul_add, add_mul, smul_add, smul_smul, mul_assoc,
      Zpd.M2Deg4.w4, Zpd.M2Deg4.tr4,
      perm4_zero, perm4_eighteen, perm4_four] at hσ hρ hη ⊢

/-- With the strict-lens coefficient zero, only the two endpoints remain. -/
theorem evalPm_eq_endpoints (d : ℕ) (hd : 3 ≤ d) (γ : F)
    (δ : Equiv.Perm (Fin 4) → F) (hη : δ lens = 0) :
    evalPm F 4 d δ (tuple d hd γ) =
      (δ 1 + δ cycle * γ) • mu F d (i0 d hd) (i2 d hd) := by
  have hidρ : (1 : Equiv.Perm (Fin 4)) ≠ cycle := by
    intro h
    have hp : RepairedJoinGadget.perm4 0 = RepairedJoinGadget.perm4 18 := calc
      RepairedJoinGadget.perm4 0 = 1 := perm4_zero
      _ = cycle := h
      _ = RepairedJoinGadget.perm4 18 := rfl
    have h018 : (0 : Fin 24) = 18 := RepairedJoinGadget.perm4_injective hp
    exact (of_decide_eq_true rfl : (0 : Fin 24) ≠ 18) h018
  have hsub : ({1, cycle} : Finset (Equiv.Perm (Fin 4))) ⊆ Finset.univ :=
    Finset.subset_univ _
  have hsum :
      (∑ σ ∈ ({1, cycle} : Finset (Equiv.Perm (Fin 4))),
          δ σ • wordEvalPm F 4 d σ (tuple d hd γ)) =
        ∑ σ : Equiv.Perm (Fin 4), δ σ • wordEvalPm F 4 d σ (tuple d hd γ) :=
    Finset.sum_subset hsub (fun σ _hσuniv hσpair => by
      have hσid : σ ≠ 1 := by
        intro h
        subst σ
        exact hσpair (Finset.mem_insert_self 1 {cycle})
      have hσrho : σ ≠ cycle := by
        intro h
        subst σ
        exact hσpair (Finset.mem_insert_of_mem (Finset.mem_singleton_self cycle))
      by_cases hσlens : σ = lens
      · subst σ
        rw [hη, zero_smul]
      · rw [eval_eq_zero_of_ne d hd γ σ hσid hσrho hσlens, smul_zero])
  rw [evalPm, ← hsum, Finset.sum_pair hidρ, eval_id, eval_cycle,
    smul_smul, ← add_smul]

/-- Zero-locus synchronization for the simplified gadget. -/
theorem lam_eq_id_cycle_of_zeroLocus (d : ℕ) (hd : 3 ≤ d)
    (α β lam : Equiv.Perm (Fin 4) → F)
    (hαid : α 1 ≠ 0) (hαρ : α cycle ≠ 0)
    (hαlens : α lens = 0)
    (hβ : ∀ σ, β σ = lam σ * α σ)
    (hZ : ZPm F 4 d α ⊆ ZPm F 4 d β) :
    lam 1 = lam cycle := by
  let γ : F := -(α 1 / α cycle)
  have hscalarα : α 1 + α cycle * γ = 0 := by
    dsimp only [γ]
    field_simp [hαρ]
    ring
  have hαzero : evalPm F 4 d α (tuple d hd γ) = 0 := by
    rw [evalPm_eq_endpoints d hd γ α hαlens, hscalarα, zero_smul]
  have hβzero : evalPm F 4 d β (tuple d hd γ) = 0 := hZ hαzero
  have hβlens : β lens = 0 := by
    rw [hβ lens, hαlens, mul_zero]
  rw [evalPm_eq_endpoints d hd γ β hβlens] at hβzero
  have hscalarβ : β 1 + β cycle * γ = 0 := smul_mu_eq_zero F hβzero
  rw [hβ 1, hβ cycle] at hscalarβ
  have hfactor : (lam 1 - lam cycle) * (α cycle * γ) = 0 := by
    linear_combination lam 1 * hscalarα - hscalarβ
  have hαγ : α cycle * γ ≠ 0 := by
    intro hzero
    have hsum : α 1 = 0 := by
      rw [hzero, add_zero] at hscalarα
      exact hscalarα
    exact hαid hsum
  have hdiff : lam 1 - lam cycle = 0 :=
    (mul_eq_zero.mp hfactor).resolve_right hαγ
  exact sub_eq_zero.mp hdiff

/-- Minimal-pair form with a general distance and the two strict-lens bounds. -/
theorem false_of_minimal_scalar_pair_simpleFourCycle (d : ℕ) (hd : 3 ≤ d)
    (α β lam : Equiv.Perm (Fin 4) → F)
    (dist : Equiv.Perm (Fin 4) → Equiv.Perm (Fin 4) → ℕ) {ℓ : ℕ}
    (hαid : α 1 ≠ 0) (hαρ : α cycle ≠ 0) (hst : lam 1 ≠ lam cycle)
    (hmin : ∀ π₁ π₂ : Equiv.Perm (Fin 4), α π₁ ≠ 0 → α π₂ ≠ 0 →
      lam π₁ ≠ lam π₂ → ℓ ≤ dist π₁ π₂)
    (hlensId : dist lens 1 < ℓ) (hlensCycle : dist lens cycle < ℓ)
    (hβ : ∀ σ, β σ = lam σ * α σ)
    (hZ : ZPm F 4 d α ⊆ ZPm F 4 d β) : False := by
  have hαlens : α lens = 0 :=
    TranspositionSync.eq_zero_of_minimal_scalar_pair_of_dist_lt_of_dist_lt
      α lam dist hmin hαid hαρ hst hlensId hlensCycle
  have hsame : lam 1 = lam cycle :=
    lam_eq_id_cycle_of_zeroLocus d hd α β lam hαid hαρ hαlens hβ hZ
  exact hst hsame

/-- The simplified gadget closes the four-cycle minimal-pair case with the
canonical exact transposition distance. -/
theorem false_of_minimal_scalar_pair_simpleFourCycle_exactDistance
    (d : ℕ) (hd : 3 ≤ d) (α β lam : Equiv.Perm (Fin 4) → F)
    (hαid : α 1 ≠ 0) (hαρ : α cycle ≠ 0) (hst : lam 1 ≠ lam cycle)
    (hmin : ∀ π₁ π₂ : Equiv.Perm (Fin 4), α π₁ ≠ 0 → α π₂ ≠ 0 →
      lam π₁ ≠ lam π₂ →
        3 ≤ Zpd.PaperM2.JoinDistance.transpositionRank (π₂ * π₁⁻¹))
    (hβ : ∀ σ, β σ = lam σ * α σ)
    (hZ : ZPm F 4 d α ⊆ ZPm F 4 d β) : False := by
  refine false_of_minimal_scalar_pair_simpleFourCycle d hd α β lam
    (fun σ τ => Zpd.PaperM2.JoinDistance.transpositionRank (τ * σ⁻¹)) (ℓ := 3)
    hαid hαρ hst hmin ?_ ?_ hβ hZ
  · rw [one_mul]
    have h := FourCycleRepairGeneral.transpositionRank_lens_inv
    change Zpd.PaperM2.JoinDistance.transpositionRank
      (FourCycleRepair.lens⁻¹) = 2 at h
    change Zpd.PaperM2.JoinDistance.transpositionRank
      (FourCycleRepair.lens⁻¹) < 3
    rw [h]
    exact of_decide_eq_true rfl
  · have h := FourCycleRepairGeneral.transpositionRank_cycle_mul_lens_inv
    change Zpd.PaperM2.JoinDistance.transpositionRank
      (FourCycleRepair.cycle * FourCycleRepair.lens⁻¹) = 1 at h
    change Zpd.PaperM2.JoinDistance.transpositionRank
      (FourCycleRepair.cycle * FourCycleRepair.lens⁻¹) < 3
    rw [h]
    exact of_decide_eq_true rfl

end

end Zpd.PaperM2.SimpleFourCycle
