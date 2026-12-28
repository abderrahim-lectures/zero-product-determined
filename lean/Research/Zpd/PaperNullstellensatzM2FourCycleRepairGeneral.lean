import Research.Zpd.PaperNullstellensatzM2FourCycleRepair
import Research.Zpd.PaperNullstellensatzM2CycleDistance
import Research.Zpd.PaperNullstellensatzM2SourcePencil
import Mathlib.GroupTheory.Perm.Cycle.Concrete

/-!
# The repaired four-cycle gadget in every source-range matrix dimension

This is the `d ≥ 4` version of `FourCycleRepair`.  The four distinguished basis
vectors are embedded in `Fin d`; no block-diagonal extension or additional
matrix entries are used.  The same 24-word enumeration proves the exact
endpoint and strict-lens evaluations and the zero-locus scalar synchronization.
-/

open scoped BigOperators
open Matrix
open Classical

namespace Zpd.PaperM2.FourCycleRepairGeneral

noncomputable section

set_option linter.unusedSimpArgs false

variable {F : Type*} [Field F]

/-- Four embedded basis indices in a matrix algebra of dimension at least four. -/
def i0 (d : ℕ) (hd : 4 ≤ d) : Fin d := ⟨0, by omega⟩
def i1 (d : ℕ) (hd : 4 ≤ d) : Fin d := ⟨1, by omega⟩
def i2 (d : ℕ) (hd : 4 ≤ d) : Fin d := ⟨2, by omega⟩
def i3 (d : ℕ) (hd : 4 ≤ d) : Fin d := ⟨3, by omega⟩

/-- First matrix `E11`. -/
def A (d : ℕ) (hd : 4 ≤ d) : Matrix (Fin d) (Fin d) F :=
  mu F d (i0 d hd) (i0 d hd)

/-- Second matrix `E12`. -/
def B (d : ℕ) (hd : 4 ≤ d) : Matrix (Fin d) (Fin d) F :=
  mu F d (i0 d hd) (i1 d hd)

/-- Third matrix, containing the detour through the fourth basis vector. -/
def C (d : ℕ) (hd : 4 ≤ d) : Matrix (Fin d) (Fin d) F :=
  mu F d (i1 d hd) (i2 d hd) + mu F d (i2 d hd) (i1 d hd) +
    mu F d (i2 d hd) (i3 d hd) + mu F d (i3 d hd) (i1 d hd) +
    mu F d (i3 d hd) (i3 d hd)

/-- Fourth matrix; the sign at `E24` is essential outside characteristic two. -/
def D (d : ℕ) (hd : 4 ≤ d) (γ : F) : Matrix (Fin d) (Fin d) F :=
  γ • mu F d (i0 d hd) (i0 d hd) + mu F d (i1 d hd) (i2 d hd) -
    mu F d (i1 d hd) (i3 d hd) + mu F d (i2 d hd) (i2 d hd)

/-- The repaired four-variable tuple in `M_d(F)`. -/
def tuple (d : ℕ) (hd : 4 ≤ d) (γ : F) : Fin 4 → Matrix (Fin d) (Fin d) F :=
  ![A d hd, B d hd, C d hd, D d hd γ]

/-- The four-cycle `(4 3 2 1)` in one-based notation. -/
def cycle : Equiv.Perm (Fin 4) := FourCycleRepair.cycle

/-- The three-cycle `(4 3 2)` on the last three one-based labels. -/
def lens : Equiv.Perm (Fin 4) := FourCycleRepair.lens

lemma perm4_zero : RepairedJoinGadget.perm4 0 = 1 := FourCycleRepair.perm4_zero
lemma perm4_eighteen : RepairedJoinGadget.perm4 18 = cycle := rfl
lemma perm4_four : RepairedJoinGadget.perm4 4 = lens := rfl

/-- Identity evaluation in every dimension `d ≥ 4`. -/
theorem eval_id (d : ℕ) (hd : 4 ≤ d) (γ : F) :
    wordEvalPm F 4 d 1 (tuple d hd γ) = mu F d (i0 d hd) (i2 d hd) := by
  rw [← perm4_zero]
  exact by
    simp [wordEvalPm, wordProd, tuple, A, B, C, D, i0, i1, i2, i3,
      Fin.ext_iff, mu_mul, mul_add, add_mul, sub_mul, mul_sub,
      smul_add, smul_smul, mul_assoc, RepairedJoinGadget.perm4,
      Zpd.M2Deg4.w4, Zpd.M2Deg4.tr4]

/-- Four-cycle evaluation in every dimension `d ≥ 4`. -/
theorem eval_cycle (d : ℕ) (hd : 4 ≤ d) (γ : F) :
    wordEvalPm F 4 d cycle (tuple d hd γ) = γ • mu F d (i0 d hd) (i2 d hd) := by
  change wordEvalPm F 4 d (RepairedJoinGadget.perm4 18) (tuple d hd γ) = _
  exact by
    simp [wordEvalPm, wordProd, tuple, A, B, C, D, i0, i1, i2, i3,
      Fin.ext_iff, mu_mul, mul_add, add_mul, sub_mul, mul_sub,
      smul_add, smul_smul, mul_assoc, RepairedJoinGadget.perm4,
      Zpd.M2Deg4.w4, Zpd.M2Deg4.tr4]

/-- Strict-lens evaluation in every dimension `d ≥ 4`. -/
theorem eval_lens (d : ℕ) (hd : 4 ≤ d) (γ : F) :
    wordEvalPm F 4 d lens (tuple d hd γ) = γ • mu F d (i0 d hd) (i2 d hd) := by
  change wordEvalPm F 4 d (RepairedJoinGadget.perm4 4) (tuple d hd γ) = _
  exact by
    simp [wordEvalPm, wordProd, tuple, A, B, C, D, i0, i1, i2, i3,
      Fin.ext_iff, mu_mul, mul_add, add_mul, sub_mul, mul_sub,
      smul_add, smul_smul, mul_assoc, RepairedJoinGadget.perm4,
      Zpd.M2Deg4.w4, Zpd.M2Deg4.tr4]

/-- Every other word vanishes in every dimension `d ≥ 4`. -/
theorem eval_eq_zero_of_ne (d : ℕ) (hd : 4 ≤ d) (γ : F)
    (σ : Equiv.Perm (Fin 4)) (hσ : σ ≠ 1) (hρ : σ ≠ cycle) (hη : σ ≠ lens) :
    wordEvalPm F 4 d σ (tuple d hd γ) = 0 := by
  obtain ⟨j, rfl⟩ := RepairedJoinGadget.perm4_bijective.2 σ
  fin_cases j <;>
    simp [wordEvalPm, wordProd, tuple, A, B, C, D, i0, i1, i2, i3,
      Fin.ext_iff, mu_mul, mul_add, add_mul, sub_mul, mul_sub,
      smul_add, smul_smul, mul_assoc, Zpd.M2Deg4.w4, Zpd.M2Deg4.tr4,
      perm4_zero, perm4_eighteen, perm4_four] at hσ hρ hη ⊢

/-- Two-endpoint reduction of the full multilinear evaluation. -/
theorem evalPm_eq_endpoints (d : ℕ) (hd : 4 ≤ d) (γ : F)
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

/-- Repaired scalar synchronization for one four-cycle in every matrix
dimension `d ≥ 4`.  The strict-lens coefficient remains the exact input that
must come from the minimal-distance argument. -/
theorem lam_eq_id_cycle_of_zeroLocus (d : ℕ) (hd : 4 ≤ d)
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

/-- The repaired four-cycle case rules out a minimal unequal-scalar pair.
The two lens bounds are proved for the genuine transposition distance by the
swap factorizations in `FourCycleRepair`; they are left as arguments here so
this connector does not introduce a competing distance definition. -/
theorem false_of_minimal_scalar_pair_fourCycle (d : ℕ) (hd : 4 ≤ d)
    (α β lam : Equiv.Perm (Fin 4) → F) (dist : Equiv.Perm (Fin 4) →
      Equiv.Perm (Fin 4) → ℕ) {ℓ : ℕ}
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

/-- The strict lens is the explicit three-cycle `[1,3,2]`, hence an
`IsCycle` witness without any decision procedure. -/
lemma isCycle_lens : lens.IsCycle := by
  have heq : lens = [1, 3, 2].formPerm := by
    change RepairedJoinGadget.perm4 4 = [1, 3, 2].formPerm
    ext i
    fin_cases i <;> exact of_decide_eq_true rfl
  rw [heq]
  exact List.isCycle_formPerm (of_decide_eq_true rfl) (of_decide_eq_true rfl)

/-- The four-cycle is the explicit cycle `[0,3,2,1]`. -/
lemma isCycle_cycle : cycle.IsCycle := by
  have heq : cycle = [0, 3, 2, 1].formPerm := by
    change RepairedJoinGadget.perm4 18 = [0, 3, 2, 1].formPerm
    ext i
    fin_cases i <;> exact of_decide_eq_true rfl
  rw [heq]
  exact List.isCycle_formPerm (of_decide_eq_true rfl) (of_decide_eq_true rfl)

/-- The strict-lens permutation has exact transposition rank two. -/
lemma transpositionRank_lens :
    Zpd.PaperM2.JoinDistance.transpositionRank lens = 2 := by
  have hcard : lens.supportFinset.card = 3 := of_decide_eq_true rfl
  have hrank := Zpd.PaperM2.JoinDistance.transpositionRank_of_isCycle isCycle_lens
  exact by omega

/-- The four-cycle has exact transposition rank three. -/
lemma transpositionRank_cycle :
    Zpd.PaperM2.JoinDistance.transpositionRank cycle = 3 := by
  have hcard : cycle.supportFinset.card = 4 := of_decide_eq_true rfl
  have hrank := Zpd.PaperM2.JoinDistance.transpositionRank_of_isCycle isCycle_cycle
  exact by omega

/-- Inverting the strict lens preserves its exact rank, using the same cycle
and support formulas rather than kernel evaluation. -/
lemma transpositionRank_lens_inv :
    Zpd.PaperM2.JoinDistance.transpositionRank lens⁻¹ = 2 := by
  have hcard : lens.supportFinset.card = 3 := of_decide_eq_true rfl
  have hrank := Zpd.PaperM2.JoinDistance.transpositionRank_of_isCycle isCycle_lens.inv
  rw [Equiv.Perm.supportFinset_inv, hcard] at hrank
  exact by omega

/-- The relative permutation from the strict lens to the four-cycle is one
transposition, so its exact rank is one. -/
lemma transpositionRank_cycle_mul_lens_inv :
    Zpd.PaperM2.JoinDistance.transpositionRank (cycle * lens⁻¹) = 1 := by
  change Zpd.PaperM2.JoinDistance.transpositionRank
    (FourCycleRepair.cycle * FourCycleRepair.lens⁻¹) = 1
  rw [FourCycleRepair.cycle_mul_lens_inv]
  have hne : (0 : Fin 4) ≠ 3 := of_decide_eq_true rfl
  have hrank := Zpd.PaperM2.JoinDistance.transpositionRank_of_isCycle
    (Equiv.Perm.isCycle_swap hne)
  rw [Equiv.Perm.card_supportFinset_swap hne] at hrank
  exact by omega

/-- Four-cycle minimal-pair contradiction with the genuine relative
transposition distance.  The lens is at distance two from the identity and at
distance one from the four-cycle, while the unequal-scalar pair has minimum
distance at least three.  No support-size surrogate or arbitrary `dist` input
remains. -/
theorem false_of_minimal_scalar_pair_fourCycle_exactDistance (d : ℕ) (hd : 4 ≤ d)
    (α β lam : Equiv.Perm (Fin 4) → F)
    (hαid : α 1 ≠ 0) (hαρ : α cycle ≠ 0) (hst : lam 1 ≠ lam cycle)
    (hmin : ∀ π₁ π₂ : Equiv.Perm (Fin 4), α π₁ ≠ 0 → α π₂ ≠ 0 →
      lam π₁ ≠ lam π₂ →
        3 ≤ Zpd.PaperM2.JoinDistance.transpositionRank (π₂ * π₁⁻¹))
    (hβ : ∀ σ, β σ = lam σ * α σ)
    (hZ : ZPm F 4 d α ⊆ ZPm F 4 d β) : False := by
  -- Apply the general repair with the exact cycle-rank distance.
  refine false_of_minimal_scalar_pair_fourCycle d hd α β lam
    (fun σ τ => Zpd.PaperM2.JoinDistance.transpositionRank (τ * σ⁻¹)) (ℓ := 3)
    hαid hαρ hst hmin ?_ ?_ hβ hZ
  · -- `dist lens 1 = 2 < 3` by the inverse-lens computation.
    change Zpd.PaperM2.JoinDistance.transpositionRank (1 * lens⁻¹) < 3
    rw [one_mul, transpositionRank_lens_inv]
    exact of_decide_eq_true rfl
  · -- `dist lens cycle = 1 < 3` by the relative-swap computation.
    change Zpd.PaperM2.JoinDistance.transpositionRank (cycle * lens⁻¹) < 3
    rw [transpositionRank_cycle_mul_lens_inv]
    exact of_decide_eq_true rfl

end

end Zpd.PaperM2.FourCycleRepairGeneral
