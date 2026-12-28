import Research.Zpd.PaperNullstellensatzM2RepairedJoinGadget

/-!
# An all-field repair of the printed four-cycle joining gadget

The printed Case 1 tuple in Theorem 4.5 has an unwanted `E12` summand at the
rotated four-cycle. The tuple below uses the fourth matrix dimension, which
is available in the source range `4 < 2*d - 3`. Exact enumeration of `S₄`
shows that only the identity, the four-cycle `cycle`, and the strict-lens word
`lens` survive. All three evaluations are scalar multiples of one-based `E13`.

The last theorem gives the corresponding scalar synchronization from the
zero-locus inclusion. Its `α lens = 0` hypothesis is precisely what the
minimal-distance argument must supply; no general-cycle joining claim is made.
-/

open scoped BigOperators
open Matrix
open Classical

namespace Zpd.PaperM2.FourCycleRepair

noncomputable section

set_option linter.unusedSimpArgs false

variable {F : Type*} [Field F]

/-- First matrix `E11`. -/
def A : Matrix (Fin 4) (Fin 4) F := mu F 4 0 0

/-- Second matrix `E12`. -/
def B : Matrix (Fin 4) (Fin 4) F := mu F 4 0 1

/-- Third matrix, containing the detour through the fourth basis vector. -/
def C : Matrix (Fin 4) (Fin 4) F :=
  mu F 4 1 2 + mu F 4 2 1 + mu F 4 2 3 + mu F 4 3 1 + mu F 4 3 3

/-- Fourth matrix; the sign at `E24` is essential outside characteristic two. -/
def D (γ : F) : Matrix (Fin 4) (Fin 4) F :=
  γ • mu F 4 0 0 + mu F 4 1 2 - mu F 4 1 3 + mu F 4 2 2

/-- The repaired four-variable tuple. -/
def tuple (γ : F) : Fin 4 → Matrix (Fin 4) (Fin 4) F := ![A, B, C, D γ]

/-- The four-cycle `(4 3 2 1)` in one-based notation. -/
def cycle : Equiv.Perm (Fin 4) := RepairedJoinGadget.perm4 18

/-- The three-cycle `(4 3 2)` on the last three one-based labels. -/
def lens : Equiv.Perm (Fin 4) := RepairedJoinGadget.perm4 4

lemma perm4_zero : RepairedJoinGadget.perm4 0 = 1 := RepairedJoinGadget.perm4_zero
lemma perm4_eighteen : RepairedJoinGadget.perm4 18 = cycle := rfl
lemma perm4_four : RepairedJoinGadget.perm4 4 = lens := rfl

/-- The lens is two transpositions from the identity. -/
lemma lens_eq_two_swaps : lens = Equiv.swap 1 2 * Equiv.swap 1 3 := by
  change RepairedJoinGadget.perm4 4 = Equiv.swap 1 2 * Equiv.swap 1 3
  ext i
  fin_cases i <;> exact of_decide_eq_true rfl

/-- The four-cycle is one further transposition from the lens. -/
lemma cycle_eq_lens_mul_swap : cycle = lens * Equiv.swap 0 1 := by
  change RepairedJoinGadget.perm4 18 = RepairedJoinGadget.perm4 4 * Equiv.swap 0 1
  ext i
  fin_cases i <;> exact of_decide_eq_true rfl

/-- In the source paper's left-action distance, the relative permutation is
also a single transposition. -/
lemma cycle_mul_lens_inv : cycle * lens⁻¹ = Equiv.swap 0 3 := by
  rw [cycle_eq_lens_mul_swap, ← Equiv.swap_apply_apply]
  change Equiv.swap (0 : Fin 4) 3 = Equiv.swap 0 3
  rfl

/-- Identity evaluation. -/
theorem eval_id (γ : F) :
    wordEvalPm F 4 4 1 (tuple γ) = mu F 4 0 2 := by
  rw [← perm4_zero]
  exact by
    simp [wordEvalPm, wordProd, tuple, A, B, C, D, mu_mul, mul_add, add_mul,
      sub_mul, mul_sub, smul_add, smul_smul, mul_assoc,
      RepairedJoinGadget.perm4, Zpd.M2Deg4.w4, Zpd.M2Deg4.tr4]

/-- Four-cycle evaluation, now without the printed extra `E12` summand. -/
theorem eval_cycle (γ : F) :
    wordEvalPm F 4 4 cycle (tuple γ) = γ • mu F 4 0 2 := by
  change wordEvalPm F 4 4 (RepairedJoinGadget.perm4 18) (tuple γ) = _
  exact by
    simp [wordEvalPm, wordProd, tuple, A, B, C, D, mu_mul, mul_add, add_mul,
      sub_mul, mul_sub, smul_add, smul_smul, mul_assoc,
      RepairedJoinGadget.perm4, Zpd.M2Deg4.w4, Zpd.M2Deg4.tr4]

/-- The unique additional nonzero word has the same scalar as the cycle. -/
theorem eval_lens (γ : F) :
    wordEvalPm F 4 4 lens (tuple γ) = γ • mu F 4 0 2 := by
  change wordEvalPm F 4 4 (RepairedJoinGadget.perm4 4) (tuple γ) = _
  exact by
    simp [wordEvalPm, wordProd, tuple, A, B, C, D, mu_mul, mul_add, add_mul,
      sub_mul, mul_sub, smul_add, smul_smul, mul_assoc,
      RepairedJoinGadget.perm4, Zpd.M2Deg4.w4, Zpd.M2Deg4.tr4]

/-- All words other than the identity, `cycle`, and `lens` vanish. -/
theorem eval_eq_zero_of_ne (γ : F) (σ : Equiv.Perm (Fin 4))
    (hσ : σ ≠ 1) (hρ : σ ≠ cycle) (hη : σ ≠ lens) :
    wordEvalPm F 4 4 σ (tuple γ) = 0 := by
  obtain ⟨j, rfl⟩ := RepairedJoinGadget.perm4_bijective.2 σ
  fin_cases j <;>
    simp [wordEvalPm, wordProd, tuple, A, B, C, D, mu_mul, mul_add, add_mul,
      sub_mul, mul_sub, smul_add, smul_smul, mul_assoc,
      Zpd.M2Deg4.w4, Zpd.M2Deg4.tr4,
      perm4_zero, perm4_eighteen, perm4_four] at hσ hρ hη ⊢

/-- If the strict-lens coefficient vanishes, the whole evaluation reduces to
its two endpoint words. -/
theorem evalPm_eq_endpoints (γ : F) (δ : Equiv.Perm (Fin 4) → F)
    (hη : δ lens = 0) :
    evalPm F 4 4 δ (tuple γ) = (δ 1 + δ cycle * γ) • mu F 4 0 2 := by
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
          δ σ • wordEvalPm F 4 4 σ (tuple γ)) =
        ∑ σ : Equiv.Perm (Fin 4), δ σ • wordEvalPm F 4 4 σ (tuple γ) :=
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
      · rw [eval_eq_zero_of_ne γ σ hσid hσrho hσlens, smul_zero])
  rw [evalPm, ← hsum, Finset.sum_pair hidρ, eval_id, eval_cycle,
    smul_smul, ← add_smul]

/-- Repaired scalar synchronization for the identity and one four-cycle.
The strict-lens coefficient is the only extra input required by the
minimal-distance argument. -/
theorem lam_eq_id_cycle_of_zeroLocus
    (α β lam : Equiv.Perm (Fin 4) → F)
    (hαid : α 1 ≠ 0) (hαρ : α cycle ≠ 0)
    (hαlens : α lens = 0)
    (hβ : ∀ σ, β σ = lam σ * α σ)
    (hZ : ZPm F 4 4 α ⊆ ZPm F 4 4 β) :
    lam 1 = lam cycle := by
  let γ : F := -(α 1 / α cycle)
  have hscalarα : α 1 + α cycle * γ = 0 := by
    dsimp only [γ]
    field_simp [hαρ]
    ring
  have hαzero : evalPm F 4 4 α (tuple γ) = 0 := by
    rw [evalPm_eq_endpoints γ α hαlens, hscalarα, zero_smul]
  have hβzero : evalPm F 4 4 β (tuple γ) = 0 := hZ hαzero
  have hβlens : β lens = 0 := by
    rw [hβ lens, hαlens, mul_zero]
  rw [evalPm_eq_endpoints γ β hβlens] at hβzero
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

end

end Zpd.PaperM2.FourCycleRepair
