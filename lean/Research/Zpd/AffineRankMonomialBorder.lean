import Research.Zpd.AffineRankMonomialBase

/-!
# The border space `U` and its rank-at-most-two locus

This module formalizes the true part of Lemma `lem:border` of
`papers/zpd-affine-rank-monomial.tex`: the subspace `U_B` of border matrices
whose only nonzero rows are the last two has dimension `14` and rank at most
two.  It also records a counterexample to the second assertion of the paper's
Lemma `lem:border` ("every affine subspace of `U` of codimension at most three
meets `U_B`"): an affine codimension-three subspace of `U` can miss `U_B`.
-/

open Matrix
open scoped BigOperators Matrix

set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace ZpdAffineRank
namespace Monomial

variable {K : Type*} [Field K]

/-- The `14`-dimensional subspace `U_B` of border matrices whose only nonzero
rows are the last two. -/
def UB (K : Type*) [Field K] : Submodule K (Mat7 K) where
  carrier := {M : Mat7 K | ∀ i : Fin 7, i.val < 5 → ∀ j : Fin 7, M i j = 0}
  add_mem' := by
    intro A B hA hB i hi j
    simp only [Matrix.add_apply, hA i hi j, hB i hi j, add_zero]
  zero_mem' := by
    intro i hi j
    simp only [Matrix.zero_apply]
  smul_mem' := by
    intro a A hA i hi j
    simp only [Matrix.smul_apply, smul_eq_mul, hA i hi j, mul_zero]

lemma mem_UB (M : Mat7 K) :
    M ∈ UB K ↔ ∀ i : Fin 7, i.val < 5 → ∀ j : Fin 7, M i j = 0 := Iff.rfl

lemma UB_le_borderU : UB K ≤ borderU K := by
  intro M hM
  rw [mem_borderU]
  intro i j
  exact hM (fin5to7 i) i.isLt (fin5to7 j)

/-- The map taking the first five rows of a `7 × 7` matrix. -/
noncomputable def top5RowsLin (K : Type*) [Field K] :
    Mat7 K →ₗ[K] (Fin 5 × Fin 7 → K) where
  toFun M p := M (fin5to7 p.1) p.2
  map_add' A B := by
    funext p
    rfl
  map_smul' a A := by
    funext p
    rfl

lemma top5RowsLin_surjective (K : Type*) [Field K] :
    Function.Surjective (top5RowsLin K) := by
  intro f
  let M : Mat7 K := fun i j => if h : i.val < 5 then f (⟨i.val, h⟩, j) else 0
  refine ⟨M, ?_⟩
  funext p
  change M (fin5to7 p.1) p.2 = f p
  have h : (fin5to7 p.1).val < 5 := p.1.isLt
  simp only [M, h, dif_pos]
  congr 2

lemma mem_ker_top5RowsLin (M : Mat7 K) :
    M ∈ LinearMap.ker (top5RowsLin K) ↔ M ∈ UB K := by
  constructor
  · intro h i hi j
    have h0 : top5RowsLin K M = 0 := h
    have hM0 := congrFun h0 (⟨i, hi⟩, j)
    change M (fin5to7 ⟨i, hi⟩) j = 0 at hM0
    have hi_eq : fin5to7 ⟨i, hi⟩ = i := Fin.ext rfl
    simpa only [hi_eq] using hM0
  · intro h
    change top5RowsLin K M = 0
    funext p
    change M (fin5to7 p.1) p.2 = 0
    exact h (fin5to7 p.1) (by simpa only [fin5to7_val] using p.1.isLt) p.2

lemma finrank_UB : Module.finrank K (UB K) = 14 := by
  have hker : LinearMap.ker (top5RowsLin K) = UB K :=
    Submodule.ext (fun M => mem_ker_top5RowsLin M)
  have h := finrank_ker_of_surjective (K := K) (top5RowsLin K) (top5RowsLin_surjective K)
  rw [hker, finrank_Mat7] at h
  have hcod : Module.finrank K (Fin 5 × Fin 7 → K) = 35 := by
    rw [Module.finrank_fintype_fun_eq_card]
    norm_num [Fintype.card_prod]
  rw [hcod] at h
  exact h

lemma UB_rank_le_two {M : Mat7 K} (hM : M ∈ UB K) : M.rank ≤ 2 := by
  classical
  let s : Finset (Fin 7) := {fin2to7 0, fin2to7 1}
  have hsup : Function.support M.row ⊆ s := by
    intro i hi
    by_cases hi5 : i.val < 5
    · exfalso
      apply hi
      funext j
      exact hM i hi5 j
    · have hge5 : 5 ≤ i.val := Nat.le_of_not_gt hi5
      have hlt7 : i.val < 7 := i.isLt
      have hv : i.val = 5 ∨ i.val = 6 := by
        have hle6 : i.val ≤ 6 := Nat.lt_succ_iff.mp hlt7
        rcases Nat.lt_or_ge i.val 6 with hlt6 | hge6
        · left
          exact Nat.le_antisymm (Nat.lt_succ_iff.mp hlt6) hge5
        · right
          exact Nat.le_antisymm hle6 hge6
      rcases hv with hv | hv
      · have heq : i = fin2to7 0 := Fin.ext (by
          simp only [fin2to7_val, Fin.val_zero, hv] )
        rw [heq]
        simp only [s, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton, true_or]
      · have heq : i = fin2to7 1 := Fin.ext (by
          simp only [fin2to7_val, Fin.val_one, hv] )
        rw [heq]
        simp only [s, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton, or_true]
  have hcard : s.card = 2 := by
    have hne : fin2to7 (0 : Fin 2) ≠ fin2to7 1 := by
      intro h
      have hv := congrArg Fin.val h
      simp only [fin2to7_val, Fin.val_zero, Fin.val_one] at hv
      norm_num at hv
    have hnot : fin2to7 (0 : Fin 2) ∉ ({fin2to7 1} : Finset (Fin 7)) := by
      rw [Finset.mem_singleton]
      exact hne
    simp only [s, Finset.card_insert_of_notMem hnot, Finset.card_singleton]
  have h := Matrix.rank_le_card_of_support_subset M s hsup
  rw [hcard] at h
  exact h

/-! ## A counterexample to the affine-intersection assertion of `lem:border` -/

/-- The three coordinate conditions cutting out the counterexample. -/
def vec3Border (a b c : K) : Fin 3 → K :=
  fun i => match i.val with
    | 0 => a
    | 1 => b
    | _ => c

lemma fin2to7_ne_fin5to7 (i : Fin 2) (j : Fin 5) : fin2to7 i ≠ fin5to7 j := by
  intro h
  have hv := congrArg Fin.val h
  simp only [fin2to7_val, fin5to7_val] at hv
  have hlt : i.val + 5 < 5 := by
    rw [hv]
    exact j.isLt
  have hge : 5 ≤ i.val + 5 := by
    have := Nat.zero_le i.val
    exact Nat.add_le_add_right this 5
  exact Nat.not_lt_of_le hge hlt

/-- Evaluation of the three entries `(0,5),(1,5),(2,5)` of a border matrix. -/
noncomputable def borderCond (K : Type*) [Field K] :
    borderU K →ₗ[K] (Fin 3 → K) where
  toFun M := vec3Border
    (M.1 (fin5to7 0) (fin2to7 0))
    (M.1 (fin5to7 1) (fin2to7 0))
    (M.1 (fin5to7 2) (fin2to7 0))
  map_add' A B := by
    funext i
    fin_cases i <;> rfl
  map_smul' a A := by
    funext i
    fin_cases i <;> rfl

lemma fin5to7_ne {i j : Fin 5} (h : i ≠ j) : fin5to7 i ≠ fin5to7 j := by
  intro hij
  apply h
  apply Fin.ext
  have hv := congrArg Fin.val hij
  simpa only [fin5to7_val] using hv

lemma borderCond_surjective (K : Type*) [Field K] :
    Function.Surjective (borderCond K) := by
  intro y
  let C : Mat7 K :=
    Matrix.single (fin5to7 0) (fin2to7 0) (y 0) +
    Matrix.single (fin5to7 1) (fin2to7 0) (y 1) +
    Matrix.single (fin5to7 2) (fin2to7 0) (y 2)
  have hC : C ∈ borderU K := by
    rw [mem_borderU]
    intro a b
    change C (fin5to7 a) (fin5to7 b) = 0
    have hc0 : ¬ (fin2to7 0 = fin5to7 b) := fin2to7_ne_fin5to7 0 b
    have hc1 : ¬ (fin2to7 0 = fin5to7 b) := fin2to7_ne_fin5to7 0 b
    simp only [C, Matrix.add_apply, Matrix.single_apply, hc0, and_false,
      ite_false, add_zero]
  let p : borderU K := ⟨C, hC⟩
  refine ⟨p, ?_⟩
  funext i
  fin_cases i
  · change C (fin5to7 0) (fin2to7 0) = y 0
    have h10 : (fin5to7 (1 : Fin 5) : Fin 7) ≠ fin5to7 (0 : Fin 5) := by
      apply fin5to7_ne
      intro h; exact absurd (congrArg Fin.val h) (by norm_num)
    have h20 : (fin5to7 (2 : Fin 5) : Fin 7) ≠ fin5to7 (0 : Fin 5) := by
      apply fin5to7_ne
      intro h; exact absurd (congrArg Fin.val h) (by norm_num)
    simp only [C, Matrix.add_apply, Matrix.single_apply, h10, h20, false_and,
      ite_false, ite_true, add_zero, and_self]
  · change C (fin5to7 1) (fin2to7 0) = y 1
    have h01 : (fin5to7 (0 : Fin 5) : Fin 7) ≠ fin5to7 (1 : Fin 5) := by
      apply Ne.symm
      apply fin5to7_ne
      intro h; exact absurd (congrArg Fin.val h) (by norm_num)
    have h21 : (fin5to7 (2 : Fin 5) : Fin 7) ≠ fin5to7 (1 : Fin 5) := by
      apply fin5to7_ne
      intro h; exact absurd (congrArg Fin.val h) (by norm_num)
    simp only [C, Matrix.add_apply, Matrix.single_apply, h01, h21, false_and,
      ite_false, ite_true, add_zero, and_self]
    ring
  · change C (fin5to7 2) (fin2to7 0) = y 2
    have h02 : (fin5to7 (0 : Fin 5) : Fin 7) ≠ fin5to7 (2 : Fin 5) := by
      apply Ne.symm
      apply fin5to7_ne
      intro h; exact absurd (congrArg Fin.val h) (by norm_num)
    have h12 : (fin5to7 (1 : Fin 5) : Fin 7) ≠ fin5to7 (2 : Fin 5) := by
      apply Ne.symm
      apply fin5to7_ne
      intro h; exact absurd (congrArg Fin.val h) (by norm_num)
    simp only [C, Matrix.add_apply, Matrix.single_apply, h02, h12, false_and,
      ite_false, ite_true, add_zero, and_self]
    ring

/-- Base point of the counterexample: the matrix unit `E_{0,5}` in `U`. -/
def borderCounterBase (K : Type*) [Field K] : borderU K :=
  ⟨Matrix.single (fin5to7 0) (fin2to7 0) (1 : K), by
    rw [mem_borderU]
    intro a b
    change Matrix.single (fin5to7 0) (fin2to7 0) (1 : K) (fin5to7 a) (fin5to7 b) = 0
    have hc : ¬ (fin2to7 0 = fin5to7 b) := fin2to7_ne_fin5to7 0 b
    simp only [Matrix.single_apply, hc, and_false, ite_false]⟩

/-- The affine codimension-three subspace of `U` used to refute the
affine-intersection assertion of Lemma `lem:border`. -/
noncomputable def borderCounterFlat (K : Type*) [Field K] :
    AffineSubspace K (Mat7 K) :=
  affineFibre (borderU K) (borderCond K) (borderCounterBase K)

lemma borderCounterFlat_subset (K : Type*) [Field K] :
    (↑(borderCounterFlat K) : Set (Mat7 K)) ⊆ (↑(borderU K) : Set (Mat7 K)) := by
  intro M hM
  rcases (mem_affineFibre_iff.mp hM) with ⟨hMV, _⟩
  exact hMV

lemma borderCounterFlat_nonempty (K : Type*) [Field K] :
    (↑(borderCounterFlat K) : Set (Mat7 K)).Nonempty := by
  refine ⟨(borderCounterBase K).1, ?_⟩
  apply mem_affineFibre_iff.mpr
  exact ⟨(borderCounterBase K).2, rfl⟩

lemma borderCounterFlat_dim (K : Type*) [Field K] :
    Module.finrank K (borderCounterFlat K).direction = 21 := by
  rw [borderCounterFlat, finrank_affineFibre_direction_of_surjective _ _ _
    (borderCond_surjective K), finrank_borderU]

lemma borderCounterFlat_disjoint_UB (K : Type*) [Field K] :
    ∀ M ∈ borderCounterFlat K, M ∉ UB K := by
  intro M hM hUB
  rcases (mem_affineFibre_iff.mp hM) with ⟨hMV, hcond⟩
  have hp : borderCond K (borderCounterBase K) = vec3Border (1 : K) 0 0 := by
    funext i
    fin_cases i
    · change Matrix.single (fin5to7 0) (fin2to7 0) (1 : K)
          (fin5to7 0) (fin2to7 0) = 1
      simp only [Matrix.single_apply_same]
    · change Matrix.single (fin5to7 0) (fin2to7 0) (1 : K)
          (fin5to7 1) (fin2to7 0) = 0
      have hrow : ¬ (fin5to7 0 = fin5to7 1) := by
        intro h; have hv := congrArg Fin.val h; simp only [fin5to7_val] at hv; norm_num at hv
      simp only [Matrix.single_apply, hrow, false_and, ite_false]
    · change Matrix.single (fin5to7 0) (fin2to7 0) (1 : K)
          (fin5to7 2) (fin2to7 0) = 0
      have hrow : ¬ (fin5to7 0 = fin5to7 2) := by
        intro h; have hv := congrArg Fin.val h; simp only [fin5to7_val] at hv; norm_num at hv
      simp only [Matrix.single_apply, hrow, false_and, ite_false]
  have h00 : M (fin5to7 0) (fin2to7 0) = 1 := by
    have := congrFun (hcond.trans hp) 0
    simpa only [borderCond, LinearMap.coe_mk, AddHom.coe_mk, vec3Border,
      Fin.val_zero] using this
  have hzero : M (fin5to7 0) (fin2to7 0) = 0 := hUB (fin5to7 0) (by norm_num) (fin2to7 0)
  rw [hzero] at h00
  exact zero_ne_one h00

/-- The affine-intersection assertion of Lemma `lem:border` is false: the
counterexample is an affine codimension-three subspace of `U` disjoint from
`U_B`. -/
theorem border_affine_meets_UB_false (K : Type*) [Field K] :
    ¬ (∀ T : AffineSubspace K (Mat7 K),
      (↑T : Set (Mat7 K)) ⊆ (↑(borderU K) : Set (Mat7 K)) →
      (↑T : Set (Mat7 K)).Nonempty →
      21 ≤ Module.finrank K T.direction →
      ∃ M ∈ T, M ∈ UB K) := by
  intro h
  obtain ⟨M, hMT, hMUB⟩ := h (borderCounterFlat K) (borderCounterFlat_subset K)
    (borderCounterFlat_nonempty K) (by rw [borderCounterFlat_dim])
  exact borderCounterFlat_disjoint_UB K M hMT hMUB

end Monomial
end ZpdAffineRank
