import Research.Zpd.AffineRankMonomialRankOne

/-!
# The rank-one span inside the full multiplication kernel (`lem:rankone-V`)

This module formalizes Lemma `lem:rankone-V` of
`papers/zpd-affine-rank-monomial.tex`: the span `V_K^{(1)}` of rank-at-most-one
matrices in `V_K` equals `U ⊕ K^{(1)}`.
-/

open Matrix
open scoped BigOperators Matrix

set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace ZpdAffineRank
namespace Monomial

variable {K : Type*} [Field K]

lemma single_smul_one_gen {n : ℕ} (i j : Fin n) (a : K) :
    Matrix.single i j a = a • Matrix.single i j (1 : K) := by
  ext r c
  simp only [Matrix.single_apply, Matrix.smul_apply, smul_eq_mul]
  by_cases h : i = r ∧ j = c
  · rw [if_pos h, if_pos h, mul_one]
  · rw [if_neg h, if_neg h, mul_zero]

/-- The row-embedding `K^5 → K^7` appending two zero coordinates. -/
def rowEmbedLin (K : Type*) [Field K] : (Fin 5 → K) →ₗ[K] (Fin 7 → K) where
  toFun w := fun j => if h : j.val < 5 then w ⟨j.val, h⟩ else 0
  map_add' u v := by
    funext j
    by_cases h : j.val < 5
    · simp only [Pi.add_apply, dif_pos h]
    · simp only [Pi.add_apply, dif_neg h, add_zero, zero_add]
  map_smul' a u := by
    funext j
    by_cases h : j.val < 5
    · simp only [Pi.smul_apply, dif_pos h, RingHom.id_apply]
    · simp only [Pi.smul_apply, dif_neg h, RingHom.id_apply, smul_zero]

@[simp] lemma rowEmbedLin_apply (w : Fin 5 → K) (j : Fin 7) :
    rowEmbedLin K w j = if h : j.val < 5 then w ⟨j.val, h⟩ else 0 := rfl

lemma rowEmbedLin_injective (K : Type*) [Field K] :
    Function.Injective (rowEmbedLin K) := by
  intro u v h
  funext i
  have hi := congrFun h (fin5to7 i)
  change (if h' : (fin5to7 i).val < 5 then u ⟨(fin5to7 i).val, h'⟩ else 0) =
    (if h' : (fin5to7 i).val < 5 then v ⟨(fin5to7 i).val, h'⟩ else 0) at hi
  have hlt : (fin5to7 i).val < 5 := by simpa only [fin5to7_val] using i.isLt
  rw [dif_pos hlt, dif_pos hlt] at hi
  simpa only [fin5to7_val] using hi

/-- Embedding into the top-left block preserves matrix rank. -/
lemma rank_emb5_eq (C : Mat5 K) : (emb5 K C).rank = C.rank := by
  rw [← Matrix.finrank_span_range_row (emb5 K C),
    ← Matrix.finrank_span_range_row C]
  have hspan : Submodule.span K (Set.range (emb5 K C).row) =
      Submodule.map (rowEmbedLin K) (Submodule.span K (Set.range C.row)) := by
    rw [Submodule.map_span]
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      by_cases hi : i.val < 5
      · let i5 : Fin 5 := ⟨i.val, hi⟩
        have hrow : (emb5 K C).row i = rowEmbedLin K (C.row i5) := by
          funext j
          simp only [Matrix.row, rowEmbedLin_apply]
          by_cases hj : j.val < 5
          · simp only [emb5, dif_pos (show i.val < 5 ∧ j.val < 5 from ⟨hi, hj⟩),
              dif_pos hj]
            rfl
          · have hpair : ¬ (i.val < 5 ∧ j.val < 5) := fun hh => hj hh.2
            simp only [emb5, dif_neg hpair, dif_neg hj]
        rw [hrow]
        apply Submodule.subset_span
        exact ⟨C.row i5, ⟨i5, rfl⟩, rfl⟩
      · have hrow0 : (emb5 K C).row i = 0 := by
          funext j
          simp only [Matrix.row, Pi.zero_apply]
          have hpair : ¬ (i.val < 5 ∧ j.val < 5) := fun hh => hi hh.1
          simp only [emb5, dif_neg hpair]
        rw [hrow0]
        exact Submodule.zero_mem _
    · apply Submodule.span_le.mpr
      rintro _ ⟨w, ⟨a, rfl⟩, rfl⟩
      have hrow : rowEmbedLin K (C.row a) = (emb5 K C).row (fin5to7 a) := by
        funext j
        simp only [Matrix.row, rowEmbedLin_apply]
        by_cases hj : j.val < 5
        · rw [dif_pos hj]
          simp only [emb5]
          rw [dif_pos (show (fin5to7 a).val < 5 ∧ j.val < 5 from ⟨a.isLt, hj⟩)]
          rfl
        · rw [dif_neg hj]
          simp only [emb5]
          have hpair : ¬ ((fin5to7 a).val < 5 ∧ j.val < 5) := fun hh => hj hh.2
          rw [dif_neg hpair]
      rw [hrow]
      exact Submodule.subset_span ⟨fin5to7 a, rfl⟩
  rw [hspan]
  have hinj := rowEmbedLin_injective K
  let e := Submodule.equivMapOfInjective (rowEmbedLin K) hinj
    (Submodule.span K (Set.range C.row))
  exact (e.finrank_eq).symm

lemma rank_single_one_gen {n : ℕ} (i j : Fin n) :
    (Matrix.single i j (1 : K)).rank = 1 := by
  classical
  have heq := Matrix.single_eq_single_vecMulVec_single (α := K) i j
  have hle : (Matrix.single i j (1 : K)).rank ≤ 1 := by
    rw [heq]
    exact Matrix.rank_vecMulVec_le (Pi.single i (1 : K)) (Pi.single j (1 : K))
  have hpos : 1 ≤ (Matrix.single i j (1 : K)).rank := by
    let r : Fin 1 → Fin n := fun _ => i
    let c : Fin 1 → Fin n := fun _ => j
    have hdet : ((Matrix.single i j (1 : K)).submatrix r c).det ≠ 0 := by
      simp only [Matrix.det_fin_one]
      change Matrix.single i j (1 : K) i j ≠ 0
      rw [Matrix.single_apply_same]
      exact one_ne_zero
    have hrank : ((Matrix.single i j (1 : K)).submatrix r c).rank = 1 := by
      rw [Matrix.rank_of_det_ne_zero hdet, Fintype.card_fin]
    have hle' := Matrix.rank_submatrix_le_of_finite_height
      (Matrix.single i j (1 : K)) r c
    rw [hrank] at hle'
    exact hle'
  exact le_antisymm hle hpos

lemma single_mem_borderU {i j : Fin 7} (h : ¬ (i.val < 5 ∧ j.val < 5)) :
    Matrix.single i j (1 : K) ∈ borderU K := by
  rw [mem_borderU]
  intro a b
  change Matrix.single i j (1 : K) (fin5to7 a) (fin5to7 b) = 0
  rw [Matrix.single_apply]
  apply if_neg
  intro hc
  apply h
  constructor
  · rw [hc.1]
    exact a.isLt
  · rw [hc.2]
    exact b.isLt

/-- `borderU` viewed as a subspace of `V_K`. -/
def borderUInV (K : Type*) [Field K] : Submodule K (Vmon K) :=
  Submodule.comap (Submodule.subtype (Vmon K)) (borderU K)

lemma mem_borderUInV (z : Vmon K) : z ∈ borderUInV K ↔ z.1 ∈ borderU K := Iff.rfl

/-- The rank-one span inside `V_K`. -/
def VOne (K : Type*) [Field K] : Submodule K (Vmon K) :=
  Submodule.span K {z : Vmon K | z.1.rank ≤ 1}

/-- Embedding `K_S` into `V_K` as a linear map. -/
noncomputable def embKSLin (K : Type*) [Field K] : KSpace K →ₗ[K] Vmon K where
  toFun C := ⟨emb5 K C.1, (emb5_mem_Vmon_iff C.1).mpr C.2⟩
  map_add' A B := by
    apply Subtype.ext
    change emb5 K (A.1 + B.1) = emb5 K A.1 + emb5 K B.1
    rw [← emb5Linear_apply, ← emb5Linear_apply, ← emb5Linear_apply]
    exact map_add (emb5Linear K) A.1 B.1
  map_smul' a A := by
    apply Subtype.ext
    change emb5 K (a • A.1) = a • emb5 K A.1
    rw [← emb5Linear_apply, ← emb5Linear_apply]
    exact map_smul (emb5Linear K) a A.1

/-- The image of `K^{(1)}` inside `V_K`. -/
noncomputable def embKOneInV (K : Type*) [Field K] : Submodule K (Vmon K) :=
  (KOne K).map (embKSLin K)

lemma borderUInV_le_VOne : borderUInV K ≤ VOne K := by
  intro z hz
  have hborder : z.1 ∈ borderU K := hz
  have hmat : z.1 = ∑ i : Fin 7, ∑ j : Fin 7, z.1 i j • Matrix.single i j (1 : K) := by
    calc z.1 = ∑ i : Fin 7, ∑ j : Fin 7, Matrix.single i j (z.1 i j) :=
          Matrix.matrix_eq_sum_single z.1
      _ = ∑ i : Fin 7, ∑ j : Fin 7, z.1 i j • Matrix.single i j (1 : K) := by
          apply Finset.sum_congr rfl
          intro i _
          apply Finset.sum_congr rfl
          intro j _
          exact single_smul_one_gen i j (z.1 i j)
  have hsum : z = ∑ i : Fin 7, ∑ j : Fin 7,
      if h : i.val < 5 ∧ j.val < 5 then 0 else
        z.1 i j • (⟨Matrix.single i j (1 : K),
          borderU_le_Vmon (single_mem_borderU (by intro hh; exact h hh))⟩ : Vmon K) := by
    apply Subtype.ext
    change z.1 = (∑ i : Fin 7, ∑ j : Fin 7,
      if h : i.val < 5 ∧ j.val < 5 then 0 else
        z.1 i j • (⟨Matrix.single i j (1 : K), _⟩ : Vmon K)).1
    simp only [Submodule.coe_sum, Submodule.coe_smul, Submodule.coe_mk,
      ZeroMemClass.coe_zero, add_zero]
    conv_lhs => rw [hmat]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : i.val < 5 ∧ j.val < 5
    · rw [dif_pos h]
      have hzero : z.1 i j = 0 := by
        rw [mem_borderU] at hborder
        exact hborder ⟨i.val, h.1⟩ ⟨j.val, h.2⟩
      rw [hzero, zero_smul]
      simp only [ZeroMemClass.coe_zero]
    · rw [dif_neg h]
      simp only [Submodule.coe_smul, lowerUnit, Submodule.coe_mk]
  rw [hsum]
  apply Submodule.sum_mem
  intro i _
  apply Submodule.sum_mem
  intro j _
  by_cases h : i.val < 5 ∧ j.val < 5
  · rw [dif_pos h]
    exact (VOne K).zero_mem
  · rw [dif_neg h]
    apply Submodule.smul_mem
    apply Submodule.subset_span
    change (Matrix.single i j (1 : K)).rank ≤ 1
    rw [rank_single_one_gen i j]

lemma embKOneInV_le_VOne : embKOneInV K ≤ VOne K := by
  intro z hz
  rw [embKOneInV, Submodule.mem_map] at hz
  rcases hz with ⟨C, hC, rfl⟩
  let P : Submodule K (KSpace K) := Submodule.comap (embKSLin K) (VOne K)
  have hP : KOne K ≤ P := by
    rw [KOne]
    apply Submodule.span_le.mpr
    intro D hD
    change embKSLin K D ∈ VOne K
    apply Submodule.subset_span
    change (embKSLin K D).1.rank ≤ 1
    change (emb5 K D.1).rank ≤ 1
    rw [rank_emb5_eq]
    exact hD
  exact hP hC

lemma lem_rankone_V :
    VOne K = borderUInV K ⊔ embKOneInV K := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    intro z hz
    let C : KSpace K :=
      ⟨topLeftLin K z.1, (mem_Vmon_iff z.1).mp z.2⟩
    have hCrank : C.1.rank ≤ 1 := by
      have hsub : (topLeftLin K z.1).rank ≤ z.1.rank := by
        change (z.1.submatrix fin5to7 fin5to7).rank ≤ z.1.rank
        exact Matrix.rank_submatrix_le_of_finite_height z.1 fin5to7 fin5to7
      exact le_trans hsub hz
    have hCmem : C ∈ KOne K := Submodule.subset_span hCrank
    have hemb : embKSLin K C ∈ embKOneInV K :=
      Submodule.mem_map.mpr ⟨C, hCmem, rfl⟩
    have hrem : z - embKSLin K C ∈ borderUInV K := by
      change (z - embKSLin K C).1 ∈ borderU K
      change topLeftLin K (z.1 - (embKSLin K C).1) = 0
      have hval : (embKSLin K C).1 = emb5 K C.1 := rfl
      rw [hval, map_sub, topLeft_emb5]
      change C.1 - C.1 = 0
      exact sub_self _
    have hsum : embKSLin K C + (z - embKSLin K C) = z := by abel
    rw [← hsum]
    have hmem := Submodule.add_mem_sup hrem hemb
    have hcomm : (z - embKSLin K C) + embKSLin K C =
        embKSLin K C + (z - embKSLin K C) := add_comm _ _
    rw [hcomm] at hmem
    exact hmem
  · exact sup_le borderUInV_le_VOne embKOneInV_le_VOne

end Monomial
end ZpdAffineRank
