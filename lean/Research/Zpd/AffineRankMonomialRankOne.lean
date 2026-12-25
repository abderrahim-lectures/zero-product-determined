import Research.Zpd.AffineRankMonomialBase

/-!
# Rank-one matrices in `K_S` and in the kernel `V_K`

This module formalizes Lemma `lem:rankone` (the rank-one span `K^{(1)}` is the
ten-dimensional lower-triangular coordinate subspace) of
`papers/zpd-affine-rank-monomial.tex`.
-/

open Matrix
open scoped BigOperators Matrix

set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace ZpdAffineRank
namespace Monomial

variable {K : Type*} [Field K]

/-- The coordinate subspace of `M_5(K)` on the ten positions `i+j >= 5`. -/
def lowerS (K : Type*) [Field K] : Submodule K (Mat5 K) where
  carrier := {C | ∀ i j : Fin 5, i.val + j.val < 5 → C i j = 0}
  add_mem' := by
    intro A B hA hB i j h
    simp only [Matrix.add_apply, hA i j h, hB i j h, add_zero]
  zero_mem' := by
    intro i j h
    simp only [Matrix.zero_apply]
  smul_mem' := by
    intro a A hA i j h
    simp only [Matrix.smul_apply, smul_eq_mul, hA i j h, mul_zero]

lemma mem_lowerS (C : Mat5 K) :
    C ∈ lowerS K ↔ ∀ i j : Fin 5, i.val + j.val < 5 → C i j = 0 := Iff.rfl

lemma lowerS_le_KSpace : lowerS K <= KSpace K := by
  intro C hC
  rw [mem_KSpace]
  intro k
  apply Finset.sum_eq_zero
  intro i _
  apply Finset.sum_eq_zero
  intro j _
  by_cases h : (i : Nat) + (j : Nat) = (k : Nat)
  · rw [if_pos h, hC i j (by rw [h]; exact k.isLt)]
  · rw [if_neg h]

/-! ## Dimension ten of the lower-triangular coordinate subspace -/

/-- The set of ten index pairs `(i,j)` with `i+j >= 5`. -/
def lowIdxSet : Finset (Fin 5 × Fin 5) :=
  Finset.univ.filter (fun p : Fin 5 × Fin 5 => 5 <= p.1.val + p.2.val)

lemma lowIdxSet_card : lowIdxSet.card = 10 := by rfl

/-- Coordinate equivalence between `lowerS` and functions on its support. -/
noncomputable def lowerSEquiv :
    lowerS K ≃ₗ[K] ({p : Fin 5 × Fin 5 // 5 <= p.1.val + p.2.val} → K) where
  toFun M p := M.1 p.1.1 p.1.2
  map_add' A B := by
    funext p
    rfl
  map_smul' a A := by
    funext p
    rfl
  invFun f :=
    ⟨fun i j => if h : 5 <= i.val + j.val then f ⟨(i, j), h⟩ else 0, by
      intro i j hij
      have hnot : ¬ 5 <= i.val + j.val := Nat.not_le.mpr hij
      dsimp only
      exact dif_neg hnot⟩
  left_inv M := by
    apply Subtype.ext
    ext i j
    change (if h : 5 <= i.val + j.val then M.1 i j else 0) = M.1 i j
    by_cases h : 5 <= i.val + j.val
    · rw [dif_pos h]
    · rw [dif_neg h]
      exact (M.2 i j (Nat.lt_of_not_ge h)).symm
  right_inv f := by
    funext p
    change (if h : 5 <= p.1.1.val + p.1.2.val then f ⟨(p.1.1, p.1.2), h⟩ else 0) = f p
    have hp := p.2
    rw [dif_pos hp]

lemma finrank_lowerS : Module.finrank K (lowerS K) = 10 := by
  rw [LinearEquiv.finrank_eq (lowerSEquiv (K := K))]
  rw [Module.finrank_fintype_fun_eq_card]
  have hcard : Fintype.card {p : Fin 5 × Fin 5 // 5 <= p.1.val + p.2.val} = 10 := by
    rw [Fintype.card_subtype]
    exact lowIdxSet_card
  exact hcard

/-! ## Rank-one matrices in `K_S` are supported in the lower triangle -/

lemma rank_pos_of_entry_ne_zero (M : Mat5 K) {i j : Fin 5} (h : M i j ≠ 0) :
    1 <= M.rank := by
  let r : Fin 1 → Fin 5 := fun _ => i
  let c : Fin 1 → Fin 5 := fun _ => j
  have hdet : (M.submatrix r c).det ≠ 0 := by
    simp only [Matrix.det_fin_one]
    change M i j ≠ 0
    exact h
  have hrank : (M.submatrix r c).rank = 1 := by
    rw [Matrix.rank_of_det_ne_zero hdet, Fintype.card_fin]
  have hle := Matrix.rank_submatrix_le_of_finite_height M r c
  rw [hrank] at hle
  exact hle

lemma rank_single_one (i j : Fin 5) :
    (Matrix.single i j (1 : K)).rank = 1 := by
  have hmat : Matrix.single i j (1 : K) =
      Matrix.vecMulVec (Pi.single i (1 : K)) (Pi.single j (1 : K)) :=
    Matrix.single_eq_single_vecMulVec_single i j
  have hle : (Matrix.single i j (1 : K)).rank <= 1 := by
    rw [hmat]
    exact Matrix.rank_vecMulVec_le _ _
  have hpos : 1 <= (Matrix.single i j (1 : K)).rank := by
    apply rank_pos_of_entry_ne_zero
    rw [Matrix.single_apply_same]
    exact one_ne_zero
  exact le_antisymm hle hpos

lemma single_mem_KSpace_of_add_ge (i j : Fin 5) (hij : 5 <= i.val + j.val) :
    Matrix.single i j (1 : K) ∈ KSpace K := by
  rw [KSpace, LinearMap.mem_ker]
  ext k
  change convL K (Matrix.single i j (1 : K)) k = 0
  rw [convL_single]
  apply if_neg
  intro h
  have hlt : (k : Nat) < 5 := k.isLt
  have hsum : 5 <= (k : Nat) := by
    rw [← h]
    exact hij
  exact Nat.not_le_of_gt hlt hsum

/-! ## The rank-one factorization and valuation computation -/

lemma exists_min_index_ne_zero {n : Nat} (u : Fin n → K) (h : ∃ i, u i ≠ 0) :
    ∃ a : Fin n, u a ≠ 0 ∧ ∀ i : Fin n, u i ≠ 0 → a.val <= i.val := by
  classical
  let s : Finset (Fin n) := Finset.univ.filter (fun i => u i ≠ 0)
  have hs : s.Nonempty := by
    obtain ⟨i, hi⟩ := h
    exact ⟨i, by simp [s, hi]⟩
  obtain ⟨a, ha_mem, ha_min⟩ := Finset.exists_min_image s (fun i => i.val) hs
  refine ⟨a, ?_, ?_⟩
  · simpa [s] using ha_mem
  · intro i hi
    exact ha_min i (by simp [s, hi])

lemma exists_vecMulVec_of_rank_le_one {m n : Nat}
    (C : Matrix (Fin m) (Fin n) K) (h : C.rank <= 1) :
    ∃ u : Fin m → K, ∃ v : Fin n → K, C = Matrix.vecMulVec u v := by
  classical
  let Rspace : Submodule K (Fin n → K) := Submodule.span K (Set.range C.row)
  have hfin : Module.finrank K Rspace = C.rank := by
    simpa [Rspace] using Matrix.finrank_span_range_row C
  have hle : Module.finrank K Rspace <= 1 := by
    rw [hfin]; exact h
  obtain ⟨v0, hv0⟩ := (finrank_le_one_iff (K := K) (V := Rspace)).mp hle
  let v : Fin n → K := (v0 : Fin n → K)
  have hrow : ∀ i : Fin m, ∃ c : K, c • v = C.row i := by
    intro i
    let w : Rspace := ⟨C.row i, Submodule.subset_span ⟨i, rfl⟩⟩
    obtain ⟨c, hc⟩ := hv0 w
    refine ⟨c, ?_⟩
    have hc' := congrArg (fun x : Rspace => (x : Fin n → K)) hc
    simpa [w, v] using hc'
  choose u hu using hrow
  refine ⟨u, v, ?_⟩
  ext i j
  rw [Matrix.vecMulVec_apply]
  have hv := congrFun (hu i) j
  simpa [Matrix.row_apply, Pi.smul_apply, smul_eq_mul] using hv.symm

lemma convolution_eq_of_min {u v : Fin 5 → K} {a b : Fin 5}
    (ha : u a ≠ 0) (ha_min : ∀ i, u i ≠ 0 → a.val <= i.val)
    (hb : v b ≠ 0) (hb_min : ∀ j, v j ≠ 0 → b.val <= j.val)
    {k : Fin 5} (hk : k.val = a.val + b.val) :
    (∑ i : Fin 5, ∑ j : Fin 5,
      if i.val + j.val = k.val then u i * v j else 0) = u a * v b := by
  have hinner : ∀ i : Fin 5, i ≠ a →
      (∑ j : Fin 5, if i.val + j.val = k.val then u i * v j else 0) = 0 := by
    intro i hi
    apply Finset.sum_eq_zero
    intro j _
    by_cases hcond : i.val + j.val = k.val
    · rw [if_pos hcond]
      by_cases hui : u i = 0
      · simp only [hui, zero_mul]
      · have hai : a.val <= i.val := ha_min i hui
        have hneval : i.val ≠ a.val := fun hEq => hi (Fin.ext hEq)
        have hlt : a.val < i.val := lt_of_le_of_ne hai (Ne.symm hneval)
        by_cases hvj : v j = 0
        · simp only [hvj, mul_zero]
        · have hbj : b.val <= j.val := hb_min j hvj
          linarith
    · rw [if_neg hcond]
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single b]
    · rw [if_pos hk.symm]
    · intro j _ hj
      by_cases hcond : a.val + j.val = k.val
      · rw [if_pos hcond]
        by_cases hvj : v j = 0
        · simp only [hvj, mul_zero]
        · have hbj : b.val <= j.val := hb_min j hvj
          have hjeq : j.val = b.val := by linarith
          exact absurd (Fin.ext hjeq) hj
      · rw [if_neg hcond]
    · intro hnot
      exact absurd (Finset.mem_univ b) hnot
  · intro i _ hi
    exact hinner i hi
  · intro hnot
    exact absurd (Finset.mem_univ a) hnot

/-- A rank-at-most-one element of `K_S` vanishes on the upper triangle. -/
lemma rank_le_one_mem_lowerS {C : Mat5 K} (hC : C ∈ KSpace K) (hrank : C.rank <= 1) :
    C ∈ lowerS K := by
  intro i j hij
  by_contra hne
  obtain ⟨u, v, huv⟩ := exists_vecMulVec_of_rank_le_one C hrank
  have hentry : C i j = u i * v j := by
    rw [huv, Matrix.vecMulVec_apply]
  have hprod : u i * v j ≠ 0 := by
    rwa [← hentry]
  have hui : u i ≠ 0 := left_ne_zero_of_mul hprod
  have hvj : v j ≠ 0 := right_ne_zero_of_mul hprod
  obtain ⟨a, ha, hamin⟩ := exists_min_index_ne_zero u ⟨i, hui⟩
  obtain ⟨b, hb, hbmin⟩ := exists_min_index_ne_zero v ⟨j, hvj⟩
  have hab_le : a.val + b.val <= i.val + j.val :=
    Nat.add_le_add (hamin i hui) (hbmin j hvj)
  have hab_lt : a.val + b.val < 5 := by linarith
  let k : Fin 5 := ⟨a.val + b.val, hab_lt⟩
  have hkval : k.val = a.val + b.val := rfl
  have hzero := (mem_KSpace C).mp hC k
  have hconv : (∑ r : Fin 5, ∑ s : Fin 5,
      if r.val + s.val = k.val then C r s else 0) = u a * v b := by
    have hentries : ∀ r s : Fin 5, C r s = u r * v s := by
      intro r s
      rw [huv, Matrix.vecMulVec_apply]
    simp_rw [hentries]
    exact convolution_eq_of_min ha hamin hb hbmin hkval
  rw [hconv] at hzero
  exact mul_ne_zero ha hb hzero

/-! ## The rank-one span `K^{(1)}` equals the lower-triangular coordinate subspace -/

/-- The span `K^{(1)}` of the rank-at-most-one matrices inside `K_S`. -/
def KOne (K : Type*) [Field K] : Submodule K (KSpace K) :=
  Submodule.span K {C : KSpace K | C.1.rank <= 1}

/-- The lower-triangular coordinate subspace viewed inside `K_S`. -/
def lowerKS (K : Type*) [Field K] : Submodule K (KSpace K) :=
  Submodule.comap (Submodule.subtype (KSpace K)) (lowerS K)

lemma mem_lowerKS (C : KSpace K) : C ∈ lowerKS K ↔ C.1 ∈ lowerS K := Iff.rfl

lemma KOne_le_lowerKS : KOne K <= lowerKS K := by
  apply Submodule.span_le.mpr
  intro C hC
  change C.1 ∈ lowerS K
  exact rank_le_one_mem_lowerS C.2 hC

/-- The coordinate rank-one matrix `E_ij` for `i+j>=5`, as an element of `K_S`. -/
def lowerUnit (i j : Fin 5) (hij : 5 <= i.val + j.val) : KSpace K :=
  ⟨Matrix.single i j (1 : K), single_mem_KSpace_of_add_ge i j hij⟩

lemma lowerUnit_rank_le_one (i j : Fin 5) (hij : 5 <= i.val + j.val) :
    (lowerUnit (K := K) i j hij).1.rank <= 1 := by
  change (Matrix.single i j (1 : K)).rank <= 1
  rw [rank_single_one]

lemma single_smul_one (i j : Fin 5) (a : K) :
    Matrix.single i j a = a • Matrix.single i j (1 : K) := by
  ext r c
  simp only [Matrix.single_apply, Matrix.smul_apply, smul_eq_mul]
  by_cases h : i = r ∧ j = c
  · rw [if_pos h, if_pos h, mul_one]
  · rw [if_neg h, if_neg h, mul_zero]

lemma lowerKS_le_KOne : lowerKS K <= KOne K := by
  intro C hC
  have hlow : ∀ i j : Fin 5, i.val + j.val < 5 → C.1 i j = 0 := hC
  have hmatrix : C.1 = ∑ i : Fin 5, ∑ j : Fin 5, C.1 i j • Matrix.single i j (1 : K) := by
    conv_lhs => rw [Matrix.matrix_eq_sum_single C.1]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [single_smul_one]
  have hsum : C = ∑ i : Fin 5, ∑ j : Fin 5,
      if h : 5 <= i.val + j.val then C.1 i j • lowerUnit (K := K) i j h else 0 := by
    apply Subtype.ext
    change C.1 = (∑ i : Fin 5, ∑ j : Fin 5,
      if h : 5 <= i.val + j.val then C.1 i j • lowerUnit (K := K) i j h else 0).1
    simp only [Submodule.coe_sum, Submodule.coe_smul, lowerUnit, Submodule.coe_mk]
    conv_lhs => rw [hmatrix]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : 5 <= i.val + j.val
    · rw [dif_pos h]
      simp only [Submodule.coe_smul, Submodule.coe_mk]
    · rw [dif_neg h]
      have hlt : i.val + j.val < 5 := Nat.lt_of_not_ge h
      rw [hlow i j hlt, zero_smul]
      simp only [Submodule.coe_zero]
  rw [hsum]
  apply Submodule.sum_mem
  intro i _
  apply Submodule.sum_mem
  intro j _
  by_cases h : 5 <= i.val + j.val
  · rw [dif_pos h]
    apply Submodule.smul_mem
    apply Submodule.subset_span
    change (lowerUnit (K := K) i j h).1.rank <= 1
    exact lowerUnit_rank_le_one i j h
  · rw [dif_neg h]
    exact (KOne K).zero_mem

lemma KOne_eq_lowerKS : KOne K = lowerKS K :=
  le_antisymm KOne_le_lowerKS lowerKS_le_KOne

lemma finrank_lowerKS : Module.finrank K (lowerKS K) = 10 := by
  have hle := lowerS_le_KSpace (K := K)
  have heq := LinearEquiv.finrank_eq (Submodule.comapSubtypeEquivOfLe hle)
  change Module.finrank K (Submodule.comap (Submodule.subtype (KSpace K)) (lowerS K)) = 10
  rw [heq]
  exact finrank_lowerS

lemma finrank_KOne : Module.finrank K (KOne K) = 10 := by
  rw [KOne_eq_lowerKS]
  exact finrank_lowerKS

lemma lem_rankone :
    KOne K = lowerKS K ∧ Module.finrank K (KOne K) = 10 :=
  ⟨KOne_eq_lowerKS, finrank_KOne⟩

end Monomial
end ZpdAffineRank
