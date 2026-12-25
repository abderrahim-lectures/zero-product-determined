import Research.Zpd.AffineRankN11

/-!
# Border rank for rank-two matrices in `K_nf`

This file proves the rank-two border-cone characterization used in the
`s = 1` and `s = 2` reductions of the N11 paper: for a `6 × 6` matrix `A`
of rank two over `F₂`, the `7 × 7` border completion with last column
`(b, d)` and last row `(cᵀ, d)` has rank at most two if and only if there
exist vectors `x, y` with `A x = b`, `yᵀ A = cᵀ`, and `d = yᵀ b`.
This identifies the bad border cone as the graph of the pairing between
the column and row spaces of `A`.
-/

open Matrix
open scoped BigOperators

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace ZpdAffineRank
namespace N11

/-- Extend a vector on `Fin 6` by a prescribed last coordinate. -/
private def extendLast (v : Fin 6 → F2) (z : F2) : Fin 7 → F2 :=
  fun i => if h : i.val < 6 then v ⟨i.val, h⟩ else z

private lemma extendLast_castLE (v : Fin 6 → F2) (z : F2) (i : Fin 6) :
    extendLast v z (Fin.castLE (Nat.le_succ 6) i) = v i := by
  have hlt : (Fin.castLE (Nat.le_succ 6) i).val < 6 := i.isLt
  change (if h : (Fin.castLE (Nat.le_succ 6) i).val < 6 then
    v ⟨(Fin.castLE (Nat.le_succ 6) i).val, h⟩ else z) = v i
  rw [dite_eq_left hlt]
  have hidx : (⟨(Fin.castLE (Nat.le_succ 6) i).val, hlt⟩ : Fin 6) = i := Fin.ext rfl
  rw [hidx]

private lemma extendLast_last (v : Fin 6 → F2) (z : F2) :
    extendLast v z (6 : Fin 7) = z := by
  have h6 : ¬ (6 : Fin 7).val < 6 := by norm_num
  change (if h : (6 : Fin 7).val < 6 then
    v ⟨(6 : Fin 7).val, h⟩ else z) = z
  rw [dite_eq_right h6]

/-- The linear map `v ↦ (v, yᵀ v)` used to describe the bad border cone. -/
private def vecGraph (y : Fin 6 → F2) : (Fin 6 → F2) →ₗ[F2] (Fin 7 → F2) where
  toFun v := extendLast v (dotProduct y v)
  map_add' v w := by
    ext i
    by_cases h : i.val < 6
    · simp only [Pi.add_apply, extendLast, h, dite_eq_left]
    · change (if h' : i.val < 6 then _ else dotProduct y (v + w)) =
        (if h' : i.val < 6 then _ else dotProduct y v) +
          (if h' : i.val < 6 then _ else dotProduct y w)
      rw [dite_eq_right h, dite_eq_right h, dite_eq_right h]
      change (∑ k, y k * (v k + w k)) = (∑ k, y k * v k) + (∑ k, y k * w k)
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro k _
      rw [mul_add]
  map_smul' a v := by
    ext i
    by_cases h : i.val < 6
    · simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, extendLast, h, dite_eq_left]
    · change (if h' : i.val < 6 then _ else dotProduct y (a • v)) =
        a • (if h' : i.val < 6 then _ else dotProduct y v)
      rw [dite_eq_right h, dite_eq_right h]
      change (∑ k, y k * (a * v k)) = a * ∑ k, y k * v k
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      ring

private lemma vecGraph_injective (y : Fin 6 → F2) :
    Function.Injective (vecGraph y) := by
  intro v w h
  ext i
  have h' := congrFun h (Fin.castLE (Nat.le_succ 6) i)
  simpa [vecGraph, extendLast_castLE] using h'

private lemma vecGraph_castLE (y v : Fin 6 → F2) (i : Fin 6) :
    vecGraph y v (Fin.castLE (Nat.le_succ 6) i) = v i :=
  extendLast_castLE v (dotProduct y v) i

private lemma vecGraph_last (y v : Fin 6 → F2) :
    vecGraph y v (6 : Fin 7) = dotProduct y v :=
  extendLast_last v (dotProduct y v)

/-- Columns of the border completion, expressed via `extendLast`. -/
private lemma border_col_castLE (A : Mat6 F2) (b c : Fin 6 → F2) (d : F2) (j : Fin 6) :
    (borderCompletion A b c d).col (Fin.castLE (Nat.le_succ 6) j)
      = extendLast (A.col j) (c j) := by
  ext i
  by_cases hi : i = (6 : Fin 7)
  · subst hi
    simp [Matrix.col, borderCompletion, extendLast]
  · have hlt : i.val < 6 := by
      have hle : i.val ≤ 6 := Nat.le_of_lt_succ i.isLt
      have hne : i.val ≠ 6 := fun h => hi (Fin.ext h)
      exact Nat.lt_of_le_of_ne hle hne
    simp [Matrix.col, borderCompletion, extendLast, hlt, hi]

private lemma border_col_last (A : Mat6 F2) (b c : Fin 6 → F2) (d : F2) :
    (borderCompletion A b c d).col (6 : Fin 7) = extendLast b d := by
  ext i
  by_cases hi : i = (6 : Fin 7)
  · subst hi
    simp [Matrix.col, borderCompletion, extendLast]
  · have hlt : i.val < 6 := by
      have hle : i.val ≤ 6 := Nat.le_of_lt_succ i.isLt
      have hne : i.val ≠ 6 := fun h => hi (Fin.ext h)
      exact Nat.lt_of_le_of_ne hle hne
    simp [Matrix.col, borderCompletion, extendLast, hlt, hi]

/-- `A.col j` belongs to the column space (range of `mulVecLin`) of `A`. -/
private lemma col_mem_range_mulVecLin (A : Mat6 F2) (j : Fin 6) :
    A.col j ∈ LinearMap.range A.mulVecLin := by
  refine ⟨Pi.single j 1, ?_⟩
  rw [Matrix.mulVecLin_apply, Matrix.mulVec_single_one]


/-- If `b = A x`, `cᵀ = yᵀ A` and `d = yᵀ b`, the border completion is the
image of the column space of `A` under the graph map `v ↦ (v, yᵀ v)`;
its rank is therefore at most `rank A`. -/
private lemma rank_two_border_graph_le (A : Mat6 F2)
    (b c : Fin 6 → F2) (d : F2) (y : Fin 6 → F2)
    (hb : ∃ x : Fin 6 → F2, A.mulVec x = b)
    (hc : Matrix.vecMul y A = c)
    (hd : d = dotProduct y b) :
    (borderCompletion A b c d).rank ≤ A.rank := by
  let M : Mat7 F2 := borderCompletion A b c d
  let C : Submodule F2 (Fin 6 → F2) := LinearMap.range A.mulVecLin
  let T : (Fin 6 → F2) →ₗ[F2] (Fin 7 → F2) := vecGraph y
  let Φ : C →ₗ[F2] (Fin 7 → F2) := T.comp C.subtype
  have hTinj : Function.Injective T := vecGraph_injective y
  have hΦinj : Function.Injective Φ := by
    intro u v h
    apply Subtype.ext
    apply hTinj
    exact h
  have hRfin : Module.finrank F2 (LinearMap.range Φ) = Module.finrank F2 C :=
    LinearMap.finrank_range_of_inj hΦinj
  have hCfin : Module.finrank F2 C = A.rank := Matrix.finrank_range_mulVecLin A
  have hSc : M.rank = Module.finrank F2 (Submodule.span F2 (Set.range M.col)) :=
    (Matrix.finrank_span_range_col M).symm
  rw [hSc, ← hCfin]
  have hSle : Submodule.span F2 (Set.range M.col) ≤ LinearMap.range Φ := by
    rw [Submodule.span_le]
    rintro x ⟨j, rfl⟩
    by_cases hj : j = (6 : Fin 7)
    · subst hj
      have hbC : b ∈ C := by
        rcases hb with ⟨x, hx⟩
        exact ⟨x, by rw [Matrix.mulVecLin_apply, hx]⟩
      have hcol : M.col (6 : Fin 7) = vecGraph y b := by
        rw [show M.col (6 : Fin 7) = extendLast b d from border_col_last A b c d, hd]
        rfl
      rw [hcol]
      exact ⟨⟨b, hbC⟩, rfl⟩
    · have hlt : j.val < 6 := by
        have hle : j.val ≤ 6 := Nat.le_of_lt_succ j.isLt
        have hne : j.val ≠ 6 := fun h => hj (Fin.ext h)
        exact Nat.lt_of_le_of_ne hle hne
      let j0 : Fin 6 := ⟨j.val, hlt⟩
      have hj_eq : Fin.castLE (Nat.le_succ 6) j0 = j := Fin.ext rfl
      have hcval : dotProduct y (A.col j0) = c j0 := by
        have h := congrFun hc j0
        have hdot : dotProduct y (A.col j0) = (Matrix.vecMul y A) j0 := rfl
        exact hdot.trans h
      have hcol : M.col j = vecGraph y (A.col j0) := by
        rw [← hj_eq]
        change (borderCompletion A b c d).col (Fin.castLE (Nat.le_succ 6) j0)
          = extendLast (A.col j0) (dotProduct y (A.col j0))
        rw [border_col_castLE A b c d j0, ← hcval]
      rw [hcol]
      exact ⟨⟨A.col j0, col_mem_range_mulVecLin A j0⟩, rfl⟩
  have hmono := Submodule.finrank_mono hSle
  rw [hRfin] at hmono
  exact hmono


/-- Forget the last coordinate of a `Fin 7` vector. -/
private def dropLast : (Fin 7 → F2) →ₗ[F2] (Fin 6 → F2) where
  toFun v i := v (Fin.castLE (Nat.le_succ 6) i)
  map_add' v w := by
    ext i
    rfl
  map_smul' a v := by
    ext i
    rfl

/-- If `A` has rank two and the border completion of `A` has rank at most
two, then the top-right border vector `b` lies in the column space of `A`. -/
private lemma topRight_mem_col_of_rank_le_two (A : Mat6 F2)
    (b c : Fin 6 → F2) (d : F2)
    (hA : A.rank = 2)
    (hM : (borderCompletion A b c d).rank ≤ 2) :
    b ∈ LinearMap.range A.mulVecLin := by
  let M : Mat7 F2 := borderCompletion A b c d
  let S : Submodule F2 (Fin 7 → F2) := Submodule.span F2 (Set.range M.col)
  let C : Submodule F2 (Fin 6 → F2) := LinearMap.range A.mulVecLin
  let P : (Fin 7 → F2) →ₗ[F2] (Fin 6 → F2) := dropLast
  have hSfin : Module.finrank F2 S = M.rank := Matrix.finrank_span_range_col M
  have hSle : Module.finrank F2 S ≤ 2 := by
    rw [hSfin]
    exact hM
  have hCfin : Module.finrank F2 C = 2 := by
    change Module.finrank F2 (LinearMap.range A.mulVecLin) = 2
    rw [Matrix.finrank_range_mulVecLin A]
    exact hA
  have hCspan : C = Submodule.span F2 (Set.range A.col) := Matrix.range_mulVecLin A
  have hC_le : C ≤ Submodule.map P S := by
    rw [hCspan, Submodule.span_le]
    rintro x ⟨j, rfl⟩
    refine Submodule.mem_map.mpr
      ⟨M.col (Fin.castLE (Nat.le_succ 6) j),
        Submodule.subset_span (Set.mem_range_self _), ?_⟩
    ext i
    change (M.col (Fin.castLE (Nat.le_succ 6) j))
        (Fin.castLE (Nat.le_succ 6) i) = A.col j i
    rw [show M.col (Fin.castLE (Nat.le_succ 6) j) =
      extendLast (A.col j) (c j) from border_col_castLE A b c d j]
    exact extendLast_castLE (A.col j) (c j) i
  have hPSle : Module.finrank F2 (Submodule.map P S) ≤ 2 := by
    have h := Submodule.finrank_map_le P S
    exact le_trans h hSle
  have hPSge : Module.finrank F2 C ≤ Module.finrank F2 (Submodule.map P S) :=
    Submodule.finrank_mono hC_le
  have hPSfin : Module.finrank F2 (Submodule.map P S) = 2 := by
    rw [hCfin] at hPSge
    exact le_antisymm hPSle hPSge
  have hCeq : C = Submodule.map P S :=
    Submodule.eq_of_le_of_finrank_eq hC_le (by rw [hCfin, hPSfin])
  have hb_mem : b ∈ Submodule.map P S := by
    refine Submodule.mem_map.mpr
      ⟨M.col (6 : Fin 7), Submodule.subset_span (Set.mem_range_self _), ?_⟩
    ext i
    change (M.col (6 : Fin 7)) (Fin.castLE (Nat.le_succ 6) i) = b i
    rw [show M.col (6 : Fin 7) = extendLast b d from border_col_last A b c d]
    exact extendLast_castLE b d i
  change b ∈ C
  rw [hCeq]
  exact hb_mem


private lemma fin7_lt_six_of_ne_six {i : Fin 7} (hi : i ≠ (6 : Fin 7)) : i.val < 6 := by
  have hle : i.val ≤ 6 := Nat.le_of_lt_succ i.isLt
  have hne : i.val ≠ 6 := fun h => hi (Fin.ext h)
  exact Nat.lt_of_le_of_ne hle hne

/-- Transposition swaps the two border vectors. -/
private lemma borderCompletion_transpose (A : Mat6 F2) (b c : Fin 6 → F2) (d : F2) :
    (borderCompletion A b c d)ᵀ = borderCompletion Aᵀ c b d := by
  ext i j
  by_cases hi : i = (6 : Fin 7)
  · subst hi
    by_cases hj : j = (6 : Fin 7)
    · subst hj
      simp [borderCompletion, Matrix.transpose_apply]
    · have hlt : j.val < 6 := fin7_lt_six_of_ne_six hj
      simp [borderCompletion, Matrix.transpose_apply, hlt, hj]
  · have hlti : i.val < 6 := fin7_lt_six_of_ne_six hi
    by_cases hj : j = (6 : Fin 7)
    · subst hj
      simp [borderCompletion, Matrix.transpose_apply, hlti, hi]
    · have hltj : j.val < 6 := fin7_lt_six_of_ne_six hj
      simp [borderCompletion, Matrix.transpose_apply, hlti, hltj, hi, hj]

/-- If `cᵀ = yᵀ A` and both `A` and the border completion have rank at most
two (with `rank A = 2`), then the bottom-right entry is `yᵀ b`. -/
private lemma bottomRight_eq_dotProduct (A : Mat6 F2)
    (b c : Fin 6 → F2) (d : F2) (y : Fin 6 → F2)
    (hA : A.rank = 2)
    (hM : (borderCompletion A b c d).rank ≤ 2)
    (hc : Matrix.vecMul y A = c) :
    d = dotProduct y b := by
  let M : Mat7 F2 := borderCompletion A b c d
  let S : Submodule F2 (Fin 7 → F2) := Submodule.span F2 (Set.range M.col)
  let C : Submodule F2 (Fin 6 → F2) := LinearMap.range A.mulVecLin
  let T : (Fin 6 → F2) →ₗ[F2] (Fin 7 → F2) := vecGraph y
  let Φ : C →ₗ[F2] (Fin 7 → F2) := T.comp C.subtype
  have hCfin : Module.finrank F2 C = 2 := by
    change Module.finrank F2 (LinearMap.range A.mulVecLin) = 2
    rw [Matrix.finrank_range_mulVecLin A]
    exact hA
  have hSfin : Module.finrank F2 S = M.rank := Matrix.finrank_span_range_col M
  have hSle : Module.finrank F2 S ≤ 2 := by
    rw [hSfin]
    exact hM
  have hCspan : C = Submodule.span F2 (Set.range A.col) := Matrix.range_mulVecLin A
  have hcol_to_T (j : Fin 6) : M.col (Fin.castLE (Nat.le_succ 6) j) =
      vecGraph y (A.col j) := by
    have hcval : dotProduct y (A.col j) = c j := by
      have h := congrFun hc j
      have hdot : dotProduct y (A.col j) = (Matrix.vecMul y A) j := rfl
      exact hdot.trans h
    change (borderCompletion A b c d).col (Fin.castLE (Nat.le_succ 6) j) =
      extendLast (A.col j) (dotProduct y (A.col j))
    rw [border_col_castLE A b c d j, ← hcval]
  have hTC_le_S : Submodule.map T C ≤ S := by
    rw [hCspan, Submodule.map_span, Submodule.span_le]
    rintro z ⟨v, ⟨j, rfl⟩, rfl⟩
    change T (A.col j) ∈ S
    rw [← hcol_to_T j]
    exact Submodule.subset_span (Set.mem_range_self _)
  have hTinj : Function.Injective T := vecGraph_injective y
  have hΦinj : Function.Injective Φ := by
    intro u v h
    apply Subtype.ext
    apply hTinj
    exact h
  have hphi_range : LinearMap.range Φ = Submodule.map T C := by
    ext x
    constructor
    · rintro ⟨u, rfl⟩
      exact ⟨u.1, u.2, rfl⟩
    · rintro ⟨v, hv, rfl⟩
      exact ⟨⟨v, hv⟩, rfl⟩
  have hmapfin : Module.finrank F2 (Submodule.map T C) = 2 := by
    have h := LinearMap.finrank_range_of_inj hΦinj
    rw [hphi_range, hCfin] at h
    exact h
  have hSfin_eq : Module.finrank F2 S = 2 := by
    have hmono := Submodule.finrank_mono hTC_le_S
    rw [hmapfin] at hmono
    exact le_antisymm hSle hmono
  have hmap_eq_S : Submodule.map T C = S :=
    Submodule.eq_of_le_of_finrank_eq hTC_le_S (by rw [hmapfin, hSfin_eq])
  have hcol6_mem : M.col (6 : Fin 7) ∈ Submodule.map T C := by
    rw [hmap_eq_S]
    exact Submodule.subset_span (Set.mem_range_self _)
  rcases Submodule.mem_map.mp hcol6_mem with ⟨v, hvC, hv_eq⟩
  have hv_eq_b : v = b := by
    ext i
    have h := congrFun hv_eq (Fin.castLE (Nat.le_succ 6) i)
    change T v (Fin.castLE (Nat.le_succ 6) i) =
      (M.col (6 : Fin 7)) (Fin.castLE (Nat.le_succ 6) i) at h
    rw [vecGraph_castLE] at h
    have hcol6 : (M.col (6 : Fin 7)) (Fin.castLE (Nat.le_succ 6) i) = b i := by
      rw [show M.col (6 : Fin 7) = extendLast b d from border_col_last A b c d]
      exact extendLast_castLE b d i
    rw [hcol6] at h
    exact h
  have hlast := congrFun hv_eq (6 : Fin 7)
  change T v (6 : Fin 7) = (M.col (6 : Fin 7)) (6 : Fin 7) at hlast
  rw [vecGraph_last] at hlast
  have hcol6_last : (M.col (6 : Fin 7)) (6 : Fin 7) = d := by
    rw [show M.col (6 : Fin 7) = extendLast b d from border_col_last A b c d]
    exact extendLast_last b d
  rw [hcol6_last] at hlast
  rw [hv_eq_b] at hlast
  exact hlast.symm


/-- Rank-two border-cone characterization: for a rank-two `6 × 6` matrix `A`
over `F₂`, the border completion has rank at most two exactly when the
border data come from `b = A x`, `cᵀ = yᵀ A` and `d = yᵀ b`. -/
theorem borderCompletion_rank_two_iff (A : Mat6 F2) (hA : A.rank = 2)
    (b c : Fin 6 → F2) (d : F2) :
    (borderCompletion A b c d).rank ≤ 2 ↔
      ∃ x y : Fin 6 → F2,
        A.mulVec x = b ∧ Matrix.vecMul y A = c ∧ d = dotProduct y b := by
  constructor
  · intro hM
    have hbC := topRight_mem_col_of_rank_le_two A b c d hA hM
    rcases hbC with ⟨x, hx⟩
    have hxb : A.mulVec x = b := by
      rw [Matrix.mulVecLin_apply] at hx
      exact hx
    have hAt : Aᵀ.rank = 2 := by
      rw [Matrix.rank_transpose, hA]
    have hMt : (borderCompletion Aᵀ c b d).rank ≤ 2 := by
      rw [← borderCompletion_transpose A b c d, Matrix.rank_transpose]
      exact hM
    have hcC := topRight_mem_col_of_rank_le_two Aᵀ c b d hAt hMt
    rcases hcC with ⟨y, hy⟩
    have hyc : Matrix.vecMul y A = c := by
      rw [Matrix.mulVecLin_apply, Matrix.mulVec_transpose] at hy
      exact hy
    have hd : d = dotProduct y b :=
      bottomRight_eq_dotProduct A b c d y hA hM hyc
    exact ⟨x, y, hxb, hyc, hd⟩
  · rintro ⟨x, y, hxb, hyc, hd⟩
    have h := rank_two_border_graph_le A b c d y ⟨x, hxb⟩ hyc hd
    rwa [hA] at h

/-- Projection of the bad border cone onto the pair of border vectors: for
rank-two `A`, a pair `(b, c)` occurs as the border vectors of some
rank-at-most-two border completion exactly when `b` lies in the column
space of `A` and `c` lies in the row space of `A`. -/
theorem exists_border_rank_le_two_iff (A : Mat6 F2) (hA : A.rank = 2)
    (b c : Fin 6 → F2) :
    (∃ d : F2, (borderCompletion A b c d).rank ≤ 2) ↔
      b ∈ LinearMap.range A.mulVecLin ∧ c ∈ LinearMap.range Aᵀ.mulVecLin := by
  constructor
  · rintro ⟨d, hd⟩
    constructor
    · exact topRight_mem_col_of_rank_le_two A b c d hA hd
    · have hAt : Aᵀ.rank = 2 := by
        rw [Matrix.rank_transpose, hA]
      have hMt : (borderCompletion Aᵀ c b d).rank ≤ 2 := by
        rw [← borderCompletion_transpose A b c d, Matrix.rank_transpose]
        exact hd
      exact topRight_mem_col_of_rank_le_two Aᵀ c b d hAt hMt
  · rintro ⟨hbC, hcC⟩
    rcases hbC with ⟨x, hx⟩
    have hxb : A.mulVec x = b := by
      rw [Matrix.mulVecLin_apply] at hx
      exact hx
    rcases hcC with ⟨y, hy⟩
    have hyc : Matrix.vecMul y A = c := by
      rw [Matrix.mulVecLin_apply, Matrix.mulVec_transpose] at hy
      exact hy
    refine ⟨dotProduct y b, ?_⟩
    have h := rank_two_border_graph_le A b c (dotProduct y b) y ⟨x, hxb⟩ hyc rfl
    rwa [hA] at h

end N11
end ZpdAffineRank
