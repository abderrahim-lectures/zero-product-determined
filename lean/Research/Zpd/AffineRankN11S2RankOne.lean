import Research.Zpd.AffineRankN11

/-!
# Border rank for rank-one matrices in `K_nf` (Lemma `lem:s2-rank-one`)

This file proves `lem_s2_rank_one` from `Research.Zpd.AffineRankN11`:
for `A = u vᵀ` of rank one over `F₂`, the `7 × 7` border completion with
last column `(b, d)` and last row `(cᵀ, d)` has rank at most two if and only
if `b ∈ span(u)` or `c ∈ span(v)`.

The proof follows the paper:
* if `c ∈ span(v)`, all first six columns are multiples of one vector;
* if `b ∈ span(u)`, all columns lie in the span of `(u,0)` and `e₆`;
* conversely, if `c ∉ span(v)`, two of the first six columns generate a
  two-dimensional space containing `(u,0)` and `e₆`; rank at most two then
  forces the last column into that space, hence `b ∈ span(u)`.
-/

open Matrix
open scoped BigOperators

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace ZpdAffineRank
namespace N11

/-! ## Elementary `F₂` facts -/

/-- Over `F₂`, every element is `0` or `1`. -/
private lemma f2_zero_or_one (x : F2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- In `F₂`, two distinct elements sum to one. -/
private lemma f2_add_eq_one_of_ne {x y : F2} (h : x ≠ y) : x + y = 1 := by
  rcases f2_zero_or_one x with rfl | rfl <;>
    rcases f2_zero_or_one y with rfl | rfl <;> simp_all

/-- In `F₂`, the sum of an element with itself is zero. -/
private lemma f2_add_self (x : F2) : x + x = 0 := by
  rcases f2_zero_or_one x with rfl | rfl <;> rfl

/-- In `F₂`, `0` and `1` are distinct. -/
private lemma f2_zero_ne_one : (0 : F2) ≠ 1 := by
  norm_num

/-! ## Extensions of `6`-vectors to `7`-vectors -/

/-- Extend a vector on `Fin 6` by a zero last coordinate. -/
private def ext7 (a : Fin 6 → F2) : Fin 7 → F2 :=
  fun i => if h : i.val < 6 then a ⟨i.val, h⟩ else 0

/-- The last standard basis vector `e₆ ∈ F₂⁷`. -/
private def lastCoord : Fin 7 → F2 := fun i => if i = (6 : Fin 7) then 1 else 0

private lemma ext7_apply_of_lt {a : Fin 6 → F2} {i : Fin 7} (h : i.val < 6) :
    ext7 a i = a ⟨i.val, h⟩ := by
  simp [ext7, h]

private lemma ext7_apply_last (a : Fin 6 → F2) : ext7 a (6 : Fin 7) = 0 := by
  simp [ext7]

private lemma lastCoord_apply_last : lastCoord (6 : Fin 7) = 1 := by
  simp [lastCoord]

private lemma lastCoord_apply_of_ne {i : Fin 7} (hi : i ≠ 6) : lastCoord i = 0 := by
  simp [lastCoord, hi]

private lemma fin7_lt_six_of_ne_six {i : Fin 7} (hi : i ≠ 6) : i.val < 6 := by
  have hle : i.val ≤ 6 := Nat.le_of_lt_succ i.isLt
  have hne : i.val ≠ 6 := fun h => hi (Fin.ext h)
  exact Nat.lt_of_le_of_ne hle hne

/-! ## Column formulas for the border completion -/

private lemma col_castLE (u v b c : Fin 6 → F2) (d : F2) (j : Fin 6) :
    (borderCompletion (rankOneMatrix (K := F2) u v) b c d).col
        (Fin.castLE (Nat.le_succ 6) j)
      = v j • ext7 u + c j • lastCoord := by
  ext i
  by_cases hi : i = (6 : Fin 7)
  · subst hi
    simp [Matrix.col, borderCompletion, ext7, lastCoord, rankOneMatrix, Fin.castLE]
  · have hlt : i.val < 6 := fin7_lt_six_of_ne_six hi
    have hcast : (Fin.castLE (Nat.le_succ 6) j).val < 6 := j.isLt
    simp [Matrix.col, borderCompletion, ext7, lastCoord, rankOneMatrix, hlt, hi, hcast]
    exact mul_comm _ _

private lemma col_last (u v b c : Fin 6 → F2) (d : F2) :
    (borderCompletion (rankOneMatrix (K := F2) u v) b c d).col (6 : Fin 7)
      = ext7 b + d • lastCoord := by
  ext i
  by_cases hi : i = (6 : Fin 7)
  · subst hi
    simp [Matrix.col, borderCompletion, ext7, lastCoord, rankOneMatrix]
  · have hlt : i.val < 6 := fin7_lt_six_of_ne_six hi
    simp [Matrix.col, borderCompletion, ext7, lastCoord, rankOneMatrix, hlt, hi]


/-! ## Further elementary helpers -/

/-- A nonzero element of `F₂` equals `1`. -/
private lemma f2_eq_one_of_ne_zero {x : F2} (hx : x ≠ 0) : x = 1 := by
  rcases f2_zero_or_one x with h | h
  · exact absurd h hx
  · exact h

/-- A nonzero vector on `Fin 6` has a coordinate equal to `1`. -/
private lemma exists_coord_eq_one {a : Fin 6 → F2} (ha : a ≠ 0) : ∃ i : Fin 6, a i = 1 := by
  have hex : ∃ i : Fin 6, a i ≠ 0 := by
    by_contra h
    apply ha
    ext i
    by_contra hi
    exact h ⟨i, hi⟩
  rcases hex with ⟨i, hi⟩
  exact ⟨i, f2_eq_one_of_ne_zero hi⟩

/-- Extending a vector to `Fin 7` commutes with scalar multiplication. -/
private lemma ext7_smul (a : F2) (u : Fin 6 → F2) :
    ext7 (a • u) = a • ext7 u := by
  ext i
  by_cases h : i.val < 6
  · simp [ext7, h, Pi.smul_apply]
  · simp [ext7, h, Pi.smul_apply]

/-- The span of two vectors in `F₂⁷` has dimension at most two. -/
private lemma finrank_span_pair_le_two (x y : Fin 7 → F2) :
    Module.finrank F2 (Submodule.span F2 ({x, y} : Set (Fin 7 → F2))) ≤ 2 := by
  classical
  have h := finrank_span_finset_le_card (R := F2) ({x, y} : Finset (Fin 7 → F2))
  have hcoe : (({x, y} : Finset (Fin 7 → F2)) : Set (Fin 7 → F2)) = {x, y} := by
    ext z
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton,
      Set.mem_insert_iff, Set.mem_singleton_iff]
  change Module.finrank F2 (Submodule.span F2
    (({x, y} : Finset (Fin 7 → F2)) : Set (Fin 7 → F2))) ≤
      ({x, y} : Finset (Fin 7 → F2)).card at h
  rw [hcoe] at h
  exact h.trans Finset.card_le_two

/-- Rank-one left factor of `rankOneMatrix` is nonzero when the rank is one. -/
private lemma rankOneMatrix_left_ne_zero {u v : Fin 6 → F2}
    (hrank : (rankOneMatrix (K := F2) u v).rank = 1) : u ≠ 0 := by
  intro hu
  have hzero : rankOneMatrix (K := F2) u v = 0 := by
    ext i j
    simp [rankOneMatrix, hu]
  have hrank0 : (rankOneMatrix (K := F2) u v).rank = 0 := by
    rw [hzero]
    exact Matrix.rank_zero
  exact Nat.zero_ne_one (hrank0.symm.trans hrank)

/-- Rank-one right factor of `rankOneMatrix` is nonzero when the rank is one. -/
private lemma rankOneMatrix_right_ne_zero {u v : Fin 6 → F2}
    (hrank : (rankOneMatrix (K := F2) u v).rank = 1) : v ≠ 0 := by
  intro hv
  have hzero : rankOneMatrix (K := F2) u v = 0 := by
    ext i j
    simp [rankOneMatrix, hv]
  have hrank0 : (rankOneMatrix (K := F2) u v).rank = 0 := by
    rw [hzero]
    exact Matrix.rank_zero
  exact Nat.zero_ne_one (hrank0.symm.trans hrank)


/-- A `Fin 6` index promoted to `Fin 7` is never the last index. -/
private lemma castLE6_ne_six (j : Fin 6) :
    Fin.castLE (Nat.le_succ 6) j ≠ (6 : Fin 7) := by
  intro h
  have hval := congrArg Fin.val h
  change j.val = 6 at hval
  have hj := j.isLt
  rw [hval] at hj
  exact Nat.lt_irrefl 6 hj

private lemma ext7_castLE (u : Fin 6 → F2) (i : Fin 6) :
    ext7 u (Fin.castLE (Nat.le_succ 6) i) = u i := by
  have hlt : (Fin.castLE (Nat.le_succ 6) i).val < 6 := i.isLt
  have h1 : ext7 u (Fin.castLE (Nat.le_succ 6) i) =
      u ⟨(Fin.castLE (Nat.le_succ 6) i).val, hlt⟩ := by
    change (if h : (Fin.castLE (Nat.le_succ 6) i).val < 6 then
      u ⟨(Fin.castLE (Nat.le_succ 6) i).val, h⟩ else 0) = _
    rw [dite_eq_left hlt]
  have hidx : (⟨(Fin.castLE (Nat.le_succ 6) i).val, hlt⟩ : Fin 6) = i := Fin.ext rfl
  rw [h1, hidx]

private lemma lastCoord_castLE (i : Fin 6) :
    lastCoord (Fin.castLE (Nat.le_succ 6) i) = 0 := by
  have hne := castLE6_ne_six i
  change (if Fin.castLE (Nat.le_succ 6) i = (6 : Fin 7) then 1 else 0) = 0
  rw [ite_eq_right hne]

private lemma ext7_last (u : Fin 6 → F2) : ext7 u (6 : Fin 7) = 0 := by
  have h6 : ¬ (6 : Fin 7).val < 6 := by norm_num
  change (if h : (6 : Fin 7).val < 6 then u ⟨(6 : Fin 7).val, h⟩ else 0) = 0
  rw [dite_eq_right h6]

private lemma lastCoord_last : lastCoord (6 : Fin 7) = 1 := by
  change (if (6 : Fin 7) = (6 : Fin 7) then 1 else 0) = 1
  rw [ite_eq_left rfl]

/-- Evaluating `v_j (u,0) + c_j e₆` in the first six coordinates. -/
private lemma eval_ext7_comb_lt (u v c : Fin 6 → F2) (j i : Fin 6) :
    (v j • ext7 u + c j • lastCoord) (Fin.castLE (Nat.le_succ 6) i)
      = v j * u i := by
  have hext : ext7 u (Fin.castLE (Nat.le_succ 6) i) = u i := ext7_castLE u i
  have hlast : lastCoord (Fin.castLE (Nat.le_succ 6) i) = 0 := lastCoord_castLE i
  calc
    (v j • ext7 u + c j • lastCoord) (Fin.castLE (Nat.le_succ 6) i)
        = v j * ext7 u (Fin.castLE (Nat.le_succ 6) i) +
            c j * lastCoord (Fin.castLE (Nat.le_succ 6) i) := rfl
    _ = v j * u i := by rw [hext, hlast, mul_zero, add_zero]

/-- Evaluating `v_j (u,0) + c_j e₆` in the last coordinate. -/
private lemma eval_ext7_comb_last (u v c : Fin 6 → F2) (j : Fin 6) :
    (v j • ext7 u + c j • lastCoord) (6 : Fin 7) = c j := by
  have hext : ext7 u (6 : Fin 7) = 0 := ext7_last u
  have hlast : lastCoord (6 : Fin 7) = 1 := lastCoord_last
  calc
    (v j • ext7 u + c j • lastCoord) (6 : Fin 7)
        = v j * ext7 u (6 : Fin 7) + c j * lastCoord (6 : Fin 7) := rfl
    _ = c j := by rw [hext, hlast, mul_zero, mul_one, zero_add]

/-- Evaluating the border completion in the top-right corner `(i, 6)`. -/
private lemma borderCompletion_top_last (u v b c : Fin 6 → F2) (d : F2) (i : Fin 6) :
    borderCompletion (rankOneMatrix (K := F2) u v) b c d
        (Fin.castLE (Nat.le_succ 6) i) (6 : Fin 7) = b i := by
  have hlt : (Fin.castLE (Nat.le_succ 6) i).val < 6 := i.isLt
  have h6 : ¬ (6 : Fin 7).val < 6 := by norm_num
  change (if h : (Fin.castLE (Nat.le_succ 6) i).val < 6 then
      if h' : (6 : Fin 7).val < 6 then
        rankOneMatrix (K := F2) u v ⟨(Fin.castLE (Nat.le_succ 6) i).val, h⟩
          ⟨(6 : Fin 7).val, h'⟩
      else b ⟨(Fin.castLE (Nat.le_succ 6) i).val, h⟩
    else
      if h' : (6 : Fin 7).val < 6 then
        c ⟨(6 : Fin 7).val, h'⟩
      else d) = b i
  rw [dite_eq_left hlt]
  rw [dite_eq_right h6]
  have hidx : (⟨(Fin.castLE (Nat.le_succ 6) i).val, hlt⟩ : Fin 6) = i := Fin.ext rfl
  rw [hidx]


/-! ## Forward direction: rank ≤ 2 forces `b ∈ span u` or `c ∈ span v` -/

private lemma s2_rank_one_forward (u v : Fin 6 → F2)
    (hrankA : (rankOneMatrix (K := F2) u v).rank = 1)
    (b c : Fin 6 → F2) (d : F2)
    (hMrank : (borderCompletion (rankOneMatrix (K := F2) u v) b c d).rank ≤ 2) :
    (∃ a : F2, b = a • u) ∨ (∃ a : F2, c = a • v) := by
  by_cases hcprop : ∃ a : F2, c = a • v
  · exact Or.inr hcprop
  · left
    have hu0 : u ≠ 0 := rankOneMatrix_left_ne_zero hrankA
    have hv0 : v ≠ 0 := rankOneMatrix_right_ne_zero hrankA
    rcases exists_coord_eq_one hu0 with ⟨i0, hi0⟩
    rcases exists_coord_eq_one hv0 with ⟨j0, hj0⟩
    have hfind : ∃ j1 : Fin 6, c j1 ≠ c j0 * v j1 := by
      by_contra h
      apply hcprop
      refine ⟨c j0, ?_⟩
      ext j
      change c j = c j0 * v j
      by_contra hj
      exact h ⟨j, hj⟩
    rcases hfind with ⟨j1, hj1ne⟩
    have hδ : c j1 + c j0 * v j1 = 1 := f2_add_eq_one_of_ne hj1ne
    let M : Mat7 F2 := borderCompletion (rankOneMatrix (K := F2) u v) b c d
    let j0' : Fin 7 := Fin.castLE (Nat.le_succ 6) j0
    let j1' : Fin 7 := Fin.castLE (Nat.le_succ 6) j1
    let col0 : Fin 7 → F2 := M.col j0'
    let col1 : Fin 7 → F2 := M.col j1'
    have hcol0 : col0 = v j0 • ext7 u + c j0 • lastCoord :=
      col_castLE u v b c d j0
    have hcol1 : col1 = v j1 • ext7 u + c j1 • lastCoord :=
      col_castLE u v b c d j1
    let i0' : Fin 7 := Fin.castLE (Nat.le_succ 6) i0
    have hcol0_i0 : col0 i0' = 1 := by
      rw [hcol0]
      change (v j0 • ext7 u + c j0 • lastCoord)
        (Fin.castLE (Nat.le_succ 6) i0) = 1
      rw [eval_ext7_comb_lt u v c j0 i0, hj0, hi0, mul_one]
    have hcol1_i0 : col1 i0' = v j1 := by
      rw [hcol1]
      change (v j1 • ext7 u + c j1 • lastCoord)
        (Fin.castLE (Nat.le_succ 6) i0) = v j1
      rw [eval_ext7_comb_lt u v c j1 i0, hi0, mul_one]
    have hcol0_last : col0 (6 : Fin 7) = c j0 := by
      rw [hcol0]
      exact eval_ext7_comb_last u v c j0
    have hcol1_last : col1 (6 : Fin 7) = c j1 := by
      rw [hcol1]
      exact eval_ext7_comb_last u v c j1
    have hli : LinearIndependent F2 ![col0, col1] := by
      rw [linearIndependent_fin2]
      change col1 ≠ 0 ∧ ∀ a : F2, a • col1 ≠ col0
      constructor
      · intro hzero
        have h := congrFun hzero i0'
        change col1 i0' = 0 at h
        rw [hcol1_i0] at h
        have hv1zero : v j1 = 0 := h
        have h' := congrFun hzero (6 : Fin 7)
        change col1 (6 : Fin 7) = 0 at h'
        rw [hcol1_last] at h'
        have hc1zero : c j1 = 0 := h'
        rw [hv1zero, hc1zero, mul_zero, add_zero] at hδ
        exact f2_zero_ne_one hδ
      · intro a ha
        rcases f2_zero_or_one a with rfl | rfl
        · rw [zero_smul] at ha
          have h := congrFun ha i0'
          change (0 : F2) = col0 i0' at h
          rw [hcol0_i0] at h
          exact f2_zero_ne_one h
        · rw [one_smul] at ha
          have hv1 : v j1 = 1 := by
            have h := congrFun ha i0'
            change col1 i0' = col0 i0' at h
            rw [hcol1_i0, hcol0_i0] at h
            exact h
          have hc1 : c j1 = c j0 := by
            have h := congrFun ha (6 : Fin 7)
            change col1 (6 : Fin 7) = col0 (6 : Fin 7) at h
            rw [hcol1_last, hcol0_last] at h
            exact h
          rw [hv1, hc1, mul_one, f2_add_self] at hδ
          exact f2_zero_ne_one hδ
    let S : Submodule F2 (Fin 7 → F2) := Submodule.span F2 (Set.range M.col)
    have hSfin : Module.finrank F2 S = M.rank := by
      change Module.finrank F2 (Submodule.span F2 (Set.range M.col)) = M.rank
      exact Matrix.finrank_span_range_col M
    have hSle : Module.finrank F2 S ≤ 2 := by
      rw [hSfin]
      change M.rank ≤ 2 at hMrank
      exact hMrank
    let S2 : Submodule F2 (Fin 7 → F2) :=
      Submodule.span F2 ({col0, col1} : Set (Fin 7 → F2))
    have hrange : Set.range ![col0, col1] = ({col0, col1} : Set (Fin 7 → F2)) := by
      ext z
      constructor
      · rintro ⟨k, rfl⟩
        fin_cases k
        · exact Set.mem_insert _ _
        · exact Set.mem_insert_of_mem _ (Set.mem_singleton _)
      · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        rintro (rfl | rfl)
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
    have hfinS2 : Module.finrank F2 S2 = 2 := by
      have hspan : S2 = Submodule.span F2 (Set.range ![col0, col1]) := by
        change Submodule.span F2 ({col0, col1} : Set (Fin 7 → F2)) =
          Submodule.span F2 (Set.range ![col0, col1])
        rw [hrange]
      rw [hspan, finrank_span_eq_card hli]
      rfl
    have hS2_le_S : S2 ≤ S := by
      change Submodule.span F2 ({col0, col1} : Set (Fin 7 → F2)) ≤ S
      rw [Submodule.span_le]
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl
      · change M.col j0' ∈ S
        exact Submodule.subset_span (Set.mem_range_self j0')
      · change M.col j1' ∈ S
        exact Submodule.subset_span (Set.mem_range_self j1')
    have hSfin_eq : Module.finrank F2 S = Module.finrank F2 S2 := by
      have hmono := Submodule.finrank_mono hS2_le_S
      rw [hfinS2] at hmono
      rw [hfinS2]
      exact le_antisymm hSle hmono
    have hS_eq_S2 : S = S2 :=
      (Submodule.eq_of_le_of_finrank_eq hS2_le_S hSfin_eq.symm).symm
    have hcol6mem : M.col (6 : Fin 7) ∈ S2 := by
      rw [← hS_eq_S2]
      exact Submodule.subset_span (Set.mem_range_self (6 : Fin 7))
    have hmem := hcol6mem
    change M.col (6 : Fin 7) ∈ Submodule.span F2 ({col0, col1} : Set (Fin 7 → F2)) at hmem
    rw [Submodule.mem_span_pair] at hmem
    rcases hmem with ⟨α, β, hαβ⟩
    refine ⟨α * v j0 + β * v j1, ?_⟩
    ext i
    let i' : Fin 7 := Fin.castLE (Nat.le_succ 6) i
    have hαβ_i := congrFun hαβ i'
    change α * col0 i' + β * col1 i' = M.col (6 : Fin 7) i' at hαβ_i
    have hcol0_i : col0 i' = v j0 * u i := by
      rw [hcol0]
      exact eval_ext7_comb_lt u v c j0 i
    have hcol1_i : col1 i' = v j1 * u i := by
      rw [hcol1]
      exact eval_ext7_comb_lt u v c j1 i
    have hM_i : M.col (6 : Fin 7) i' = b i := by
      change borderCompletion (rankOneMatrix (K := F2) u v) b c d
        (Fin.castLE (Nat.le_succ 6) i) (6 : Fin 7) = b i
      exact borderCompletion_top_last u v b c d i
    rw [hcol0_i, hcol1_i, hM_i] at hαβ_i
    show b i = (α * v j0 + β * v j1) * u i
    rw [← hαβ_i]
    ring

/-! ## Backward direction: `b ∈ span u` or `c ∈ span v` gives rank ≤ 2 -/

private lemma s2_rank_one_backward (u v : Fin 6 → F2)
    (b c : Fin 6 → F2) (d : F2)
    (h : (∃ a : F2, b = a • u) ∨ (∃ a : F2, c = a • v)) :
    (borderCompletion (rankOneMatrix (K := F2) u v) b c d).rank ≤ 2 := by
  let M : Mat7 F2 := borderCompletion (rankOneMatrix (K := F2) u v) b c d
  let S : Submodule F2 (Fin 7 → F2) := Submodule.span F2 (Set.range M.col)
  have hSfin : Module.finrank F2 S = M.rank := by
    change Module.finrank F2 (Submodule.span F2 (Set.range M.col)) = M.rank
    exact Matrix.finrank_span_range_col M
  have hu7W : ext7 u ∈ Submodule.span F2 ({ext7 u, lastCoord} : Set (Fin 7 → F2)) :=
    Submodule.subset_span (Set.mem_insert _ _)
  have he6W : lastCoord ∈ Submodule.span F2 ({ext7 u, lastCoord} : Set (Fin 7 → F2)) :=
    Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have hSbound : Module.finrank F2 S ≤ 2 := by
    rcases h with ⟨a, ha⟩ | ⟨a, ha⟩
    · -- Case `b = a • u`: all columns lie in `span{(u,0), e₆}`.
      let W : Submodule F2 (Fin 7 → F2) :=
        Submodule.span F2 ({ext7 u, lastCoord} : Set (Fin 7 → F2))
      have hWle : Module.finrank F2 W ≤ 2 := finrank_span_pair_le_two (ext7 u) lastCoord
      have hS_le_W : S ≤ W := by
        change Submodule.span F2 (Set.range M.col) ≤ W
        rw [Submodule.span_le]
        intro x hx
        rcases hx with ⟨j, rfl⟩
        by_cases hj : j = (6 : Fin 7)
        · subst hj
          have hcol6 : M.col (6 : Fin 7) = ext7 b + d • lastCoord :=
            col_last u v b c d
          rw [hcol6, ha, ext7_smul]
          exact Submodule.add_mem W
            (Submodule.smul_mem W a (hu7W))
            (Submodule.smul_mem W d (he6W))
        · have hlt : j.val < 6 := fin7_lt_six_of_ne_six hj
          let j0 : Fin 6 := ⟨j.val, hlt⟩
          have hj_eq : Fin.castLE (Nat.le_succ 6) j0 = j := Fin.ext rfl
          have hcol : M.col j = v j0 • ext7 u + c j0 • lastCoord := by
            rw [← hj_eq]
            exact col_castLE u v b c d j0
          rw [hcol]
          exact Submodule.add_mem W
            (Submodule.smul_mem W (v j0) (hu7W))
            (Submodule.smul_mem W (c j0) (he6W))
      have hmono := Submodule.finrank_mono hS_le_W
      exact le_trans hmono hWle
    · -- Case `c = a • v`: first six columns are multiples of `(u, a)`.
      let z : Fin 7 → F2 := ext7 u + a • lastCoord
      let W : Submodule F2 (Fin 7 → F2) :=
        Submodule.span F2 ({z, M.col (6 : Fin 7)} : Set (Fin 7 → F2))
      have hWle : Module.finrank F2 W ≤ 2 :=
        finrank_span_pair_le_two z (M.col (6 : Fin 7))
      have hzW : z ∈ W :=
        Submodule.subset_span (Set.mem_insert _ _)
      have hcol6W : M.col (6 : Fin 7) ∈ W :=
        Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
      have hS_le_W : S ≤ W := by
        change Submodule.span F2 (Set.range M.col) ≤ W
        rw [Submodule.span_le]
        intro x hx
        rcases hx with ⟨j, rfl⟩
        by_cases hj : j = (6 : Fin 7)
        · subst hj
          exact hcol6W
        · have hlt : j.val < 6 := fin7_lt_six_of_ne_six hj
          let j0 : Fin 6 := ⟨j.val, hlt⟩
          have hj_eq : Fin.castLE (Nat.le_succ 6) j0 = j := Fin.ext rfl
          have hcol : M.col j = v j0 • ext7 u + c j0 • lastCoord := by
            rw [← hj_eq]
            exact col_castLE u v b c d j0
          have hcval : c j0 = a * v j0 := by
            rw [ha]
            change a • v j0 = a * v j0
            rfl
          have hcol_eq : M.col j = v j0 • z := by
            rw [hcol, hcval]
            change v j0 • ext7 u + (a * v j0) • lastCoord =
              v j0 • (ext7 u + a • lastCoord)
            rw [smul_add, smul_smul]
            rw [mul_comm a (v j0)]
          rw [hcol_eq]
          exact Submodule.smul_mem W (v j0) hzW
      have hmono := Submodule.finrank_mono hS_le_W
      exact le_trans hmono hWle
  rw [← hSfin]
  exact hSbound

/-! ## Main theorem -/

/-- Lemma `lem:s2-rank-one` of the N11 paper, proved. -/
theorem lem_s2_rank_one_proved : lem_s2_rank_one := by
  intro u v hrank b c d
  constructor
  · intro hM
    exact s2_rank_one_forward u v hrank b c d hM
  · intro h
    exact s2_rank_one_backward u v b c d h

end N11
end ZpdAffineRank
