import Research.Zpd.AffineRankN11Assembly

/-!
# Proof of `lem:s1-rank-one`

This module proves the degree-one exclusion for the `s = 1` case of
`zpd-affine-rank-n11.tex`, i.e. the statement `ZpdAffineRank.N11.lem_s1_rank_one`
from `AffineRankN11.lean`.

The mathematical input is the rank-one locus of the border space `U = borderU`:
every border matrix supported in the last column, and every border matrix
supported in the last row, has rank at most one, and every border matrix is a
sum of one of each kind.  Consequently a nonzero linear map on `U` cannot
vanish on all rank-at-most-one border matrices.  Since the image `π(U)` is
one-dimensional, any prescribed image vector in `π(U)` is hit by a
rank-at-most-one border matrix.  Adding this matrix to a rank-one `A` with
the same slice value produces a rank-at-most-two element of the avoided fibre
`π⁻¹(b)`, contradicting `FiberAvoids π b`.
-/

open Matrix ZpdAffineRank
open scoped BigOperators

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace ZpdAffineRank
namespace N11

noncomputable section

/-! ## The two visible rank-one pieces of the border space -/

/-- The `7 × 7` matrix whose only possibly nonzero entries are in the last
column, equal to the vector `v`. -/
def borderColVec (v : Fin 7 → F2) : Mat7 F2 :=
  fun i j => if j = 6 then v i else 0

/-- The `7 × 7` matrix whose only possibly nonzero entries are in the last
row, equal to the vector `w`. -/
def borderRowVec (w : Fin 7 → F2) : Mat7 F2 :=
  fun i j => if i = 6 then w j else 0

lemma topLeft_borderColVec (v : Fin 7 → F2) :
    topLeftLinear F2 (borderColVec v) = 0 := by
  ext i j
  have hj : (Fin.castLE sixLEseven j : Fin 7) ≠ 6 := by
    intro heq
    have hv : (j : ℕ) = 6 := by
      simpa using congrArg Fin.val heq
    exact Nat.ne_of_lt j.isLt hv
  simp [topLeftLinear, borderColVec, hj]

lemma topLeft_borderRowVec (w : Fin 7 → F2) :
    topLeftLinear F2 (borderRowVec w) = 0 := by
  ext i j
  have hi : (Fin.castLE sixLEseven i : Fin 7) ≠ 6 := by
    intro heq
    have hv : (i : ℕ) = 6 := by
      simpa using congrArg Fin.val heq
    exact Nat.ne_of_lt i.isLt hv
  simp [topLeftLinear, borderRowVec, hi]

lemma borderColVec_mem_borderU (v : Fin 7 → F2) :
    borderColVec v ∈ borderU F2 :=
  (mem_borderU _).mpr (topLeft_borderColVec v)

lemma borderRowVec_mem_borderU (w : Fin 7 → F2) :
    borderRowVec w ∈ borderU F2 :=
  (mem_borderU _).mpr (topLeft_borderRowVec w)

/-- A border matrix supported in the last column has rank at most one. -/
lemma rank_borderColVec_le_one (v : Fin 7 → F2) :
    (borderColVec v).rank ≤ 1 := by
  rw [← Matrix.finrank_span_range_col]
  have hspan : Submodule.span F2 (Set.range (borderColVec v).col) ≤
      Submodule.span F2 ({v} : Set (Fin 7 → F2)) := by
    rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    by_cases hj : j = 6
    · have hcol : (borderColVec v).col j = v := by
        funext i
        simp [Matrix.col, borderColVec, hj]
      rw [hcol]
      exact Submodule.subset_span (by simp)
    · have hcol0 : (borderColVec v).col j = 0 := by
        funext i
        simp [Matrix.col, borderColVec, hj]
      rw [hcol0]
      exact Submodule.zero_mem _
  exact le_trans (Submodule.finrank_mono hspan)
    (finrank_span_singleton_le_one (K := F2) v)

/-- A border matrix supported in the last row has rank at most one. -/
lemma rank_borderRowVec_le_one (w : Fin 7 → F2) :
    (borderRowVec w).rank ≤ 1 := by
  rw [← Matrix.finrank_span_range_col]
  let e6 : Fin 7 → F2 := fun i => if i = 6 then 1 else 0
  have hspan : Submodule.span F2 (Set.range (borderRowVec w).col) ≤
      Submodule.span F2 ({e6} : Set (Fin 7 → F2)) := by
    rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    have hcol : (borderRowVec w).col j = w j • e6 := by
      funext i
      by_cases hi : i = 6 <;> simp [Matrix.col, borderRowVec, e6, hi]
    rw [hcol]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
  exact le_trans (Submodule.finrank_mono hspan)
    (finrank_span_singleton_le_one (K := F2) e6)

/-- Every border matrix is the sum of a matrix supported in its last column
and a matrix supported in its last row (with the bottom-right corner placed
in the column piece). -/
lemma border_eq_col_add_row {B : Mat7 F2} (hB : B ∈ borderU F2) :
    B = borderColVec (fun i => B i 6) +
        borderRowVec (fun j => if j = 6 then 0 else B 6 j) := by
  have h0 : topLeftLinear F2 B = 0 := (mem_borderU B).mp hB
  ext i j
  by_cases hj : j = 6
  · simp [borderColVec, borderRowVec, hj]
  · by_cases hi : i = 6
    · simp [borderColVec, borderRowVec, hi, hj]
    · have hlti : (i : ℕ) < 6 := by
        have hle : (i : ℕ) ≤ 6 := Nat.lt_succ_iff.mp i.isLt
        exact Nat.lt_of_le_of_ne hle (by intro hv; apply hi; ext; exact hv)
      have hltj : (j : ℕ) < 6 := by
        have hle : (j : ℕ) ≤ 6 := Nat.lt_succ_iff.mp j.isLt
        exact Nat.lt_of_le_of_ne hle (by intro hv; apply hj; ext; exact hv)
      have hval0 := congrFun (congrFun h0 ⟨i.val, hlti⟩) ⟨j.val, hltj⟩
      have hBij : B i j = 0 := by
        simpa [topLeftLinear, Matrix.submatrix, Fin.castLE] using hval0
      simp [borderColVec, borderRowVec, hi, hj, hBij]

/-- If a linear map out of the border space is nonzero, then some
rank-at-most-one border matrix has nonzero image. -/
lemma exists_rank_le_one_of_map_ne_zero
    (f : borderU F2 →ₗ[F2] (Fin 3 → F2)) (hf : f ≠ 0) :
    ∃ B : borderU F2, B.1.rank ≤ 1 ∧ f B ≠ 0 := by
  by_contra h
  have hzero : ∀ B : borderU F2, B.1.rank ≤ 1 → f B = 0 := by
    intro B hB
    by_contra hne
    exact h ⟨B, hB, hne⟩
  apply hf
  refine LinearMap.ext fun B => ?_
  let Bc : borderU F2 :=
    ⟨borderColVec (fun i => B.1 i 6), borderColVec_mem_borderU _⟩
  let Br : borderU F2 :=
    ⟨borderRowVec (fun j => if j = 6 then 0 else B.1 6 j),
      borderRowVec_mem_borderU _⟩
  have hsum : B = Bc + Br := by
    apply Subtype.ext
    exact border_eq_col_add_row B.2
  have hrc : Bc.1.rank ≤ 1 := rank_borderColVec_le_one _
  have hrr : Br.1.rank ≤ 1 := rank_borderRowVec_le_one _
  have hfc : f Bc = 0 := hzero Bc hrc
  have hfr : f Br = 0 := hzero Br hrr
  calc f B = f (Bc + Br) := by rw [hsum]
    _ = f Bc + f Br := map_add f Bc Br
    _ = 0 := by rw [hfc, hfr, add_zero]

/-! ## Rank subadditivity for `7 × 7` matrices over `F₂` -/

/-- Rank is subadditive under matrix addition. -/
lemma rank_add_le_mat7 (A B : Mat7 F2) :
    (A + B).rank ≤ A.rank + B.rank := by
  rw [← Matrix.finrank_span_range_col (A + B),
    ← Matrix.finrank_span_range_col A, ← Matrix.finrank_span_range_col B]
  have hspan : Submodule.span F2 (Set.range (A + B).col) ≤
      Submodule.span F2 (Set.range A.col) ⊔
        Submodule.span F2 (Set.range B.col) := by
    rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    have hcol : (A + B).col j = A.col j + B.col j := by
      funext i
      simp [Matrix.col, Matrix.add_apply]
    rw [hcol]
    exact Submodule.add_mem_sup (Submodule.subset_span ⟨j, rfl⟩)
      (Submodule.subset_span ⟨j, rfl⟩)
  exact le_trans (Submodule.finrank_mono hspan)
    (Submodule.finrank_add_le_finrank_add_finrank _ _)

/-! ## Proof of the `s = 1` rank-one exclusion -/

/-- The statement `lem:s1-rank-one` of the paper, proved unconditionally. -/
theorem lem_s1_rank_one_proved : lem_s1_rank_one := by
  intro π b q hπsurj hb hdim hqsurj hqker hqb hfib A hAq hArank
  -- `w = π(A) + b` lies in the one-dimensional border image `W = π(U)`.
  let w : Fin 3 → F2 := π (KNftoVNF F2 A) + b
  have hqw : q w = 0 := by
    change q (π (KNftoVNF F2 A) + b) = 0
    rw [map_add, hAq, add_self_eq_zero_of_f2]
  have hwmem : w ∈ LinearMap.range (π.comp (borderUtoVNF F2)) := by
    rw [← hqker]
    exact LinearMap.mem_ker.mpr hqw
  have hWdim : Module.finrank F2 (LinearMap.range (π.comp (borderUtoVNF F2))) = 1 :=
    hdim
  by_cases hw0 : w = 0
  · -- Then `π(A) = b`, so the embedded rank-one matrix is in the avoided fibre.
    have hπA : π (KNftoVNF F2 A) = b := by
      have hsum : π (KNftoVNF F2 A) + b = 0 := hw0
      calc π (KNftoVNF F2 A)
          = (π (KNftoVNF F2 A) + b) + b := by
              rw [add_assoc, add_self_eq_zero_of_f2, add_zero]
        _ = 0 + b := by rw [hsum]
        _ = b := zero_add b
    have hfibA := hfib (KNftoVNF F2 A) hπA
    have hle : (KNftoVNF F2 A).1.rank ≤ 2 := by
      have hemb : (KNftoVNF F2 A).1 = emb6to7 A.1 := rfl
      rw [hemb]
      have h2 := rank_emb6to7_le A.1
      linarith
    linarith
  · -- `w ≠ 0` spans the one-dimensional space `W`.
    have hwne : w ≠ 0 := hw0
    have hWspan : LinearMap.range (π.comp (borderUtoVNF F2)) = F2 ∙ w :=
      eq_span_singleton_of_mem_of_finrank_eq_one hWdim hwmem hwne
    obtain ⟨B0, hB0⟩ := hwmem
    have hfne : π.comp (borderUtoVNF F2) ≠ 0 := by
      intro hzero
      have h0 : (π.comp (borderUtoVNF F2)) B0 = 0 := by
        rw [hzero]
        rfl
      rw [hB0] at h0
      exact hwne h0
    obtain ⟨B, hBrank, hfBne⟩ :=
      exists_rank_le_one_of_map_ne_zero (π.comp (borderUtoVNF F2)) hfne
    -- `π(B)` is a nonzero element of `W = span{w}`, hence equals `w` over `F₂`.
    have hwBmem : π (borderUtoVNF F2 B) ∈ F2 ∙ w := by
      rw [← hWspan]
      exact ⟨B, rfl⟩
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hwBmem
    have hc01 := f2_eq_zero_or_one c
    have hBw : π (borderUtoVNF F2 B) = w := by
      rcases hc01 with hc0 | hc1
      · rw [hc0, zero_smul] at hc
        exact absurd hc.symm hfBne
      · rw [hc1, one_smul] at hc
        exact hc.symm
    -- Add the rank-at-most-one border matrix and land in the fibre over `b`.
    let M : VNF F2 := KNftoVNF F2 A + borderUtoVNF F2 B
    have hπM : π M = b := by
      have hsum : π M = π (KNftoVNF F2 A) + π (borderUtoVNF F2 B) := by
        change π (KNftoVNF F2 A + borderUtoVNF F2 B) =
          π (KNftoVNF F2 A) + π (borderUtoVNF F2 B)
        rw [map_add]
      calc π M = π (KNftoVNF F2 A) + π (borderUtoVNF F2 B) := hsum
        _ = π (KNftoVNF F2 A) + w := by rw [hBw]
        _ = π (KNftoVNF F2 A) + (π (KNftoVNF F2 A) + b) := rfl
        _ = b := by rw [← add_assoc, add_self_eq_zero_of_f2, zero_add]
    have hfibM := hfib M hπM
    have hMrank : M.1.rank ≤ 2 := by
      have hM1 : M.1 = emb6to7 A.1 + B.1 := rfl
      rw [hM1]
      have hadd := rank_add_le_mat7 (emb6to7 A.1) B.1
      have hem := rank_emb6to7_le A.1
      linarith
    linarith

end

end N11
end ZpdAffineRank
