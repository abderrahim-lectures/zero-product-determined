import Research.Zpd.AffineRankA5
import Research.Zpd.AffineRankA4NoS2

/-!
# Supporting lemmas for `zpd-affine-rank-a5.tex`

This module collects elementary linear-algebra facts used in the proof of the
upper bound `m(A₅) ≤ 40`:

* `rank_embed75`: inserting a `7 × 5` matrix as the last five columns
  (with two leading zero columns) preserves the matrix rank;
* `rank_concat_le`: the rank of a `7 × 7` matrix obtained by concatenating
  the two columns of a `7 × 2` matrix with the five columns of a `7 × 5`
  matrix is at most the sum of the two ranks;
* the canonical decomposition `V_{K₅} = K₅ ⊕ U` of the kernel space into the
  embedded kernel block and the border space;
* `lem:rank-one-fibre`, transported from the `M_{7×m}` version proved in
  `AffineRankA4Fibre.lean`;
* a spanning of the kernel block `K₅` by nine explicit rank-one matrices
  (the determinant-one parameter rows of the paper).
-/

open Matrix
open scoped BigOperators

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace ZpdAffine.A5

variable {K : Type*} [Field K]

/-! ## Rank of the border embedding -/

lemma col_embed75_lt (C : Mat75 K) (j : Fin 7) (hj : (j : ℕ) < 2) :
    (embed75 K C).col j = 0 := by
  funext i
  have hle : (j : ℕ) ≤ 1 := by lia
  simp [Matrix.col_apply, embed75_apply, hle]

lemma col_embed75_ge (C : Mat75 K) (j : Fin 7) (hj : ¬ (j : ℕ) < 2) :
    (embed75 K C).col j = C.col ⟨(j : ℕ) - 2, by lia⟩ := by
  funext i
  have hle : ¬ (j : ℕ) ≤ 1 := by lia
  simp [Matrix.col_apply, embed75_apply, hle]

/-- Inserting a matrix as the last five columns behind two zero columns does
not change its rank. -/
lemma rank_embed75 (C : Mat75 K) :
    Matrix.rank (embed75 K C) = Matrix.rank C := by
  have hspan : Submodule.span K (Set.range (embed75 K C).col) =
      Submodule.span K (Set.range C.col) := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      by_cases h : (j : ℕ) < 2
      · rw [col_embed75_lt C j h]
        exact Submodule.zero_mem _
      · rw [col_embed75_ge C j h]
        exact Submodule.subset_span ⟨⟨(j : ℕ) - 2, by lia⟩, rfl⟩
    · rw [Submodule.span_le]
      rintro _ ⟨k, rfl⟩
      let j : Fin 7 := ⟨(k : ℕ) + 2, by lia⟩
      have hj : ¬ (j : ℕ) < 2 := by simp [j]
      have hcol : (embed75 K C).col j = C.col k := by
        rw [col_embed75_ge C j hj]
        have hidx : (⟨(j : ℕ) - 2, by lia⟩ : Fin 5) = k := by
          apply Fin.ext
          simp [j]
        rw [hidx]
      rw [← hcol]
      exact Submodule.subset_span ⟨j, rfl⟩
  rw [← Matrix.finrank_span_range_col (embed75 K C),
    ← Matrix.finrank_span_range_col C, hspan]

/-! ## Concatenation of a `7 × 2` and a `7 × 5` matrix -/

/-- Concatenate the two columns of `A : Mat72 K` and the five columns of
`B : Mat75 K` into a `7 × 7` matrix. -/
def concat (A : Mat72 K) (B : Mat75 K) : Mat7 K :=
  Matrix.of fun i j =>
    if h : (j : ℕ) < 2 then A i ⟨j, h⟩ else B i ⟨(j : ℕ) - 2, by lia⟩

@[simp] lemma concat_apply (A : Mat72 K) (B : Mat75 K) (i : Fin 7) (j : Fin 7) :
    concat A B i j =
      if h : (j : ℕ) < 2 then A i ⟨j, h⟩ else B i ⟨(j : ℕ) - 2, by lia⟩ := rfl

lemma concat_eq_lift72_add_embed75 (A : Mat72 K) (B : Mat75 K) :
    concat A B = lift72 K A + embed75 K B := by
  ext i j
  rw [concat_apply, Matrix.add_apply]
  by_cases h : (j : ℕ) < 2
  · rw [dif_pos h]
    have hle : (j : ℕ) ≤ 1 := by lia
    have h1 : lift72 K A i j = A i ⟨j, h⟩ := by simp [lift72, hle]
    have h2 : embed75 K B i j = 0 := by simp [embed75_apply, hle]
    rw [h1, h2, add_zero]
  · rw [dif_neg h]
    have hle1 : ¬ (j : ℕ) ≤ 1 := by lia
    have hle2 : ¬ (j : ℕ) < 2 := h
    have h1 : lift72 K A i j = 0 := by simp [lift72, hle1]
    have h2 : embed75 K B i j = B i ⟨(j : ℕ) - 2, by lia⟩ := by
      simp [embed75_apply, hle1]
    rw [h1, h2, zero_add]

/-- Rank bound for horizontal concatenation: the rank of the `7 × 7` matrix
formed by the columns of `A` and `B` is at most `rank A + rank B`. -/
lemma rank_concat_le (A : Mat72 K) (B : Mat75 K) :
    Matrix.rank (concat A B) ≤ Matrix.rank A + Matrix.rank B := by
  let VA : Submodule K (Fin 7 → K) :=
    Submodule.span K (Set.range A.col)
  let VB : Submodule K (Fin 7 → K) :=
    Submodule.span K (Set.range B.col)
  let VC : Submodule K (Fin 7 → K) :=
    Submodule.span K (Set.range (concat A B).col)
  have hle : VC ≤ VA ⊔ VB := by
    rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    by_cases h : (j : ℕ) < 2
    · have hcol : (concat A B).col j = A.col ⟨j, h⟩ := by
        funext i
        simp [Matrix.col_apply, concat_apply, h]
      rw [hcol]
      exact Submodule.mem_sup_left (Submodule.subset_span ⟨⟨j, h⟩, rfl⟩)
    · have hcol : (concat A B).col j =
          B.col ⟨(j : ℕ) - 2, by lia⟩ := by
        funext i
        simp [Matrix.col_apply, concat_apply, h]
      rw [hcol]
      exact Submodule.mem_sup_right (Submodule.subset_span ⟨⟨(j : ℕ) - 2, by lia⟩, rfl⟩)
  have hfin : Module.finrank K VC ≤ Module.finrank K ↥(VA ⊔ VB) :=
    Submodule.finrank_mono hle
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq VA VB
  have hsum : Module.finrank K ↥(VA ⊔ VB) ≤
      Module.finrank K VA + Module.finrank K VB := by
    lia
  have hA : Module.finrank K VA = Matrix.rank A := Matrix.finrank_span_range_col A
  have hB : Module.finrank K VB = Matrix.rank B := Matrix.finrank_span_range_col B
  have hC : Module.finrank K VC = Matrix.rank (concat A B) :=
    Matrix.finrank_span_range_col (concat A B)
  have hfin' : Matrix.rank (concat A B) ≤ Module.finrank K ↥(VA ⊔ VB) := by
    rw [← hC]
    exact hfin
  have hsum' : Module.finrank K ↥(VA ⊔ VB) ≤ Matrix.rank A + Matrix.rank B := by
    rw [← hA, ← hB]
    exact hsum
  exact hfin'.trans hsum'

/-! ## The decomposition `V_{K₅} = K₅ ⊕ U` -/

/-- Embed the kernel block `K₅ ⊆ M_{7×2}` into `V_{K₅} ⊆ M_7` by placing it
in the first two columns and padding with zero columns. -/
noncomputable def embedK5 (K : Type*) [Field K] : K5 K →ₗ[K] VK5 K where
  toFun A := ⟨lift72 K A.1, lift72_mem_VK5 K A.1 A.2⟩
  map_add' A B := by
    apply Subtype.ext
    ext i j
    by_cases h : (j : ℕ) < 2
    · have hle : (j : ℕ) ≤ 1 := by lia
      simp [lift72, hle]
    · have hle : ¬ (j : ℕ) ≤ 1 := by lia
      simp [lift72, hle]
  map_smul' c A := by
    apply Subtype.ext
    ext i j
    by_cases h : (j : ℕ) < 2
    · have hle : (j : ℕ) ≤ 1 := by lia
      simp [lift72, hle]
    · have hle : ¬ (j : ℕ) ≤ 1 := by lia
      simp [lift72, hle]

/-- Embed the border space `U = ker(topLeftLin) ⊆ M_7` into `V_{K₅}`. -/
noncomputable def embedU (K : Type*) [Field K] : U K →ₗ[K] VK5 K where
  toFun B := ⟨B.1, by
    rw [VK5, Submodule.mem_comap]
    have hB : topLeftLin K B.1 = 0 := B.2
    rw [hB]
    exact (K5 K).zero_mem⟩
  map_add' B C := by
    apply Subtype.ext
    rfl
  map_smul' c B := by
    apply Subtype.ext
    rfl

@[simp] lemma embedK5_apply (A : K5 K) :
    (embedK5 K A : Mat7 K) = lift72 K A.1 := rfl

@[simp] lemma embedU_apply (B : U K) :
    (embedU K B : Mat7 K) = B.1 := rfl

/-- The border component of a member of `V_{K₅}`. -/
noncomputable def uPart (K : Type*) [Field K] (M : VK5 K) : U K :=
  ⟨M.1 - lift72 K (topLeftLin K M.1), by
    rw [U, LinearMap.mem_ker]
    rw [map_sub, topLeftLin_lift72]
    rw [sub_self]⟩

lemma decompose_VK5 (M : VK5 K) :
    embedK5 K (topLeftOnV K M) + embedU K (uPart K M) = M := by
  apply Subtype.ext
  change lift72 K (topLeftLin K M.1) + (M.1 - lift72 K (topLeftLin K M.1)) = M.1
  abel

/-- Every member of `V_{K₅}` decomposes as its embedded kernel block plus a
border matrix. -/
lemma exists_decompose_VK5 (M : VK5 K) :
    ∃ (A : K5 K) (B : U K), embedK5 K A + embedU K B = M :=
  ⟨topLeftOnV K M, uPart K M, decompose_VK5 (K := K) M⟩

/-- A matrix in `U` is the zero-padded embedding of its border columns. -/
lemma U_eq_embed75_borderLin (B : U K) :
    B.1 = embed75 K (borderLin K B.1) := by
  have hB : topLeftLin K B.1 = 0 := B.2
  exact (embed75_borderLin K B.1 hB).symm

/-! ## Lemma `lem:rank-one-fibre` -/

/-- Paper statement of `lem:rank-one-fibre`: for `m ≥ 1`, two independent
linear forms on `M_{7×m}(K)` map the rank-one matrices onto `K²`. -/
theorem lem_rank_one_fibre :
    lem_rank_one_fibre_statement (K := K) := by
  intro m hm l1 l2 hind c
  obtain ⟨u, v, hu, hv, h1, h2⟩ :=
    Zpd.A4Paper.rank_one_fibre_outer (K := K) hm l1 l2 hind c.1 c.2
  refine ⟨Matrix.of (fun i j => u i * v j), ⟨u, v, rfl⟩, h1, h2⟩

/-! ## A spanning of `K₅` by nine rank-one matrices -/

/-- The nine parameter vectors of the paper in coordinates `(a,b,c,d,e,f,g,h,i)`. -/
def k5ParamVec : Fin 9 → (Fin 9 → K)
  | 0 => Pi.single 4 (1 : K)                              -- e
  | 1 => Pi.single 5 (1 : K)                              -- f
  | 2 => Pi.single 6 (1 : K)                              -- g
  | 3 => Pi.single 7 (1 : K)                              -- h
  | 4 => Pi.single 8 (1 : K)                              -- i
  | 5 => Pi.single 2 (1 : K)                              -- c
  | 6 => Pi.single 3 (1 : K)                              -- d
  | 7 => Pi.single 0 (1 : K) - Pi.single 2 (1 : K) + Pi.single 6 (1 : K)  -- a-c+g
  | _ => Pi.single 1 (1 : K) - Pi.single 3 (1 : K) + Pi.single 7 (1 : K)  -- b-d+h

/-- The nine rank-one matrices in the kernel block `K₅`. -/
noncomputable def k5RankOne (r : Fin 9) : Mat72 K :=
  K5Param K (k5ParamVec (K := K) r)

lemma k5RankOne_mem (r : Fin 9) : k5RankOne (K := K) r ∈ K5 K := by
  refine ⟨k5ParamVec (K := K) r, ?_⟩
  rfl

/-- Each of the nine matrices has matrix rank one. -/
lemma k5RankOne_rank (r : Fin 9) :
    Matrix.rank (k5RankOne (K := K) r) = 1 := by
  fin_cases r
  · change Matrix.rank (k5RankOne (K := K) 0) = 1
    have h : k5RankOne (K := K) 0 =
        ZpdAffineRankA4.outer (K := K) (fun i : Fin 7 => if i.val = 0 then (1 : K) else 0)
          (fun j : Fin 2 => if j.val = 1 then (1 : K) else 0) := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [k5RankOne, K5Param, k5ParamVec]
    rw [h]
    apply ZpdAffineRankA4.rank_outer_eq_one
    · intro hu; have := congr_fun hu 0; simp at this
    · intro hv; have := congr_fun hv 1; simp at this
  · change Matrix.rank (k5RankOne (K := K) 1) = 1
    have h : k5RankOne (K := K) 1 =
        ZpdAffineRankA4.outer (K := K) (fun i : Fin 7 => if i.val = 1 then (1 : K) else 0)
          (fun j : Fin 2 => if j.val = 1 then (1 : K) else 0) := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [k5RankOne, K5Param, k5ParamVec]
    rw [h]
    apply ZpdAffineRankA4.rank_outer_eq_one
    · intro hu; have := congr_fun hu 1; simp at this
    · intro hv; have := congr_fun hv 1; simp at this
  · change Matrix.rank (k5RankOne (K := K) 2) = 1
    have h : k5RankOne (K := K) 2 =
        ZpdAffineRankA4.outer (K := K) (fun i : Fin 7 => if i.val = 2 then (1 : K) else 0)
          (fun j : Fin 2 => if j.val = 1 then (1 : K) else 0) := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [k5RankOne, K5Param, k5ParamVec]
    rw [h]
    apply ZpdAffineRankA4.rank_outer_eq_one
    · intro hu; have := congr_fun hu 2; simp at this
    · intro hv; have := congr_fun hv 1; simp at this
  · change Matrix.rank (k5RankOne (K := K) 3) = 1
    have h : k5RankOne (K := K) 3 =
        ZpdAffineRankA4.outer (K := K) (fun i : Fin 7 => if i.val = 3 then (1 : K) else 0)
          (fun j : Fin 2 => if j.val = 1 then (1 : K) else 0) := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [k5RankOne, K5Param, k5ParamVec]
    rw [h]
    apply ZpdAffineRankA4.rank_outer_eq_one
    · intro hu; have := congr_fun hu 3; simp at this
    · intro hv; have := congr_fun hv 1; simp at this
  · change Matrix.rank (k5RankOne (K := K) 4) = 1
    have h : k5RankOne (K := K) 4 =
        ZpdAffineRankA4.outer (K := K) (fun i : Fin 7 => if i.val = 4 then (1 : K) else 0)
          (fun j : Fin 2 => if j.val = 1 then (1 : K) else 0) := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [k5RankOne, K5Param, k5ParamVec]
    rw [h]
    apply ZpdAffineRankA4.rank_outer_eq_one
    · intro hu; have := congr_fun hu 4; simp at this
    · intro hv; have := congr_fun hv 1; simp at this
  · change Matrix.rank (k5RankOne (K := K) 5) = 1
    have h : k5RankOne (K := K) 5 =
        ZpdAffineRankA4.outer (K := K) (fun i : Fin 7 => if i.val = 5 then (1 : K) else 0)
          (fun j : Fin 2 => if j.val = 0 then (1 : K) else 0) := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [k5RankOne, K5Param, k5ParamVec]
    rw [h]
    apply ZpdAffineRankA4.rank_outer_eq_one
    · intro hu; have := congr_fun hu 5; simp at this
    · intro hv; have := congr_fun hv 0; simp at this
  · change Matrix.rank (k5RankOne (K := K) 6) = 1
    have h : k5RankOne (K := K) 6 =
        ZpdAffineRankA4.outer (K := K) (fun i : Fin 7 => if i.val = 6 then (1 : K) else 0)
          (fun j : Fin 2 => if j.val = 0 then (1 : K) else 0) := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [k5RankOne, K5Param, k5ParamVec]
    rw [h]
    apply ZpdAffineRankA4.rank_outer_eq_one
    · intro hu; have := congr_fun hu 6; simp at this
    · intro hv; have := congr_fun hv 0; simp at this
  · change Matrix.rank (k5RankOne (K := K) 7) = 1
    have h : k5RankOne (K := K) 7 =
        ZpdAffineRankA4.outer (K := K)
          (fun i : Fin 7 => (if i.val = 2 then (1 : K) else 0) -
            (if i.val = 5 then (1 : K) else 0))
          (fun _ : Fin 2 => (1 : K)) := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [k5RankOne, K5Param, k5ParamVec]
    rw [h]
    apply ZpdAffineRankA4.rank_outer_eq_one
    · intro hu; have h2 := congr_fun hu 2; simp at h2
    · intro hv; have h0 := congr_fun hv 0; simp at h0
  · change Matrix.rank (k5RankOne (K := K) 8) = 1
    have h : k5RankOne (K := K) 8 =
        ZpdAffineRankA4.outer (K := K)
          (fun i : Fin 7 => (if i.val = 3 then (1 : K) else 0) -
            (if i.val = 6 then (1 : K) else 0))
          (fun _ : Fin 2 => (1 : K)) := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [k5RankOne, K5Param, k5ParamVec]
    rw [h]
    apply ZpdAffineRankA4.rank_outer_eq_one
    · intro hu; have h3 := congr_fun hu 3; simp at h3
    · intro hv; have h0 := congr_fun hv 0; simp at h0

/-- The nine rank-one elements of `K₅`, as members of the subtype `K5 K`. -/
noncomputable def k5RankOneElem (r : Fin 9) : K5 K :=
  ⟨k5RankOne (K := K) r, k5RankOne_mem (K := K) r⟩

/-- Explicit expansion of an arbitrary member of `K₅` in the nine rank-one
elements. -/
lemma k5RankOne_expand (A : K5 K) :
    ∃ c : Fin 9 → K, A = ∑ r : Fin 9, c r • k5RankOneElem (K := K) r := by
  -- Read the parameters of `A`.
  let p : Fin 9 → K := K5Inv K A.1
  have hA : A.1 = K5Param K p := by
    have hmem : A.1 ∈ K5 K := A.2
    obtain ⟨q, hq⟩ := hmem
    have hp : K5Inv K A.1 = q := by
      rw [← hq]
      simpa [K5ParamLin] using K5Inv_K5Param (K := K) q
    change p = q at hp
    rw [← hq, hp]
    rfl
  -- The coefficients of the nine-vector expansion:
  -- `(a,b,c,d,e,f,g,h,i) = a(e0-e2+e6) + b(e1-e3+e7) + (c+a)e2 + (d+b)e3
  --  + e·e4 + f·e5 + (g-a)e6 + (h-b)e7 + i·e8`.
  let c : Fin 9 → K := fun r =>
    match r.val with
    | 0 => p 4
    | 1 => p 5
    | 2 => p 6 - p 0
    | 3 => p 7 - p 1
    | 4 => p 8
    | 5 => p 2 + p 0
    | 6 => p 3 + p 1
    | 7 => p 0
    | _ => p 1
  refine ⟨c, ?_⟩
  -- It is enough to check equality of the parameter vectors, since
  -- `K5ParamLin` is injective.
  have hparam : p = ∑ r : Fin 9, c r • k5ParamVec (K := K) r := by
    funext i
    fin_cases i <;>
      simp [c, k5ParamVec, Fin.sum_univ_succ, Fin.sum_univ_eight,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul] <;> ring
  apply Subtype.ext
  change A.1 = ∑ r : Fin 9, c r • K5Param K (k5ParamVec (K := K) r)
  rw [hA]
  calc
    K5Param K p = K5ParamLin K p := rfl
    _ = K5ParamLin K (∑ r : Fin 9, c r • k5ParamVec (K := K) r) := by rw [hparam]
    _ = ∑ r : Fin 9, c r • K5Param K (k5ParamVec (K := K) r) := by
      simp only [map_sum, map_smul]
      rfl
/-- If a linear map out of `K₅` does not vanish on some element, it does not
vanish on one of the nine rank-one elements. -/
lemma exists_rankOne_apply_ne_zero {E : Type*} [AddCommGroup E] [Module K E]
    (f : K5 K →ₗ[K] E) (hf : f ≠ 0) :
    ∃ r : Fin 9, f (k5RankOneElem (K := K) r) ≠ 0 := by
  by_contra h
  push_neg at h
  apply hf
  apply LinearMap.ext
  intro A
  obtain ⟨c, hc⟩ := k5RankOne_expand (K := K) A
  rw [hc, map_sum]
  refine Finset.sum_eq_zero ?_
  intro r _
  rw [map_smul, h r, smul_zero]

end ZpdAffine.A5
