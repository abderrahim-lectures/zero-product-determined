import Mathlib
import Research.Zpd.AffineRankA3
import Research.Zpd.AffineRankA4

/-!
# Rank-one bases and outside-line bound for the `A₃` kernel block `K₃`

This file formalizes the `K₃` analogues of Lemma `lem:rank-one-bases` and
Lemma `lem:outside-line` of `papers/zpd-affine-rank-a4.tex`, over an
arbitrary field `K`.
-/

open Matrix
open scoped BigOperators

namespace ZpdAffineA3
namespace K3Data

variable {K : Type*} [Field K]

/-! ## Auxiliary rank-one notation -/

/-- Rank-one outer product in `M_{7×4}(K)`. -/
def out (u : Fin 7 → K) (v : Fin 4 → K) : Mat74 K := Matrix.vecMulVec u v

@[simp]
lemma out_apply (u : Fin 7 → K) (v : Fin 4 → K) (i : Fin 7) (j : Fin 4) :
    out u v i j = u i * v j := rfl

lemma rank_out_eq_one (u : Fin 7 → K) (v : Fin 4 → K) (hu : u ≠ 0) (hv : v ≠ 0) :
    Matrix.rank (out (K := K) u v) = 1 :=
  ZpdAffineRankA4.rank_outer_eq_one u v hu hv

lemma rank_out_eq_one_iff (u : Fin 7 → K) (v : Fin 4 → K) :
    Matrix.rank (out (K := K) u v) = 1 ↔ u ≠ 0 ∧ v ≠ 0 :=
  ZpdAffineRankA4.rank_outer_eq_one_iff u v

/-- Coordinate basis vector in `K^7`. -/
noncomputable def e7v (i : Fin 7) : Fin 7 → K := Pi.single i 1

/-- Coordinate basis vector in `K^4`. -/
noncomputable def e4v (j : Fin 4) : Fin 4 → K := Pi.single j 1

lemma e7v_ne_zero (i : Fin 7) : e7v (K := K) i ≠ 0 := by
  intro h
  have := congrFun h i
  simp [e7v] at this

lemma e4v_ne_zero (j : Fin 4) : e4v (K := K) j ≠ 0 := by
  intro h
  have := congrFun h j
  simp [e4v] at this

lemma matE74_eq_out (i : Fin 7) (j : Fin 4) :
    matE74 (K := K) i j = out (e7v i) (e4v j) := by
  funext r c
  simp only [matE74, out, Matrix.vecMulVec_apply, e7v, e4v]
  by_cases h1 : i = r
  · subst r
    by_cases h2 : j = c
    · subst c
      simp
    · have h2' : ¬ c = j := fun h => h2 h.symm
      simp [h2, h2']
  · have h1' : ¬ r = i := fun h => h1 h.symm
    simp [h1, h1']

/-! ## The 23-element rank-one basis of `K₃` -/

/-- The 20 pure coordinate units and 3 special rank-one matrices of
Lemma `lem:rank-one-bases` for `K₃`. -/
noncomputable def K3Basis : Fin 23 → Mat74 K :=
  ![matE74 (0 : Fin 7) 1,
    matE74 0 2,
    matE74 0 3,
    matE74 1 1,
    matE74 1 2,
    matE74 1 3,
    matE74 2 1,
    matE74 2 2,
    matE74 2 3,
    matE74 3 1,
    matE74 3 2,
    matE74 3 3,
    matE74 4 0,
    matE74 4 1,
    matE74 5 0,
    matE74 5 2,
    matE74 5 3,
    matE74 6 0,
    matE74 6 2,
    matE74 6 3,
    out (e7v 2 - e7v 5) (e4v 0 + e4v 1),
    out (e7v 3 - e7v 6) (e4v 0 + e4v 1),
    out (e7v 4 - e7v 6) (e4v 1 + e4v 2)]

/-- Membership characterisation of `K₃` in matrix entries `Mᵢⱼ`. -/
lemma mem_kerK3_iff (M : Mat74 K) :
    M ∈ kerK3 (K := K) ↔
      M 0 0 = 0 ∧ M 1 0 = 0 ∧ M 2 0 + M 5 1 = 0 ∧
        M 3 0 + M 4 2 + M 6 1 = 0 ∧ M 4 3 = 0 := by
  rw [kerK3, LinearMap.mem_ker]
  change toCoeffsK3 (K := K) M = 0 ↔ _
  have hval : toCoeffsK3 (K := K) M =
      ![M 0 0, M 1 0, M 2 0 + M 5 1, M 3 0 + M 4 2 + M 6 1, M 4 3] := rfl
  rw [hval]
  constructor
  · intro h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    have h2 := congrFun h 2
    have h3 := congrFun h 3
    have h4 := congrFun h 4
    simp only [Pi.zero_apply] at h0 h1 h2 h3 h4
    exact ⟨by simpa using h0, by simpa using h1, by simpa using h2,
      by simpa using h3, by simpa using h4⟩
  · rintro ⟨h0, h1, h2, h3, h4⟩
    funext t
    fin_cases t <;> simp [h0, h1, h2, h3, h4]

lemma rank_matE74_eq_one (i : Fin 7) (j : Fin 4) :
    Matrix.rank (matE74 (K := K) i j) = 1 := by
  rw [matE74_eq_out]
  exact rank_out_eq_one _ _ (e7v_ne_zero i) (e4v_ne_zero j)

lemma rank_K3Basis_specials :
    Matrix.rank (out (K := K) (e7v 2 - e7v 5) (e4v 0 + e4v 1)) = 1 ∧
    Matrix.rank (out (K := K) (e7v 3 - e7v 6) (e4v 0 + e4v 1)) = 1 ∧
    Matrix.rank (out (K := K) (e7v 4 - e7v 6) (e4v 1 + e4v 2)) = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · apply rank_out_eq_one
    · intro h; have := congrFun h 2; simp [e7v] at this
    · intro h; have := congrFun h 0; simp [e4v] at this
  · apply rank_out_eq_one
    · intro h; have := congrFun h 3; simp [e7v] at this
    · intro h; have := congrFun h 0; simp [e4v] at this
  · apply rank_out_eq_one
    · intro h; have := congrFun h 4; simp [e7v] at this
    · intro h; have := congrFun h 1; simp [e4v] at this

lemma rank_K3Basis (k : Fin 23) : Matrix.rank (K3Basis (K := K) k) = 1 := by
  fin_cases k <;>
    simp [K3Basis, rank_matE74_eq_one, rank_K3Basis_specials]

lemma K3Basis_mem_kerK3 (k : Fin 23) : K3Basis (K := K) k ∈ kerK3 (K := K) := by
  fin_cases k <;>
    simp [K3Basis, mem_kerK3_iff, matE74, out, e7v, e4v, Matrix.vecMulVec_apply,
      Pi.single_apply]

/-- Coefficients expressing an arbitrary element of `K₃` in the 23-element
rank-one family `K3Basis`. -/
noncomputable def K3Coeff (M : Mat74 K) : Fin 23 → K :=
  ![M 0 1,
    M 0 2,
    M 0 3,
    M 1 1,
    M 1 2,
    M 1 3,
    M 2 1 - M 2 0,
    M 2 2,
    M 2 3,
    M 3 1 - M 3 0,
    M 3 2,
    M 3 3,
    M 4 0,
    M 4 1 - M 4 2,
    M 5 0 + M 2 0,
    M 5 2,
    M 5 3,
    M 6 0 + M 3 0,
    M 6 2 + M 4 2,
    M 6 3,
    M 2 0,
    M 3 0,
    M 4 2]

lemma sum_K3Coeff_smul_K3Basis (M : Mat74 K) (hM : M ∈ kerK3 (K := K)) :
    ∑ k : Fin 23, K3Coeff M k • K3Basis (K := K) k = M := by
  rcases (mem_kerK3_iff M).mp hM with ⟨h00, h10, h20, h30, h43⟩
  have h51 : M 5 1 = - M 2 0 := eq_neg_of_add_eq_zero_right h20
  have h61 : M 6 1 = - (M 3 0 + M 4 2) := eq_neg_of_add_eq_zero_right h30
  funext i j
  fin_cases i <;> fin_cases j <;>
    simp [Fin.sum_univ_succ, K3Coeff, K3Basis, matE74, out, e7v, e4v,
      Matrix.vecMulVec_apply, h00, h10, h43, h51, h61,
      sub_eq_add_neg, add_comm, add_left_comm, add_assoc]

/-- Lemma `lem:rank-one-bases` for `K₃`: `K₃` is spanned by the 23 listed
rank-one matrices over every field. -/
theorem rank_one_bases_K3 :
    (∀ k : Fin 23, K3Basis (K := K) k ∈ kerK3 (K := K) ∧
      Matrix.rank (K3Basis (K := K) k) = 1) ∧
    Submodule.span K (Set.range (K3Basis (K := K))) = kerK3 (K := K) := by
  constructor
  · intro k
    exact ⟨K3Basis_mem_kerK3 k, rank_K3Basis k⟩
  · apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨k, rfl⟩
      exact K3Basis_mem_kerK3 k
    · intro M hM
      have hsum := sum_K3Coeff_smul_K3Basis (K := K) M hM
      rw [← hsum]
      exact Submodule.sum_mem _ fun k _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)

/-- The 23 basis matrices are linearly independent over every field. -/
lemma K3Basis_linearIndependent :
    LinearIndependent K (K3Basis (K := K)) := by
  rw [linearIndependent_iff_card_eq_finrank_span]
  change Fintype.card (Fin 23) =
    Module.finrank K ↥(Submodule.span K (Set.range (K3Basis (K := K))))
  rw [rank_one_bases_K3.2, finrank_kerK3]
  simp

/-! ## Right-factor lines and the outside-line span -/

/-- Proportionality of right factors in `K^4`. -/
def PropLine4 (w t : Fin 4 → K) : Prop := ∃ c : K, w = c • t

lemma propLine4_trans {w t v0 : Fin 4 → K} (hwv : PropLine4 w v0)
    (hvt : PropLine4 v0 t) : PropLine4 w t := by
  rcases hwv with ⟨a, rfl⟩
  rcases hvt with ⟨b, rfl⟩
  exact ⟨a * b, by rw [smul_smul]⟩

lemma not_propLine4_of_prop_v0 {w t v0 : Fin 4 → K}
    (hvt : PropLine4 v0 t) (hw : ¬ PropLine4 w t) : ¬ PropLine4 w v0 :=
  fun hwv => hw (propLine4_trans hwv hvt)

lemma not_propLine4_of_coord_ne {w t : Fin 4 → K} {i j : Fin 4}
    (h : w i * t j ≠ w j * t i) : ¬ PropLine4 w t := by
  rintro ⟨c, hc⟩
  have hi := congrFun hc i
  have hj := congrFun hc j
  simp only [Pi.smul_apply, smul_eq_mul] at hi hj
  rw [hi, hj] at h
  apply h
  calc c * t i * t j = c * (t i * t j) := by rw [mul_assoc]
    _ = c * (t j * t i) := by rw [mul_comm (t i) (t j)]
    _ = c * t j * t i := by rw [mul_assoc]

lemma propLine4_symm_of_ne_zero {w v : Fin 4 → K} (hw : w ≠ 0)
    (h : PropLine4 w v) : PropLine4 v w := by
  rcases h with ⟨c, rfl⟩
  have hc : c ≠ 0 := by
    intro hc
    apply hw
    rw [hc, zero_smul]
  refine ⟨c⁻¹, ?_⟩
  rw [smul_smul, inv_mul_cancel₀ hc, one_smul]

/-- Left factors of the 23 rank-one basis matrices of `K₃`. -/
noncomputable def leftVector : Fin 23 → Fin 7 → K :=
  ![e7v 0, e7v 0, e7v 0,
    e7v 1, e7v 1, e7v 1,
    e7v 2, e7v 2, e7v 2,
    e7v 3, e7v 3, e7v 3,
    e7v 4, e7v 4,
    e7v 5, e7v 5, e7v 5,
    e7v 6, e7v 6, e7v 6,
    e7v 2 - e7v 5, e7v 3 - e7v 6, e7v 4 - e7v 6]

/-- Right factors of the 23 rank-one basis matrices of `K₃`. -/
noncomputable def rightVector : Fin 23 → Fin 4 → K :=
  ![e4v 1, e4v 2, e4v 3,
    e4v 1, e4v 2, e4v 3,
    e4v 1, e4v 2, e4v 3,
    e4v 1, e4v 2, e4v 3,
    e4v 0, e4v 1,
    e4v 0, e4v 2, e4v 3,
    e4v 0, e4v 2, e4v 3,
    e4v 0 + e4v 1, e4v 0 + e4v 1, e4v 1 + e4v 2]

/-- The six right-factor lines in the rank-one basis of `K₃`. -/
noncomputable def lineRep : Fin 6 → Fin 4 → K :=
  ![e4v 0, e4v 1, e4v 2, e4v 3, e4v 0 + e4v 1, e4v 1 + e4v 2]

/-- Index of the right-factor line of each `K₃Basis` vector in `lineRep`. -/
noncomputable def rightIndex : Fin 23 → Fin 6 :=
  ![1, 2, 3, 1, 2, 3, 1, 2, 3, 1, 2, 3, 0, 1, 0, 2, 3, 0, 2, 3, 4, 4, 5]

lemma K3Basis_eq_outer (k : Fin 23) :
    K3Basis (K := K) k = out (leftVector (K := K) k) (rightVector (K := K) k) := by
  fin_cases k <;>
    simp [K3Basis, leftVector, rightVector, out, matE74_eq_out]

lemma leftVector_ne_zero (k : Fin 23) : leftVector (K := K) k ≠ 0 := by
  have hrank : Matrix.rank (out (leftVector (K := K) k) (rightVector (K := K) k)) = 1 := by
    rw [← K3Basis_eq_outer]
    exact rank_K3Basis k
  exact (rank_out_eq_one_iff _ _).mp hrank |>.1

lemma rightVector_ne_zero (k : Fin 23) : rightVector (K := K) k ≠ 0 := by
  have hrank : Matrix.rank (out (leftVector (K := K) k) (rightVector (K := K) k)) = 1 := by
    rw [← K3Basis_eq_outer]
    exact rank_K3Basis k
  exact (rank_out_eq_one_iff _ _).mp hrank |>.2

lemma rightVector_eq_lineRep (k : Fin 23) :
    rightVector (K := K) k = lineRep (K := K) (rightIndex k) := by
  fin_cases k <;> simp [rightVector, rightIndex, lineRep, e4v]

lemma lineRep_ne_zero (r : Fin 6) : lineRep (K := K) r ≠ 0 := by
  intro h
  fin_cases r
  · have := congrFun h 0; simp [lineRep, e4v] at this
  · have := congrFun h 1; simp [lineRep, e4v] at this
  · have := congrFun h 2; simp [lineRep, e4v] at this
  · have := congrFun h 3; simp [lineRep, e4v] at this
  · have := congrFun h 0; simp [lineRep, e4v] at this
  · have := congrFun h 1; simp [lineRep, e4v] at this

lemma lineRep_not_prop {r s : Fin 6} (h : r ≠ s) :
    ¬ PropLine4 (lineRep (K := K) r) (lineRep (K := K) s) := by
  fin_cases r <;> fin_cases s
  all_goals try exact (h rfl).elim
  all_goals
    first
    | (apply not_propLine4_of_coord_ne (i := 0) (j := 1);
        norm_num [lineRep, e4v]; done)
    | (apply not_propLine4_of_coord_ne (i := 0) (j := 2);
        norm_num [lineRep, e4v]; done)
    | (apply not_propLine4_of_coord_ne (i := 0) (j := 3);
        norm_num [lineRep, e4v]; done)
    | (apply not_propLine4_of_coord_ne (i := 1) (j := 2);
        norm_num [lineRep, e4v]; done)
    | (apply not_propLine4_of_coord_ne (i := 1) (j := 3);
        norm_num [lineRep, e4v]; done)
    | (apply not_propLine4_of_coord_ne (i := 2) (j := 3);
        norm_num [lineRep, e4v]; done)

lemma rightVector_not_prop_lineRep_of_ne {k : Fin 23} {r : Fin 6}
    (h : rightIndex k ≠ r) :
    ¬ PropLine4 (rightVector (K := K) k) (lineRep (K := K) r) := by
  rw [rightVector_eq_lineRep]
  exact lineRep_not_prop h

/-- Rank-one matrices in `K₃` whose right factor is not proportional to `v0`. -/
def RightFactorNotProp (v0 : Fin 4 → K) (M : Mat74 K) : Prop :=
  ∃ u : Fin 7 → K, ∃ v : Fin 4 → K,
    M = out u v ∧ u ≠ 0 ∧ v ≠ 0 ∧ ¬ PropLine4 v v0

/-- The set of rank-one matrices in `K₃` with right factor outside the line
`K v0`. -/
def rankOneOutsideK3 (v0 : Fin 4 → K) : Set (Mat74 K) :=
  {M | M ∈ kerK3 (K := K) ∧ RightFactorNotProp (K := K) v0 M}

/-- The span of rank-one matrices of `K₃` whose right factor is not
proportional to `v0`. -/
noncomputable def outsideSpanK3 (v0 : Fin 4 → K) : Submodule K (Mat74 K) :=
  Submodule.span K (rankOneOutsideK3 (K := K) v0)

lemma K3Basis_mem_rankOneOutside_of_not_prop (v0 : Fin 4 → K) (k : Fin 23)
    (h : ¬ PropLine4 (rightVector (K := K) k) v0) :
    K3Basis (K := K) k ∈ rankOneOutsideK3 (K := K) v0 := by
  refine ⟨K3Basis_mem_kerK3 k, ?_⟩
  refine ⟨leftVector (K := K) k, rightVector (K := K) k,
    K3Basis_eq_outer k, leftVector_ne_zero k, rightVector_ne_zero k, h⟩

lemma out_mem_rankOneOutside {v0 : Fin 4 → K} {u : Fin 7 → K} {v : Fin 4 → K}
    (hK : out u v ∈ kerK3 (K := K)) (hu : u ≠ 0) (hv : v ≠ 0)
    (hnot : ¬ PropLine4 v v0) :
    out u v ∈ rankOneOutsideK3 (K := K) v0 :=
  ⟨hK, ⟨u, v, rfl, hu, hv, hnot⟩⟩

lemma K3Basis_mem_outsideSpan_of_lineRep {v0 : Fin 4 → K} {r : Fin 6}
    (hv0 : PropLine4 v0 (lineRep (K := K) r)) (k : Fin 23)
    (hk : rightIndex k ≠ r) :
    K3Basis (K := K) k ∈ outsideSpanK3 (K := K) v0 := by
  apply Submodule.subset_span
  apply K3Basis_mem_rankOneOutside_of_not_prop
  exact not_propLine4_of_prop_v0 hv0 (rightVector_not_prop_lineRep_of_ne hk)

/-- If all but at most one of the 23 rank-one basis matrices lie in the
outside span, its dimension is at least `22`. -/
lemma finrank_outside_ge_of_subset (v0 : Fin 4 → K) (s : Finset (Fin 23))
    (hs : 22 ≤ s.card)
    (h : ∀ k ∈ s, K3Basis (K := K) k ∈ outsideSpanK3 (K := K) v0) :
    22 ≤ Module.finrank K (outsideSpanK3 (K := K) v0) := by
  let f : ↥s → Fin 23 := fun x => x.1
  have hf : Function.Injective f := by intro a b hab; exact Subtype.ext hab
  let b : ↥s → Mat74 K := (K3Basis (K := K)) ∘ f
  have hb : LinearIndependent K b :=
    (K3Basis_linearIndependent (K := K)).comp f hf
  have hspan_le : Submodule.span K (Set.range b) ≤ outsideSpanK3 (K := K) v0 := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x, rfl⟩
    change K3Basis (K := K) x.1 ∈ outsideSpanK3 (K := K) v0
    exact h x.1 x.2
  have hdim := Submodule.finrank_mono hspan_le
  rw [finrank_span_eq_card hb] at hdim
  have hcard : Fintype.card ↥s = s.card := Fintype.card_coe s
  rw [hcard] at hdim
  omega

lemma finrank_outside_ge_22_of_all_except (v0 : Fin 4 → K) (e : Fin 23)
    (h : ∀ k : Fin 23, k ≠ e → K3Basis (K := K) k ∈ outsideSpanK3 (K := K) v0) :
    22 ≤ Module.finrank K (outsideSpanK3 (K := K) v0) := by
  apply finrank_outside_ge_of_subset v0 (Finset.univ.erase e)
  · rw [Finset.card_erase_of_mem (Finset.mem_univ e)]
    norm_num
  · intro k hk
    rcases Finset.mem_erase.mp hk with ⟨hne, _⟩
    exact h k hne


/-! ## Auxiliary rank-one matrices covering the six right-factor lines -/

noncomputable def ex41 : Mat74 K := out (e7v 4) (e4v 0 + e4v 1)
noncomputable def ex51 : Mat74 K := out (e7v 5) (e4v 0 + e4v 2)
noncomputable def ex61 : Mat74 K := out (e7v 6) (e4v 0 + e4v 2)
noncomputable def ex01_2 : Mat74 K := out (e7v 0) (e4v 1 + e4v 2)
noncomputable def ex11_2 : Mat74 K := out (e7v 1) (e4v 1 + e4v 2)
noncomputable def ex21_2 : Mat74 K := out (e7v 2) (e4v 1 + e4v 2)
noncomputable def ex01_3 : Mat74 K := out (e7v 0) (e4v 1 + e4v 3)
noncomputable def ex11_3 : Mat74 K := out (e7v 1) (e4v 1 + e4v 3)
noncomputable def ex21_3 : Mat74 K := out (e7v 2) (e4v 1 + e4v 3)
noncomputable def ex51_3 : Mat74 K := out (e7v 5) (e4v 0 + e4v 3)
noncomputable def ex61_3 : Mat74 K := out (e7v 6) (e4v 0 + e4v 3)
noncomputable def exS : Mat74 K := out (e7v 2 - e7v 5) (e4v 0 + e4v 1 + e4v 2)

lemma ex41_eq : ex41 (K := K) = K3Basis 12 + K3Basis 13 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [ex41, K3Basis, matE74, out, e7v, e4v, Matrix.vecMulVec_apply, Pi.single_apply]

lemma ex51_eq : ex51 (K := K) = K3Basis 14 + K3Basis 15 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [ex51, K3Basis, matE74, out, e7v, e4v, Matrix.vecMulVec_apply, Pi.single_apply]

lemma ex61_eq : ex61 (K := K) = K3Basis 17 + K3Basis 18 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [ex61, K3Basis, matE74, out, e7v, e4v, Matrix.vecMulVec_apply, Pi.single_apply]

lemma ex01_2_eq : ex01_2 (K := K) = K3Basis 0 + K3Basis 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [ex01_2, K3Basis, matE74, out, e7v, e4v, Matrix.vecMulVec_apply, Pi.single_apply]

lemma ex11_2_eq : ex11_2 (K := K) = K3Basis 3 + K3Basis 4 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [ex11_2, K3Basis, matE74, out, e7v, e4v, Matrix.vecMulVec_apply, Pi.single_apply]

lemma ex21_2_eq : ex21_2 (K := K) = K3Basis 6 + K3Basis 7 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [ex21_2, K3Basis, matE74, out, e7v, e4v, Matrix.vecMulVec_apply, Pi.single_apply]

lemma ex01_3_eq : ex01_3 (K := K) = K3Basis 0 + K3Basis 2 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [ex01_3, K3Basis, matE74, out, e7v, e4v, Matrix.vecMulVec_apply, Pi.single_apply]

lemma ex11_3_eq : ex11_3 (K := K) = K3Basis 3 + K3Basis 5 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [ex11_3, K3Basis, matE74, out, e7v, e4v, Matrix.vecMulVec_apply, Pi.single_apply]

lemma ex21_3_eq : ex21_3 (K := K) = K3Basis 6 + K3Basis 8 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [ex21_3, K3Basis, matE74, out, e7v, e4v, Matrix.vecMulVec_apply, Pi.single_apply]

lemma ex51_3_eq : ex51_3 (K := K) = K3Basis 14 + K3Basis 16 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [ex51_3, K3Basis, matE74, out, e7v, e4v, Matrix.vecMulVec_apply, Pi.single_apply]

lemma ex61_3_eq : ex61_3 (K := K) = K3Basis 17 + K3Basis 19 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [ex61_3, K3Basis, matE74, out, e7v, e4v, Matrix.vecMulVec_apply, Pi.single_apply]

lemma exS_eq : exS (K := K) = K3Basis 20 + K3Basis 7 - K3Basis 15 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [exS, K3Basis, matE74, out, e7v, e4v, Matrix.vecMulVec_apply, Pi.single_apply]

lemma e4v_add_ne_zero_of_ne {i j : Fin 4} (h : i ≠ j) :
    e4v (K := K) i + e4v j ≠ 0 := by
  intro hz
  have := congrFun hz i
  simp [e4v, h] at this

lemma e4v_two_add_ne_zero (i j : Fin 4) (hij : i ≠ j) :
    e4v (K := K) i + e4v j ≠ 0 :=
  e4v_add_ne_zero_of_ne hij

lemma e4v_triple_ne_zero : e4v (K := K) 0 + e4v 1 + e4v 2 ≠ 0 := by
  intro hz
  have := congrFun hz 0
  simp [e4v] at this

lemma e7v_sub_ne_zero {i j : Fin 7} (h : i ≠ j) :
    e7v (K := K) i - e7v j ≠ 0 := by
  intro hz
  have := congrFun hz i
  simp [e7v, h] at this

lemma ex41_mem_ker : ex41 (K := K) ∈ kerK3 (K := K) := by
  rw [ex41_eq]
  exact (kerK3 (K := K)).add_mem (K3Basis_mem_kerK3 12) (K3Basis_mem_kerK3 13)

lemma ex51_mem_ker : ex51 (K := K) ∈ kerK3 (K := K) := by
  rw [ex51_eq]
  exact (kerK3 (K := K)).add_mem (K3Basis_mem_kerK3 14) (K3Basis_mem_kerK3 15)

lemma ex61_mem_ker : ex61 (K := K) ∈ kerK3 (K := K) := by
  rw [ex61_eq]
  exact (kerK3 (K := K)).add_mem (K3Basis_mem_kerK3 17) (K3Basis_mem_kerK3 18)

lemma ex01_2_mem_ker : ex01_2 (K := K) ∈ kerK3 (K := K) := by
  rw [ex01_2_eq]
  exact (kerK3 (K := K)).add_mem (K3Basis_mem_kerK3 0) (K3Basis_mem_kerK3 1)

lemma ex11_2_mem_ker : ex11_2 (K := K) ∈ kerK3 (K := K) := by
  rw [ex11_2_eq]
  exact (kerK3 (K := K)).add_mem (K3Basis_mem_kerK3 3) (K3Basis_mem_kerK3 4)

lemma ex21_2_mem_ker : ex21_2 (K := K) ∈ kerK3 (K := K) := by
  rw [ex21_2_eq]
  exact (kerK3 (K := K)).add_mem (K3Basis_mem_kerK3 6) (K3Basis_mem_kerK3 7)

lemma ex01_3_mem_ker : ex01_3 (K := K) ∈ kerK3 (K := K) := by
  rw [ex01_3_eq]
  exact (kerK3 (K := K)).add_mem (K3Basis_mem_kerK3 0) (K3Basis_mem_kerK3 2)

lemma ex11_3_mem_ker : ex11_3 (K := K) ∈ kerK3 (K := K) := by
  rw [ex11_3_eq]
  exact (kerK3 (K := K)).add_mem (K3Basis_mem_kerK3 3) (K3Basis_mem_kerK3 5)

lemma ex21_3_mem_ker : ex21_3 (K := K) ∈ kerK3 (K := K) := by
  rw [ex21_3_eq]
  exact (kerK3 (K := K)).add_mem (K3Basis_mem_kerK3 6) (K3Basis_mem_kerK3 8)

lemma ex51_3_mem_ker : ex51_3 (K := K) ∈ kerK3 (K := K) := by
  rw [ex51_3_eq]
  exact (kerK3 (K := K)).add_mem (K3Basis_mem_kerK3 14) (K3Basis_mem_kerK3 16)

lemma ex61_3_mem_ker : ex61_3 (K := K) ∈ kerK3 (K := K) := by
  rw [ex61_3_eq]
  exact (kerK3 (K := K)).add_mem (K3Basis_mem_kerK3 17) (K3Basis_mem_kerK3 19)

lemma exS_mem_ker : exS (K := K) ∈ kerK3 (K := K) := by
  rw [exS_eq]
  exact (kerK3 (K := K)).sub_mem
    ((kerK3 (K := K)).add_mem (K3Basis_mem_kerK3 20) (K3Basis_mem_kerK3 7))
    (K3Basis_mem_kerK3 15)

lemma ex41_mem_rankOneOutside (v0 : Fin 4 → K)
    (hnot : ¬ PropLine4 (e4v (K := K) 0 + e4v 1) v0) :
    ex41 (K := K) ∈ rankOneOutsideK3 (K := K) v0 :=
  out_mem_rankOneOutside ex41_mem_ker (e7v_ne_zero 4)
    (e4v_add_ne_zero_of_ne (by decide)) hnot

lemma ex51_mem_rankOneOutside (v0 : Fin 4 → K)
    (hnot : ¬ PropLine4 (e4v (K := K) 0 + e4v 2) v0) :
    ex51 (K := K) ∈ rankOneOutsideK3 (K := K) v0 :=
  out_mem_rankOneOutside ex51_mem_ker (e7v_ne_zero 5)
    (e4v_add_ne_zero_of_ne (by decide)) hnot

lemma ex61_mem_rankOneOutside (v0 : Fin 4 → K)
    (hnot : ¬ PropLine4 (e4v (K := K) 0 + e4v 2) v0) :
    ex61 (K := K) ∈ rankOneOutsideK3 (K := K) v0 :=
  out_mem_rankOneOutside ex61_mem_ker (e7v_ne_zero 6)
    (e4v_add_ne_zero_of_ne (by decide)) hnot

lemma ex01_2_mem_rankOneOutside (v0 : Fin 4 → K)
    (hnot : ¬ PropLine4 (e4v (K := K) 1 + e4v 2) v0) :
    ex01_2 (K := K) ∈ rankOneOutsideK3 (K := K) v0 :=
  out_mem_rankOneOutside ex01_2_mem_ker (e7v_ne_zero 0)
    (e4v_add_ne_zero_of_ne (by decide)) hnot

lemma ex11_2_mem_rankOneOutside (v0 : Fin 4 → K)
    (hnot : ¬ PropLine4 (e4v (K := K) 1 + e4v 2) v0) :
    ex11_2 (K := K) ∈ rankOneOutsideK3 (K := K) v0 :=
  out_mem_rankOneOutside ex11_2_mem_ker (e7v_ne_zero 1)
    (e4v_add_ne_zero_of_ne (by decide)) hnot

lemma ex21_2_mem_rankOneOutside (v0 : Fin 4 → K)
    (hnot : ¬ PropLine4 (e4v (K := K) 1 + e4v 2) v0) :
    ex21_2 (K := K) ∈ rankOneOutsideK3 (K := K) v0 :=
  out_mem_rankOneOutside ex21_2_mem_ker (e7v_ne_zero 2)
    (e4v_add_ne_zero_of_ne (by decide)) hnot

lemma ex01_3_mem_rankOneOutside (v0 : Fin 4 → K)
    (hnot : ¬ PropLine4 (e4v (K := K) 1 + e4v 3) v0) :
    ex01_3 (K := K) ∈ rankOneOutsideK3 (K := K) v0 :=
  out_mem_rankOneOutside ex01_3_mem_ker (e7v_ne_zero 0)
    (e4v_add_ne_zero_of_ne (by decide)) hnot

lemma ex11_3_mem_rankOneOutside (v0 : Fin 4 → K)
    (hnot : ¬ PropLine4 (e4v (K := K) 1 + e4v 3) v0) :
    ex11_3 (K := K) ∈ rankOneOutsideK3 (K := K) v0 :=
  out_mem_rankOneOutside ex11_3_mem_ker (e7v_ne_zero 1)
    (e4v_add_ne_zero_of_ne (by decide)) hnot

lemma ex21_3_mem_rankOneOutside (v0 : Fin 4 → K)
    (hnot : ¬ PropLine4 (e4v (K := K) 1 + e4v 3) v0) :
    ex21_3 (K := K) ∈ rankOneOutsideK3 (K := K) v0 :=
  out_mem_rankOneOutside ex21_3_mem_ker (e7v_ne_zero 2)
    (e4v_add_ne_zero_of_ne (by decide)) hnot

lemma ex51_3_mem_rankOneOutside (v0 : Fin 4 → K)
    (hnot : ¬ PropLine4 (e4v (K := K) 0 + e4v 3) v0) :
    ex51_3 (K := K) ∈ rankOneOutsideK3 (K := K) v0 :=
  out_mem_rankOneOutside ex51_3_mem_ker (e7v_ne_zero 5)
    (e4v_add_ne_zero_of_ne (by decide)) hnot

lemma ex61_3_mem_rankOneOutside (v0 : Fin 4 → K)
    (hnot : ¬ PropLine4 (e4v (K := K) 0 + e4v 3) v0) :
    ex61_3 (K := K) ∈ rankOneOutsideK3 (K := K) v0 :=
  out_mem_rankOneOutside ex61_3_mem_ker (e7v_ne_zero 6)
    (e4v_add_ne_zero_of_ne (by decide)) hnot

lemma exS_mem_rankOneOutside (v0 : Fin 4 → K)
    (hnot : ¬ PropLine4 (e4v (K := K) 0 + e4v 1 + e4v 2) v0) :
    exS (K := K) ∈ rankOneOutsideK3 (K := K) v0 :=
  out_mem_rankOneOutside exS_mem_ker (e7v_sub_ne_zero (by decide))
    e4v_triple_ne_zero hnot

lemma not_prop_e02_lineRep (t : Fin 6) :
    ¬ PropLine4 (e4v (K := K) 0 + e4v 2) (lineRep (K := K) t) := by
  fin_cases t
  all_goals
    first
    | (apply not_propLine4_of_coord_ne (i := 0) (j := 1);
        norm_num [lineRep, e4v]; done)
    | (apply not_propLine4_of_coord_ne (i := 0) (j := 2);
        norm_num [lineRep, e4v]; done)
    | (apply not_propLine4_of_coord_ne (i := 0) (j := 3);
        norm_num [lineRep, e4v]; done)

lemma not_prop_e03_lineRep (t : Fin 6) :
    ¬ PropLine4 (e4v (K := K) 0 + e4v 3) (lineRep (K := K) t) := by
  fin_cases t
  all_goals
    first
    | (apply not_propLine4_of_coord_ne (i := 0) (j := 1);
        norm_num [lineRep, e4v]; done)
    | (apply not_propLine4_of_coord_ne (i := 0) (j := 2);
        norm_num [lineRep, e4v]; done)
    | (apply not_propLine4_of_coord_ne (i := 0) (j := 3);
        norm_num [lineRep, e4v]; done)

lemma not_prop_e13_lineRep (t : Fin 6) :
    ¬ PropLine4 (e4v (K := K) 1 + e4v 3) (lineRep (K := K) t) := by
  fin_cases t
  all_goals
    first
    | (apply not_propLine4_of_coord_ne (i := 0) (j := 1);
        norm_num [lineRep, e4v]; done)
    | (apply not_propLine4_of_coord_ne (i := 1) (j := 2);
        norm_num [lineRep, e4v]; done)
    | (apply not_propLine4_of_coord_ne (i := 1) (j := 3);
        norm_num [lineRep, e4v]; done)

lemma not_prop_e012_lineRep4 :
    ¬ PropLine4 (e4v (K := K) 0 + e4v 1 + e4v 2) (lineRep (K := K) 4) := by
  apply not_propLine4_of_coord_ne (i := 2) (j := 0)
  norm_num [lineRep, e4v]

/-- Lemma `lem:outside-line` for `K₃`: for every projective line in `K⁴`,
the rank-one matrices of `K₃` whose right factor avoids that line span a
subspace of dimension at least `22 = dim K₃ - 1`. -/
theorem outside_line_K3 (v0 : Fin 4 → K) (hv0 : v0 ≠ 0) :
    22 ≤ Module.finrank K (outsideSpanK3 (K := K) v0) := by
  by_cases h0 : PropLine4 v0 (lineRep (K := K) 0)
  · -- excluded line `e₀`
    let W := outsideSpanK3 (K := K) v0
    have hB : ∀ k : Fin 23, rightIndex k ≠ 0 →
        K3Basis (K := K) k ∈ W :=
      fun k hk => K3Basis_mem_outsideSpan_of_lineRep h0 k hk
    have hnot41 : ¬ PropLine4 (e4v (K := K) 0 + e4v 1) v0 := by
      have h := not_propLine4_of_prop_v0 h0
        (lineRep_not_prop (K := K) (r := 4) (s := 0) (by decide))
      simpa [lineRep] using h
    have hnot02 : ¬ PropLine4 (e4v (K := K) 0 + e4v 2) v0 :=
      not_propLine4_of_prop_v0 h0 (not_prop_e02_lineRep 0)
    have h41 : ex41 (K := K) ∈ W :=
      Submodule.subset_span (ex41_mem_rankOneOutside v0 hnot41)
    have h51 : ex51 (K := K) ∈ W :=
      Submodule.subset_span (ex51_mem_rankOneOutside v0 hnot02)
    have h61 : ex61 (K := K) ∈ W :=
      Submodule.subset_span (ex61_mem_rankOneOutside v0 hnot02)
    have hB12 : K3Basis (K := K) 12 ∈ W := by
      have heq : K3Basis (K := K) 12 = ex41 (K := K) - K3Basis 13 := by
        rw [ex41_eq]; abel
      rw [heq]
      exact W.sub_mem h41 (hB 13 (by decide))
    have hB14 : K3Basis (K := K) 14 ∈ W := by
      have heq : K3Basis (K := K) 14 = ex51 (K := K) - K3Basis 15 := by
        rw [ex51_eq]; abel
      rw [heq]
      exact W.sub_mem h51 (hB 15 (by decide))
    have hB17 : K3Basis (K := K) 17 ∈ W := by
      have heq : K3Basis (K := K) 17 = ex61 (K := K) - K3Basis 18 := by
        rw [ex61_eq]; abel
      rw [heq]
      exact W.sub_mem h61 (hB 18 (by decide))
    have hAll : ∀ k : Fin 23, K3Basis (K := K) k ∈ W := by
      intro k
      fin_cases k
      all_goals first
        | (exact hB _ (by decide); done)
        | (exact hB12; done)
        | (exact hB14; done)
        | (exact hB17; done)
    have hK : kerK3 (K := K) ≤ W := by
      rw [← rank_one_bases_K3.2]
      apply Submodule.span_le.mpr
      rintro _ ⟨k, rfl⟩
      exact hAll k
    have hdim := Submodule.finrank_mono hK
    rw [finrank_kerK3] at hdim
    dsimp [W] at hdim ⊢
    omega
  · by_cases h1 : PropLine4 v0 (lineRep (K := K) 1)
    · -- excluded line `e₁`; recover all basis vectors except index `9`
      let W := outsideSpanK3 (K := K) v0
      have hB : ∀ k : Fin 23, rightIndex k ≠ 1 →
          K3Basis (K := K) k ∈ W :=
        fun k hk => K3Basis_mem_outsideSpan_of_lineRep h1 k hk
      have hnot41 : ¬ PropLine4 (e4v (K := K) 0 + e4v 1) v0 := by
        have h := not_propLine4_of_prop_v0 h1
          (lineRep_not_prop (K := K) (r := 4) (s := 1) (by decide))
        simpa [lineRep] using h
      have hnot12 : ¬ PropLine4 (e4v (K := K) 1 + e4v 2) v0 := by
        have h := not_propLine4_of_prop_v0 h1
          (lineRep_not_prop (K := K) (r := 5) (s := 1) (by decide))
        simpa [lineRep] using h
      have h41 : ex41 (K := K) ∈ W :=
        Submodule.subset_span (ex41_mem_rankOneOutside v0 hnot41)
      have h01 : ex01_2 (K := K) ∈ W :=
        Submodule.subset_span (ex01_2_mem_rankOneOutside v0 hnot12)
      have h11 : ex11_2 (K := K) ∈ W :=
        Submodule.subset_span (ex11_2_mem_rankOneOutside v0 hnot12)
      have h21 : ex21_2 (K := K) ∈ W :=
        Submodule.subset_span (ex21_2_mem_rankOneOutside v0 hnot12)
      have hB0 : K3Basis (K := K) 0 ∈ W := by
        have heq : K3Basis (K := K) 0 = ex01_2 (K := K) - K3Basis 1 := by
          rw [ex01_2_eq]; abel
        rw [heq]
        exact W.sub_mem h01 (hB 1 (by decide))
      have hB3 : K3Basis (K := K) 3 ∈ W := by
        have heq : K3Basis (K := K) 3 = ex11_2 (K := K) - K3Basis 4 := by
          rw [ex11_2_eq]; abel
        rw [heq]
        exact W.sub_mem h11 (hB 4 (by decide))
      have hB6 : K3Basis (K := K) 6 ∈ W := by
        have heq : K3Basis (K := K) 6 = ex21_2 (K := K) - K3Basis 7 := by
          rw [ex21_2_eq]; abel
        rw [heq]
        exact W.sub_mem h21 (hB 7 (by decide))
      have hB13 : K3Basis (K := K) 13 ∈ W := by
        have heq : K3Basis (K := K) 13 = ex41 (K := K) - K3Basis 12 := by
          rw [ex41_eq]; abel
        rw [heq]
        exact W.sub_mem h41 (hB 12 (by decide))
      apply finrank_outside_ge_22_of_all_except v0 9
      intro k hk
      fin_cases k
      all_goals first
        | (exact hB _ (by decide); done)
        | (exact (hk rfl).elim; done)
        | (exact hB0; done)
        | (exact hB3; done)
        | (exact hB6; done)
        | (exact hB13; done)
    · by_cases h2 : PropLine4 v0 (lineRep (K := K) 2)
      · -- excluded line `e₂`; recover all basis vectors except index `10`
        let W := outsideSpanK3 (K := K) v0
        have hB : ∀ k : Fin 23, rightIndex k ≠ 2 →
            K3Basis (K := K) k ∈ W :=
          fun k hk => K3Basis_mem_outsideSpan_of_lineRep h2 k hk
        have hnot12 : ¬ PropLine4 (e4v (K := K) 1 + e4v 2) v0 := by
          have h := not_propLine4_of_prop_v0 h2
            (lineRep_not_prop (K := K) (r := 5) (s := 2) (by decide))
          simpa [lineRep] using h
        have hnot02 : ¬ PropLine4 (e4v (K := K) 0 + e4v 2) v0 :=
          not_propLine4_of_prop_v0 h2 (not_prop_e02_lineRep 2)
        have h01 : ex01_2 (K := K) ∈ W :=
          Submodule.subset_span (ex01_2_mem_rankOneOutside v0 hnot12)
        have h11 : ex11_2 (K := K) ∈ W :=
          Submodule.subset_span (ex11_2_mem_rankOneOutside v0 hnot12)
        have h21 : ex21_2 (K := K) ∈ W :=
          Submodule.subset_span (ex21_2_mem_rankOneOutside v0 hnot12)
        have h51 : ex51 (K := K) ∈ W :=
          Submodule.subset_span (ex51_mem_rankOneOutside v0 hnot02)
        have h61 : ex61 (K := K) ∈ W :=
          Submodule.subset_span (ex61_mem_rankOneOutside v0 hnot02)
        have hB1 : K3Basis (K := K) 1 ∈ W := by
          have heq : K3Basis (K := K) 1 = ex01_2 (K := K) - K3Basis 0 := by
            rw [ex01_2_eq]; abel
          rw [heq]
          exact W.sub_mem h01 (hB 0 (by decide))
        have hB4 : K3Basis (K := K) 4 ∈ W := by
          have heq : K3Basis (K := K) 4 = ex11_2 (K := K) - K3Basis 3 := by
            rw [ex11_2_eq]; abel
          rw [heq]
          exact W.sub_mem h11 (hB 3 (by decide))
        have hB7 : K3Basis (K := K) 7 ∈ W := by
          have heq : K3Basis (K := K) 7 = ex21_2 (K := K) - K3Basis 6 := by
            rw [ex21_2_eq]; abel
          rw [heq]
          exact W.sub_mem h21 (hB 6 (by decide))
        have hB15 : K3Basis (K := K) 15 ∈ W := by
          have heq : K3Basis (K := K) 15 = ex51 (K := K) - K3Basis 14 := by
            rw [ex51_eq]; abel
          rw [heq]
          exact W.sub_mem h51 (hB 14 (by decide))
        have hB18 : K3Basis (K := K) 18 ∈ W := by
          have heq : K3Basis (K := K) 18 = ex61 (K := K) - K3Basis 17 := by
            rw [ex61_eq]; abel
          rw [heq]
          exact W.sub_mem h61 (hB 17 (by decide))
        apply finrank_outside_ge_22_of_all_except v0 10
        intro k hk
        fin_cases k
        all_goals first
          | (exact hB _ (by decide); done)
          | (exact (hk rfl).elim; done)
          | (exact hB1; done)
          | (exact hB4; done)
          | (exact hB7; done)
          | (exact hB15; done)
          | (exact hB18; done)
      · by_cases h3 : PropLine4 v0 (lineRep (K := K) 3)
        · -- excluded line `e₃`; recover all basis vectors except index `11`
          let W := outsideSpanK3 (K := K) v0
          have hB : ∀ k : Fin 23, rightIndex k ≠ 3 →
              K3Basis (K := K) k ∈ W :=
            fun k hk => K3Basis_mem_outsideSpan_of_lineRep h3 k hk
          have hnot13 : ¬ PropLine4 (e4v (K := K) 1 + e4v 3) v0 :=
            not_propLine4_of_prop_v0 h3 (not_prop_e13_lineRep 3)
          have hnot03 : ¬ PropLine4 (e4v (K := K) 0 + e4v 3) v0 :=
            not_propLine4_of_prop_v0 h3 (not_prop_e03_lineRep 3)
          have h01 : ex01_3 (K := K) ∈ W :=
            Submodule.subset_span (ex01_3_mem_rankOneOutside v0 hnot13)
          have h11 : ex11_3 (K := K) ∈ W :=
            Submodule.subset_span (ex11_3_mem_rankOneOutside v0 hnot13)
          have h21 : ex21_3 (K := K) ∈ W :=
            Submodule.subset_span (ex21_3_mem_rankOneOutside v0 hnot13)
          have h51 : ex51_3 (K := K) ∈ W :=
            Submodule.subset_span (ex51_3_mem_rankOneOutside v0 hnot03)
          have h61 : ex61_3 (K := K) ∈ W :=
            Submodule.subset_span (ex61_3_mem_rankOneOutside v0 hnot03)
          have hB2 : K3Basis (K := K) 2 ∈ W := by
            have heq : K3Basis (K := K) 2 = ex01_3 (K := K) - K3Basis 0 := by
              rw [ex01_3_eq]; abel
            rw [heq]
            exact W.sub_mem h01 (hB 0 (by decide))
          have hB5 : K3Basis (K := K) 5 ∈ W := by
            have heq : K3Basis (K := K) 5 = ex11_3 (K := K) - K3Basis 3 := by
              rw [ex11_3_eq]; abel
            rw [heq]
            exact W.sub_mem h11 (hB 3 (by decide))
          have hB8 : K3Basis (K := K) 8 ∈ W := by
            have heq : K3Basis (K := K) 8 = ex21_3 (K := K) - K3Basis 6 := by
              rw [ex21_3_eq]; abel
            rw [heq]
            exact W.sub_mem h21 (hB 6 (by decide))
          have hB16 : K3Basis (K := K) 16 ∈ W := by
            have heq : K3Basis (K := K) 16 = ex51_3 (K := K) - K3Basis 14 := by
              rw [ex51_3_eq]; abel
            rw [heq]
            exact W.sub_mem h51 (hB 14 (by decide))
          have hB19 : K3Basis (K := K) 19 ∈ W := by
            have heq : K3Basis (K := K) 19 = ex61_3 (K := K) - K3Basis 17 := by
              rw [ex61_3_eq]; abel
            rw [heq]
            exact W.sub_mem h61 (hB 17 (by decide))
          apply finrank_outside_ge_22_of_all_except v0 11
          intro k hk
          fin_cases k
          all_goals first
            | (exact hB _ (by decide); done)
            | (exact (hk rfl).elim; done)
            | (exact hB2; done)
            | (exact hB5; done)
            | (exact hB8; done)
            | (exact hB16; done)
            | (exact hB19; done)
        · by_cases h4 : PropLine4 v0 (lineRep (K := K) 4)
          · -- excluded line `e₀ + e₁`; recover `S₁`, leave out `S₂`
            let W := outsideSpanK3 (K := K) v0
            have hB : ∀ k : Fin 23, rightIndex k ≠ 4 →
                K3Basis (K := K) k ∈ W :=
              fun k hk => K3Basis_mem_outsideSpan_of_lineRep h4 k hk
            have hnotS : ¬ PropLine4 (e4v (K := K) 0 + e4v 1 + e4v 2) v0 :=
              not_propLine4_of_prop_v0 h4 not_prop_e012_lineRep4
            have hS : exS (K := K) ∈ W :=
              Submodule.subset_span (exS_mem_rankOneOutside v0 hnotS)
            have hB20 : K3Basis (K := K) 20 ∈ W := by
              have heq : K3Basis (K := K) 20 =
                  exS (K := K) - K3Basis 7 + K3Basis 15 := by
                rw [exS_eq]; abel
              rw [heq]
              exact W.add_mem (W.sub_mem hS (hB 7 (by decide))) (hB 15 (by decide))
            apply finrank_outside_ge_22_of_all_except v0 21
            intro k hk
            fin_cases k
            all_goals first
              | (exact hB _ (by decide); done)
              | (exact (hk rfl).elim; done)
              | (exact hB20; done)
          · by_cases h5 : PropLine4 v0 (lineRep (K := K) 5)
            · -- excluded line `e₁ + e₂`; all basis except `S₃` are allowed
              let W := outsideSpanK3 (K := K) v0
              have hB : ∀ k : Fin 23, rightIndex k ≠ 5 →
                  K3Basis (K := K) k ∈ W :=
                fun k hk => K3Basis_mem_outsideSpan_of_lineRep h5 k hk
              apply finrank_outside_ge_22_of_all_except v0 22
              intro k hk
              fin_cases k
              all_goals first
                | (exact hB _ (by decide); done)
                | (exact (hk rfl).elim; done)
            · -- no rank-one basis right-factor line equals `K v0`
              let W := outsideSpanK3 (K := K) v0
              have hbasis : ∀ k : Fin 23, K3Basis (K := K) k ∈ W := by
                intro k
                apply Submodule.subset_span
                apply K3Basis_mem_rankOneOutside_of_not_prop
                intro hp
                have hp' : PropLine4 (lineRep (K := K) (rightIndex k)) v0 := by
                  rw [← rightVector_eq_lineRep]
                  exact hp
                have hv : PropLine4 v0 (lineRep (K := K) (rightIndex k)) :=
                  propLine4_symm_of_ne_zero (lineRep_ne_zero _) hp'
                have hcases : ∀ r : Fin 6, rightIndex k = r → False := by
                  intro r hr
                  rw [hr] at hv
                  fin_cases r
                  · exact h0 hv
                  · exact h1 hv
                  · exact h2 hv
                  · exact h3 hv
                  · exact h4 hv
                  · exact h5 hv
                exact hcases (rightIndex k) rfl
              have hKle : kerK3 (K := K) ≤ W := by
                rw [← rank_one_bases_K3.2]
                apply Submodule.span_le.mpr
                rintro _ ⟨k, rfl⟩
                exact hbasis k
              have hdim := Submodule.finrank_mono hKle
              rw [finrank_kerK3] at hdim
              dsimp [W] at hdim ⊢
              omega

end K3Data
end ZpdAffineA3
