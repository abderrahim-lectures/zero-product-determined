import Research.Zpd.AffineRankK3Data
import Research.Zpd.AffineRankA4Statements

/-!
# Pair dichotomy for the `A₃` kernel block `K₃`

This file proves `ZpdPaperAudit.PairDichotomy 4 (paperK3 (K := K))` over an
arbitrary field `K` (the `K₃` half of `thm:pair-dichotomy`).
-/

open Matrix ZpdAffineA3 ZpdAffineA3.K3Data
open scoped BigOperators Matrix

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000

namespace ZpdA3Pair

variable {K : Type*} [Field K]

/-! ## The span `S_w` of rank-one matrices of `K₃` on which `w` is nonzero -/

/-- The span of all rank-one matrices `u vᵀ ∈ K₃` with `w ⬝ᵥ u ≠ 0`. -/
noncomputable def badSpan (w : Fin 7 → K) : Submodule K (Mat74 K) :=
  Submodule.span K
    {A : Mat74 K | A ∈ kerK3 ∧
      ∃ (u : Fin 7 → K) (v : Fin 4 → K), A = out u v ∧ w ⬝ᵥ u ≠ 0}

lemma badSpan_le_kerK3 (w : Fin 7 → K) : badSpan w ≤ kerK3 := by
  apply Submodule.span_le.mpr
  rintro A ⟨hA, -⟩
  exact hA

lemma out_mem_badSpan {w : Fin 7 → K} {u : Fin 7 → K} {v : Fin 4 → K}
    (hK : out u v ∈ kerK3) (hdot : w ⬝ᵥ u ≠ 0) :
    out u v ∈ badSpan w :=
  Submodule.subset_span ⟨hK, u, v, rfl, hdot⟩

/-! ## The subspace `U_v` of left factors of rank-one matrices with right factor `v` -/

/-- Linear map cutting out the equations `(2.6)` for `u ∈ U_v`. -/
noncomputable def Umap (v : Fin 4 → K) : (Fin 7 → K) →ₗ[K] (Fin 5 → K) where
  toFun u :=
    ![v 0 * u 0, v 0 * u 1, v 3 * u 4,
      v 0 * u 2 + v 1 * u 5, v 0 * u 3 + v 2 * u 4 + v 1 * u 6]
  map_add' u₁ u₂ := by
    funext i
    fin_cases i <;> simp <;> ring
  map_smul' a u := by
    funext i
    fin_cases i <;> simp <;> ring

/-- The subspace `U_v = {u : u vᵀ ∈ K₃}`. -/
noncomputable def Uv (v : Fin 4 → K) : Submodule K (Fin 7 → K) :=
  LinearMap.ker (Umap v)

lemma mem_Uv_iff (v : Fin 4 → K) (u : Fin 7 → K) :
    u ∈ Uv v ↔
      v 0 * u 0 = 0 ∧ v 0 * u 1 = 0 ∧ v 3 * u 4 = 0 ∧
        v 0 * u 2 + v 1 * u 5 = 0 ∧
        v 0 * u 3 + v 2 * u 4 + v 1 * u 6 = 0 := by
  rw [Uv, LinearMap.mem_ker]
  have hval : (Umap v) u =
      ![v 0 * u 0, v 0 * u 1, v 3 * u 4,
        v 0 * u 2 + v 1 * u 5, v 0 * u 3 + v 2 * u 4 + v 1 * u 6] := rfl
  rw [hval]
  constructor
  · intro h
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simpa using congrFun h 0
    · simpa using congrFun h 1
    · simpa using congrFun h 2
    · simpa using congrFun h 3
    · simpa using congrFun h 4
  · rintro ⟨h0, h1, h2, h3, h4⟩
    funext i
    fin_cases i <;> simp [h0, h1, h2, h3, h4]

lemma out_mem_kerK3_iff (u : Fin 7 → K) (v : Fin 4 → K) :
    out u v ∈ kerK3 ↔
      v 0 * u 0 = 0 ∧ v 0 * u 1 = 0 ∧ v 3 * u 4 = 0 ∧
        v 0 * u 2 + v 1 * u 5 = 0 ∧
        v 0 * u 3 + v 2 * u 4 + v 1 * u 6 = 0 := by
  rw [mem_kerK3_iff]
  constructor
  · rintro ⟨h00, h10, h20, h30, h43⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simpa only [out_apply, mul_comm] using h00
    · simpa only [out_apply, mul_comm] using h10
    · simpa only [out_apply, mul_comm] using h43
    · simpa only [out_apply, mul_comm] using h20
    · simpa only [out_apply, mul_comm] using h30
  · rintro ⟨h0, h1, h2, h3, h4⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simpa only [out_apply, mul_comm] using h0
    · simpa only [out_apply, mul_comm] using h1
    · simpa only [out_apply, mul_comm] using h3
    · simpa only [out_apply, mul_comm] using h4
    · simpa only [out_apply, mul_comm] using h2

lemma mem_Uv_iff_out_mem_kerK3 (v : Fin 4 → K) (u : Fin 7 → K) :
    u ∈ Uv v ↔ out u v ∈ kerK3 := by
  rw [mem_Uv_iff, out_mem_kerK3_iff]

/-- `w` is nonzero on `U_v`. -/
def goodAt (w : Fin 7 → K) (v : Fin 4 → K) : Prop :=
  ∃ u : Fin 7 → K, u ∈ Uv v ∧ w ⬝ᵥ u ≠ 0

lemma out_mem_badSpan_of_goodAt {w : Fin 7 → K} {v : Fin 4 → K}
    {u : Fin 7 → K} (hgood : goodAt w v) (hK : out u v ∈ kerK3) :
    out u v ∈ badSpan w := by
  obtain ⟨u₀, hu₀U, hu₀dot⟩ := hgood
  have hu₀K : out u₀ v ∈ kerK3 := (mem_Uv_iff_out_mem_kerK3 v u₀).mp hu₀U
  have hbad₀ : out u₀ v ∈ badSpan w := out_mem_badSpan hu₀K hu₀dot
  by_cases hdot : w ⬝ᵥ u ≠ 0
  · exact out_mem_badSpan hK hdot
  · have hdot0 : w ⬝ᵥ u = 0 := by
      by_contra h
      exact hdot h
    have huU : u ∈ Uv v := (mem_Uv_iff_out_mem_kerK3 v u).mpr hK
    have hsumU : u₀ + u ∈ Uv v := (Uv v).add_mem hu₀U huU
    have hsumdot : w ⬝ᵥ (u₀ + u) ≠ 0 := by
      have heq : w ⬝ᵥ (u₀ + u) = w ⬝ᵥ u₀ := by
        rw [dotProduct_add, hdot0, add_zero]
      rw [heq]
      exact hu₀dot
    have hKsum : out (u₀ + u) v ∈ kerK3 :=
      (mem_Uv_iff_out_mem_kerK3 v (u₀ + u)).mp hsumU
    have hbad₁ : out (u₀ + u) v ∈ badSpan w := out_mem_badSpan hKsum hsumdot
    have heq : out (u₀ + u) v - out u₀ v = out u v := by
      ext i j
      simp only [out_apply, Matrix.sub_apply, Pi.add_apply]
      ring
    rw [← heq]
    exact (badSpan w).sub_mem hbad₁ hbad₀

/-! ## Membership in the six basis-line subspaces -/

lemma mem_Uv_lineRep0 (u : Fin 7 → K) :
    u ∈ Uv (lineRep (K := K) 0) ↔ u 0 = 0 ∧ u 1 = 0 ∧ u 2 = 0 ∧ u 3 = 0 := by
  rw [mem_Uv_iff]
  simp [lineRep, e4v]

lemma mem_Uv_lineRep1 (u : Fin 7 → K) :
    u ∈ Uv (lineRep (K := K) 1) ↔ u 5 = 0 ∧ u 6 = 0 := by
  rw [mem_Uv_iff]
  simp [lineRep, e4v]

lemma mem_Uv_lineRep2 (u : Fin 7 → K) :
    u ∈ Uv (lineRep (K := K) 2) ↔ u 4 = 0 := by
  rw [mem_Uv_iff]
  simp [lineRep, e4v]

lemma mem_Uv_lineRep3 (u : Fin 7 → K) :
    u ∈ Uv (lineRep (K := K) 3) ↔ u 4 = 0 := by
  rw [mem_Uv_iff]
  simp [lineRep, e4v]

lemma mem_Uv_lineRep4 (u : Fin 7 → K) :
    u ∈ Uv (lineRep (K := K) 4) ↔
      u 0 = 0 ∧ u 1 = 0 ∧ u 2 + u 5 = 0 ∧ u 3 + u 6 = 0 := by
  rw [mem_Uv_iff]
  simp [lineRep, e4v]

lemma mem_Uv_lineRep5 (u : Fin 7 → K) :
    u ∈ Uv (lineRep (K := K) 5) ↔ u 5 = 0 ∧ u 4 + u 6 = 0 := by
  rw [mem_Uv_iff]
  simp [lineRep, e4v]

/-! ## Basis lines and the good-line criterion -/

/-- The line `r` of the rank-one basis of `K₃` is good for `w`. -/
def goodLine (w : Fin 7 → K) (r : Fin 6) : Prop :=
  goodAt w (lineRep r)

/-- A basis matrix whose right-factor line is good lies in `badSpan w`. -/
lemma K3Basis_mem_badSpan_of_goodLine {w : Fin 7 → K} {k : Fin 23}
    (hgood : goodAt w (lineRep (rightIndex k))) :
    K3Basis k ∈ badSpan w := by
  have heq : K3Basis k = out (leftVector (K := K) k) (lineRep (K := K) (rightIndex k)) := by
    rw [K3Basis_eq_outer (K := K) k, rightVector_eq_lineRep (K := K) k]
  have hK : out (leftVector (K := K) k) (lineRep (K := K) (rightIndex k)) ∈ kerK3 := by
    rw [← heq]
    exact K3Basis_mem_kerK3 k
  rw [heq]
  exact out_mem_badSpan_of_goodAt hgood hK

/-! ## Explicit good-line criteria for the six basis lines -/

lemma goodLine_0_iff (w : Fin 7 → K) :
    goodLine w 0 ↔ ¬ (w 4 = 0 ∧ w 5 = 0 ∧ w 6 = 0) := by
  unfold goodLine goodAt
  constructor
  · rintro ⟨u, hu, hdot⟩ hkill
    have hu' := (mem_Uv_lineRep0 (K := K) u).mp hu
    rcases hkill with ⟨hw4, hw5, hw6⟩
    have hz : w ⬝ᵥ u = 0 := by
      rw [dotProduct, Fin.sum_univ_seven]
      simp only [hu'.1, hu'.2.1, hu'.2.2.1, hu'.2.2.2, hw4, hw5, hw6,
        mul_zero, zero_mul, add_zero]
    exact hdot hz
  · intro hnot
    by_cases h4 : w 4 = 0
    · by_cases h5 : w 5 = 0
      · have h6 : w 6 ≠ 0 := by
          intro h6
          exact hnot ⟨h4, h5, h6⟩
        refine ⟨Pi.single 6 1, ?_, ?_⟩
        · rw [mem_Uv_lineRep0 (K := K)]
          simp [Pi.single_apply]
        · rw [dotProduct_single_one]
          exact h6
      · refine ⟨Pi.single 5 1, ?_, ?_⟩
        · rw [mem_Uv_lineRep0 (K := K)]
          simp [Pi.single_apply]
        · rw [dotProduct_single_one]
          exact h5
    · refine ⟨Pi.single 4 1, ?_, ?_⟩
      · rw [mem_Uv_lineRep0 (K := K)]
        simp [Pi.single_apply]
      · rw [dotProduct_single_one]
        exact h4

lemma goodLine_1_iff (w : Fin 7 → K) :
    goodLine w 1 ↔ ¬ (w 0 = 0 ∧ w 1 = 0 ∧ w 2 = 0 ∧ w 3 = 0 ∧ w 4 = 0) := by
  unfold goodLine goodAt
  constructor
  · rintro ⟨u, hu, hdot⟩ hkill
    have hu' := (mem_Uv_lineRep1 (K := K) u).mp hu
    rcases hkill with ⟨hw0, hw1, hw2, hw3, hw4⟩
    have hz : w ⬝ᵥ u = 0 := by
      rw [dotProduct, Fin.sum_univ_seven]
      simp only [hu'.1, hu'.2, hw0, hw1, hw2, hw3, hw4,
        mul_zero, zero_mul, add_zero]
    exact hdot hz
  · intro hnot
    by_cases h0 : w 0 = 0
    · by_cases h1 : w 1 = 0
      · by_cases h2 : w 2 = 0
        · by_cases h3 : w 3 = 0
          · have h4 : w 4 ≠ 0 := by
              intro h4
              exact hnot ⟨h0, h1, h2, h3, h4⟩
            refine ⟨Pi.single 4 1, ?_, ?_⟩
            · rw [mem_Uv_lineRep1 (K := K)]
              simp [Pi.single_apply]
            · rw [dotProduct_single_one]
              exact h4
          · refine ⟨Pi.single 3 1, ?_, ?_⟩
            · rw [mem_Uv_lineRep1 (K := K)]
              simp [Pi.single_apply]
            · rw [dotProduct_single_one]
              exact h3
        · refine ⟨Pi.single 2 1, ?_, ?_⟩
          · rw [mem_Uv_lineRep1 (K := K)]
            simp [Pi.single_apply]
          · rw [dotProduct_single_one]
            exact h2
      · refine ⟨Pi.single 1 1, ?_, ?_⟩
        · rw [mem_Uv_lineRep1 (K := K)]
          simp [Pi.single_apply]
        · rw [dotProduct_single_one]
          exact h1
    · refine ⟨Pi.single 0 1, ?_, ?_⟩
      · rw [mem_Uv_lineRep1 (K := K)]
        simp [Pi.single_apply]
      · rw [dotProduct_single_one]
        exact h0

lemma goodLine_2_iff (w : Fin 7 → K) :
    goodLine w 2 ↔
      ¬ (w 0 = 0 ∧ w 1 = 0 ∧ w 2 = 0 ∧ w 3 = 0 ∧ w 5 = 0 ∧ w 6 = 0) := by
  unfold goodLine goodAt
  constructor
  · rintro ⟨u, hu, hdot⟩ hkill
    have hu' := (mem_Uv_lineRep2 (K := K) u).mp hu
    rcases hkill with ⟨hw0, hw1, hw2, hw3, hw5, hw6⟩
    have hz : w ⬝ᵥ u = 0 := by
      rw [dotProduct, Fin.sum_univ_seven]
      simp only [hu', hw0, hw1, hw2, hw3, hw5, hw6, mul_zero, zero_mul, add_zero]
    exact hdot hz
  · intro hnot
    by_cases h0 : w 0 = 0
    · by_cases h1 : w 1 = 0
      · by_cases h2 : w 2 = 0
        · by_cases h3 : w 3 = 0
          · by_cases h5 : w 5 = 0
            · have h6 : w 6 ≠ 0 := by
                intro h6
                exact hnot ⟨h0, h1, h2, h3, h5, h6⟩
              refine ⟨Pi.single 6 1, ?_, ?_⟩
              · rw [mem_Uv_lineRep2 (K := K)]
                simp [Pi.single_apply]
              · rw [dotProduct_single_one]
                exact h6
            · refine ⟨Pi.single 5 1, ?_, ?_⟩
              · rw [mem_Uv_lineRep2 (K := K)]
                simp [Pi.single_apply]
              · rw [dotProduct_single_one]
                exact h5
          · refine ⟨Pi.single 3 1, ?_, ?_⟩
            · rw [mem_Uv_lineRep2 (K := K)]
              simp [Pi.single_apply]
            · rw [dotProduct_single_one]
              exact h3
        · refine ⟨Pi.single 2 1, ?_, ?_⟩
          · rw [mem_Uv_lineRep2 (K := K)]
            simp [Pi.single_apply]
          · rw [dotProduct_single_one]
            exact h2
      · refine ⟨Pi.single 1 1, ?_, ?_⟩
        · rw [mem_Uv_lineRep2 (K := K)]
          simp [Pi.single_apply]
        · rw [dotProduct_single_one]
          exact h1
    · refine ⟨Pi.single 0 1, ?_, ?_⟩
      · rw [mem_Uv_lineRep2 (K := K)]
        simp [Pi.single_apply]
      · rw [dotProduct_single_one]
        exact h0

lemma goodLine_3_iff (w : Fin 7 → K) :
    goodLine w 3 ↔
      ¬ (w 0 = 0 ∧ w 1 = 0 ∧ w 2 = 0 ∧ w 3 = 0 ∧ w 5 = 0 ∧ w 6 = 0) := by
  unfold goodLine goodAt
  constructor
  · rintro ⟨u, hu, hdot⟩ hkill
    have hu' := (mem_Uv_lineRep3 (K := K) u).mp hu
    rcases hkill with ⟨hw0, hw1, hw2, hw3, hw5, hw6⟩
    have hz : w ⬝ᵥ u = 0 := by
      rw [dotProduct, Fin.sum_univ_seven]
      simp only [hu', hw0, hw1, hw2, hw3, hw5, hw6, mul_zero, zero_mul, add_zero]
    exact hdot hz
  · intro hnot
    by_cases h0 : w 0 = 0
    · by_cases h1 : w 1 = 0
      · by_cases h2 : w 2 = 0
        · by_cases h3 : w 3 = 0
          · by_cases h5 : w 5 = 0
            · have h6 : w 6 ≠ 0 := by
                intro h6
                exact hnot ⟨h0, h1, h2, h3, h5, h6⟩
              refine ⟨Pi.single 6 1, ?_, ?_⟩
              · rw [mem_Uv_lineRep3 (K := K)]
                simp [Pi.single_apply]
              · rw [dotProduct_single_one]
                exact h6
            · refine ⟨Pi.single 5 1, ?_, ?_⟩
              · rw [mem_Uv_lineRep3 (K := K)]
                simp [Pi.single_apply]
              · rw [dotProduct_single_one]
                exact h5
          · refine ⟨Pi.single 3 1, ?_, ?_⟩
            · rw [mem_Uv_lineRep3 (K := K)]
              simp [Pi.single_apply]
            · rw [dotProduct_single_one]
              exact h3
        · refine ⟨Pi.single 2 1, ?_, ?_⟩
          · rw [mem_Uv_lineRep3 (K := K)]
            simp [Pi.single_apply]
          · rw [dotProduct_single_one]
            exact h2
      · refine ⟨Pi.single 1 1, ?_, ?_⟩
        · rw [mem_Uv_lineRep3 (K := K)]
          simp [Pi.single_apply]
        · rw [dotProduct_single_one]
          exact h1
    · refine ⟨Pi.single 0 1, ?_, ?_⟩
      · rw [mem_Uv_lineRep3 (K := K)]
        simp [Pi.single_apply]
      · rw [dotProduct_single_one]
        exact h0

lemma goodLine_4_iff (w : Fin 7 → K) :
    goodLine w 4 ↔ ¬ (w 4 = 0 ∧ w 5 = w 2 ∧ w 6 = w 3) := by
  unfold goodLine goodAt
  constructor
  · rintro ⟨u, hu, hdot⟩ hkill
    have hu' := (mem_Uv_lineRep4 (K := K) u).mp hu
    rcases hkill with ⟨hw4, hw5, hw6⟩
    rcases hu' with ⟨hu0, hu1, hu25, hu36⟩
    have h5 : u 5 = -u 2 := by linear_combination hu25
    have h6 : u 6 = -u 3 := by linear_combination hu36
    have hz : w ⬝ᵥ u = 0 := by
      rw [dotProduct, Fin.sum_univ_seven]
      simp only [hu0, hu1, h5, h6, hw4, hw5, hw6, mul_zero, mul_neg, zero_mul, zero_add, add_zero]
      ring
    exact hdot hz
  · intro hnot
    by_cases h4 : w 4 = 0
    · by_cases h52 : w 5 = w 2
      · have h63 : w 6 ≠ w 3 := by
          intro h63
          exact hnot ⟨h4, h52, h63⟩
        let u : Fin 7 → K := -Pi.single 3 1 + Pi.single 6 1
        refine ⟨u, ?_, ?_⟩
        · rw [mem_Uv_lineRep4 (K := K)]
          refine ⟨?_, ?_, ?_, ?_⟩
          · simp [u, Pi.single_apply]
          · simp [u, Pi.single_apply]
          · simp [u, Pi.single_apply]
          · simp [u, Pi.single_apply]
        · have hdotu : w ⬝ᵥ u = -w 3 + w 6 := by
            rw [dotProduct, Fin.sum_univ_seven]
            simp [u, Pi.single_apply, sub_eq_add_neg, add_comm, add_left_comm, add_assoc]
          rw [hdotu]
          intro hzero
          exact h63 (by linear_combination hzero)
      · let u : Fin 7 → K := -Pi.single 2 1 + Pi.single 5 1
        refine ⟨u, ?_, ?_⟩
        · rw [mem_Uv_lineRep4 (K := K)]
          refine ⟨?_, ?_, ?_, ?_⟩
          · simp [u, Pi.single_apply]
          · simp [u, Pi.single_apply]
          · simp [u, Pi.single_apply]
          · simp [u, Pi.single_apply]
        · have hdotu : w ⬝ᵥ u = -w 2 + w 5 := by
            rw [dotProduct, Fin.sum_univ_seven]
            simp [u, Pi.single_apply, sub_eq_add_neg, add_comm, add_left_comm, add_assoc]
          rw [hdotu]
          intro hzero
          exact h52 (by linear_combination hzero)
    · let u : Fin 7 → K := Pi.single 4 1
      refine ⟨u, ?_, ?_⟩
      · rw [mem_Uv_lineRep4 (K := K)]
        refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [u, Pi.single_apply]
      · rw [show w ⬝ᵥ u = w 4 by simp [u, dotProduct_single_one]]
        exact h4

lemma goodLine_5_iff (w : Fin 7 → K) :
    goodLine w 5 ↔
      ¬ (w 0 = 0 ∧ w 1 = 0 ∧ w 2 = 0 ∧ w 3 = 0 ∧ w 4 = w 6) := by
  unfold goodLine goodAt
  constructor
  · rintro ⟨u, hu, hdot⟩ hkill
    have hu' := (mem_Uv_lineRep5 (K := K) u).mp hu
    rcases hkill with ⟨hw0, hw1, hw2, hw3, hw46⟩
    rcases hu' with ⟨hu5, hu46⟩
    have h6 : u 6 = -u 4 := by linear_combination hu46
    have hz : w ⬝ᵥ u = 0 := by
      rw [dotProduct, Fin.sum_univ_seven]
      simp only [hu5, h6, hw0, hw1, hw2, hw3, hw46, mul_zero, mul_neg, zero_mul, zero_add, add_zero]
      ring
    exact hdot hz
  · intro hnot
    by_cases h0 : w 0 = 0
    · by_cases h1 : w 1 = 0
      · by_cases h2 : w 2 = 0
        · by_cases h3 : w 3 = 0
          · have h46 : w 4 ≠ w 6 := by
              intro h46
              exact hnot ⟨h0, h1, h2, h3, h46⟩
            let u : Fin 7 → K := Pi.single 4 1 - Pi.single 6 1
            refine ⟨u, ?_, ?_⟩
            · rw [mem_Uv_lineRep5 (K := K)]
              refine ⟨?_, ?_⟩
              · simp [u, Pi.single_apply]
              · simp [u, Pi.single_apply]
            · have hdotu : w ⬝ᵥ u = w 4 - w 6 := by
                rw [dotProduct, Fin.sum_univ_seven]
                simp [u, Pi.single_apply, sub_eq_add_neg, add_comm, add_left_comm, add_assoc]
              rw [hdotu]
              intro hzero
              exact h46 (sub_eq_zero.mp hzero)
          · refine ⟨Pi.single 3 1, ?_, ?_⟩
            · rw [mem_Uv_lineRep5 (K := K)]
              simp [Pi.single_apply]
            · rw [dotProduct_single_one]
              exact h3
        · refine ⟨Pi.single 2 1, ?_, ?_⟩
          · rw [mem_Uv_lineRep5 (K := K)]
            simp [Pi.single_apply]
          · rw [dotProduct_single_one]
            exact h2
      · refine ⟨Pi.single 1 1, ?_, ?_⟩
        · rw [mem_Uv_lineRep5 (K := K)]
          simp [Pi.single_apply]
        · rw [dotProduct_single_one]
          exact h1
    · refine ⟨Pi.single 0 1, ?_, ?_⟩
      · rw [mem_Uv_lineRep5 (K := K)]
        simp [Pi.single_apply]
      · rw [dotProduct_single_one]
        exact h0


/-! ## Auxiliary vectors for the three subcases -/

/-- `(1,-1,0,0)`. -/
noncomputable def vA : Fin 4 → K := e4v 0 - e4v 1
/-- `(1,-1,-1,0)`. -/
noncomputable def vB : Fin 4 → K := e4v 0 - e4v 1 - e4v 2
/-- `(0,1,-1,0)`. -/
noncomputable def vD : Fin 4 → K := e4v 1 - e4v 2
/-- `(1,0,-1,0)`. -/
noncomputable def vE : Fin 4 → K := e4v 0 - e4v 2

/-- `(0,1,1,0)`. -/
noncomputable def vG : Fin 4 → K := e4v 1 + e4v 2
/-- `(1,0,1,0)`. -/
noncomputable def vH : Fin 4 → K := e4v 0 + e4v 2

lemma mem_Uv_vA_e2e5 : (Pi.single (2 : Fin 7) (1 : K) + Pi.single 5 1) ∈ Uv (vA (K := K)) := by
  rw [mem_Uv_iff]
  simp [vA, e4v, Pi.single_apply]

lemma mem_Uv_vA_e3e6 : (Pi.single (3 : Fin 7) (1 : K) + Pi.single 6 1) ∈ Uv (vA (K := K)) := by
  rw [mem_Uv_iff]
  simp [vA, e4v, Pi.single_apply]

lemma mem_Uv_vB_e2e5 : (Pi.single (2 : Fin 7) (1 : K) + Pi.single 5 1) ∈ Uv (vB (K := K)) := by
  rw [mem_Uv_iff]
  simp [vB, e4v, Pi.single_apply]

lemma mem_Uv_vB_e3e4 : (Pi.single (3 : Fin 7) (1 : K) + Pi.single 4 1) ∈ Uv (vB (K := K)) := by
  rw [mem_Uv_iff]
  simp [vB, e4v, Pi.single_apply]

lemma mem_Uv_vB_e3e6 : (Pi.single (3 : Fin 7) (1 : K) + Pi.single 6 1) ∈ Uv (vB (K := K)) := by
  rw [mem_Uv_iff]
  simp [vB, e4v, Pi.single_apply]

lemma mem_Uv_vD_e0 : Pi.single (0 : Fin 7) (1 : K) ∈ Uv (vD (K := K)) := by
  rw [mem_Uv_iff]; simp [vD, e4v, Pi.single_apply]

lemma mem_Uv_vD_e1 : Pi.single (1 : Fin 7) (1 : K) ∈ Uv (vD (K := K)) := by
  rw [mem_Uv_iff]; simp [vD, e4v, Pi.single_apply]

lemma mem_Uv_vD_e2 : Pi.single (2 : Fin 7) (1 : K) ∈ Uv (vD (K := K)) := by
  rw [mem_Uv_iff]; simp [vD, e4v, Pi.single_apply]

lemma mem_Uv_vD_e3 : Pi.single (3 : Fin 7) (1 : K) ∈ Uv (vD (K := K)) := by
  rw [mem_Uv_iff]; simp [vD, e4v, Pi.single_apply]

lemma mem_Uv_vD_e4e6 : (Pi.single (4 : Fin 7) (1 : K) + Pi.single 6 1) ∈ Uv (vD (K := K)) := by
  rw [mem_Uv_iff]; simp [vD, e4v, Pi.single_apply]

lemma mem_Uv_vE_e5 : Pi.single (5 : Fin 7) (1 : K) ∈ Uv (vE (K := K)) := by
  rw [mem_Uv_iff]; simp [vE, e4v, Pi.single_apply]

lemma mem_Uv_vE_e3e4 : (Pi.single (3 : Fin 7) (1 : K) + Pi.single 4 1) ∈ Uv (vE (K := K)) := by
  rw [mem_Uv_iff]; simp [vE, e4v, Pi.single_apply]

lemma mem_Uv_vG_e0 : Pi.single (0 : Fin 7) (1 : K) ∈ Uv (vG (K := K)) := by
  rw [mem_Uv_iff]; simp [vG, e4v, Pi.single_apply]
lemma mem_Uv_vG_e1 : Pi.single (1 : Fin 7) (1 : K) ∈ Uv (vG (K := K)) := by
  rw [mem_Uv_iff]; simp [vG, e4v, Pi.single_apply]
lemma mem_Uv_vG_e2 : Pi.single (2 : Fin 7) (1 : K) ∈ Uv (vG (K := K)) := by
  rw [mem_Uv_iff]; simp [vG, e4v, Pi.single_apply]
lemma mem_Uv_vG_e3 : Pi.single (3 : Fin 7) (1 : K) ∈ Uv (vG (K := K)) := by
  rw [mem_Uv_iff]; simp [vG, e4v, Pi.single_apply]
lemma mem_Uv_vG_e4e6 : (Pi.single (4 : Fin 7) (1 : K) - Pi.single 6 1) ∈ Uv (vG (K := K)) := by
  rw [mem_Uv_iff]; simp [vG, e4v, Pi.single_apply]
lemma mem_Uv_vH_e5 : Pi.single (5 : Fin 7) (1 : K) ∈ Uv (vH (K := K)) := by
  rw [mem_Uv_iff]; simp [vH, e4v, Pi.single_apply]
lemma mem_Uv_vH_e6 : Pi.single (6 : Fin 7) (1 : K) ∈ Uv (vH (K := K)) := by
  rw [mem_Uv_iff]; simp [vH, e4v, Pi.single_apply]
lemma mem_Uv_vH_e3e4 : (Pi.single (4 : Fin 7) (1 : K) - Pi.single 3 1) ∈ Uv (vH (K := K)) := by
  rw [mem_Uv_iff]; simp [vH, e4v, Pi.single_apply]

/-! ## The four non-special configurations -/

def Case0 (w : Fin 7 → K) : Prop :=
  w 4 = 0 ∧ w 5 = 0 ∧ w 6 = 0 ∧ (w 2 ≠ 0 ∨ w 3 ≠ 0)

def Case1 (w : Fin 7 → K) : Prop :=
  w 0 = 0 ∧ w 1 = 0 ∧ w 2 = 0 ∧ w 3 = 0 ∧ w 4 = 0 ∧ w 6 ≠ 0

def Case4 (w : Fin 7 → K) : Prop :=
  w 4 = 0 ∧ w 5 = w 2 ∧ w 6 = w 3 ∧ (w 2 ≠ 0 ∨ w 3 ≠ 0)

def Case5 (w : Fin 7 → K) : Prop :=
  w 0 = 0 ∧ w 1 = 0 ∧ w 2 = 0 ∧ w 3 = 0 ∧ w 4 = w 6 ∧ w 4 ≠ 0

def SpecialA1 (w : Fin 7 → K) : Prop :=
  w 2 = 0 ∧ w 3 = 0 ∧ w 4 = 0 ∧ w 5 = 0 ∧ w 6 = 0

def SpecialA2 (w : Fin 7 → K) : Prop :=
  w 0 = 0 ∧ w 1 = 0 ∧ w 2 = 0 ∧ w 3 = 0 ∧ w 5 = 0 ∧ w 6 = 0

def SpecialA3 (w : Fin 7 → K) : Prop :=
  w 0 = 0 ∧ w 1 = 0 ∧ w 2 = 0 ∧ w 3 = 0 ∧ w 4 = 0 ∧ w 6 = 0

lemma goodAt_Case0_vA {w : Fin 7 → K} (h : Case0 w) : goodAt w (vA (K := K)) := by
  rcases h with ⟨hw4, hw5, hw6, h23⟩
  rcases h23 with h2 | h3
  · refine ⟨Pi.single 2 1 + Pi.single (5 : Fin 7) 1, mem_Uv_vA_e2e5, ?_⟩
    have hdot : w ⬝ᵥ (Pi.single (2 : Fin 7) 1 + Pi.single 5 1) = w 2 + w 5 := by
      rw [dotProduct_add, dotProduct_single_one, dotProduct_single_one]
    rw [hdot, hw5]
    simpa using h2
  · refine ⟨Pi.single 3 1 + Pi.single (6 : Fin 7) 1, mem_Uv_vA_e3e6, ?_⟩
    have hdot : w ⬝ᵥ (Pi.single (3 : Fin 7) 1 + Pi.single 6 1) = w 3 + w 6 := by
      rw [dotProduct_add, dotProduct_single_one, dotProduct_single_one]
    rw [hdot, hw6]
    simpa using h3

lemma goodAt_Case0_vB {w : Fin 7 → K} (h : Case0 w) : goodAt w (vB (K := K)) := by
  rcases h with ⟨hw4, hw5, hw6, h23⟩
  rcases h23 with h2 | h3
  · refine ⟨Pi.single 2 1 + Pi.single (5 : Fin 7) 1, mem_Uv_vB_e2e5, ?_⟩
    have hdot : w ⬝ᵥ (Pi.single (2 : Fin 7) 1 + Pi.single 5 1) = w 2 + w 5 := by
      rw [dotProduct_add, dotProduct_single_one, dotProduct_single_one]
    rw [hdot, hw5]
    simpa using h2
  · refine ⟨Pi.single 3 1 + Pi.single (6 : Fin 7) 1, mem_Uv_vB_e3e6, ?_⟩
    have hdot : w ⬝ᵥ (Pi.single (3 : Fin 7) 1 + Pi.single 6 1) = w 3 + w 6 := by
      rw [dotProduct_add, dotProduct_single_one, dotProduct_single_one]
    rw [hdot, hw6]
    simpa using h3

lemma goodAt_Case1_vD {w : Fin 7 → K} (h : Case1 w) : goodAt w (vD (K := K)) := by
  rcases h with ⟨hw0, hw1, hw2, hw3, hw4, hw6⟩
  refine ⟨Pi.single 4 1 + Pi.single (6 : Fin 7) 1, mem_Uv_vD_e4e6, ?_⟩
  have hdot : w ⬝ᵥ (Pi.single (4 : Fin 7) 1 + Pi.single 6 1) = w 4 + w 6 := by
    rw [dotProduct_add, dotProduct_single_one, dotProduct_single_one]
  rw [hdot, hw4, zero_add]
  exact hw6

lemma goodAt_Case4_vE {w : Fin 7 → K} (h : Case4 w) : goodAt w (vE (K := K)) := by
  rcases h with ⟨hw4, hw5, hw6, h23⟩
  rcases h23 with h2 | h3
  · refine ⟨Pi.single 5 1, mem_Uv_vE_e5, ?_⟩
    rw [dotProduct_single_one, hw5]
    exact h2
  · refine ⟨Pi.single 3 1 + Pi.single (4 : Fin 7) 1, mem_Uv_vE_e3e4, ?_⟩
    have hdot : w ⬝ᵥ (Pi.single (3 : Fin 7) 1 + Pi.single 4 1) = w 3 + w 4 := by
      rw [dotProduct_add, dotProduct_single_one, dotProduct_single_one]
    rw [hdot, hw4, add_zero]
    exact h3

/-- Under `Case0`, all basis lines except line `0` are good. -/
lemma goodLines_of_Case0 {w : Fin 7 → K} (h : Case0 w) :
    ∀ r : Fin 6, r ≠ 0 → goodLine w r := by
  intro r hr
  fin_cases r
  · exact (hr rfl).elim
  · change goodLine w 1; rw [goodLine_1_iff]
    rintro ⟨h0, h1, h2, h3, h4⟩
    rcases h.2.2.2 with h2' | h3'
    · exact h2' h2
    · exact h3' h3
  · change goodLine w 2; rw [goodLine_2_iff]
    rintro ⟨h0, h1, h2, h3, h5, h6⟩
    rcases h.2.2.2 with h2' | h3'
    · exact h2' h2
    · exact h3' h3
  · change goodLine w 3; rw [goodLine_3_iff]
    rintro ⟨h0, h1, h2, h3, h5, h6⟩
    rcases h.2.2.2 with h2' | h3'
    · exact h2' h2
    · exact h3' h3
  · change goodLine w 4; rw [goodLine_4_iff]
    rintro ⟨h4, h52, h63⟩
    have h20 : w 2 = 0 := by rw [← h52]; exact h.2.1
    have h30 : w 3 = 0 := by rw [← h63]; exact h.2.2.1
    rcases h.2.2.2 with h2' | h3'
    · exact h2' h20
    · exact h3' h30
  · change goodLine w 5; rw [goodLine_5_iff]
    rintro ⟨h0, h1, h2, h3, h46⟩
    rcases h.2.2.2 with h2' | h3'
    · exact h2' h2
    · exact h3' h3

/-- Under `Case1`, all basis lines except line `1` are good. -/
lemma goodLines_of_Case1 {w : Fin 7 → K} (h : Case1 w) :
    ∀ r : Fin 6, r ≠ 1 → goodLine w r := by
  intro r hr
  fin_cases r
  · change goodLine w 0; rw [goodLine_0_iff]
    rintro ⟨h4, h5, h6⟩
    exact h.2.2.2.2.2 h6
  · exact (hr rfl).elim
  · change goodLine w 2; rw [goodLine_2_iff]
    rintro ⟨h0, h1, h2, h3, h5, h6⟩
    exact h.2.2.2.2.2 h6
  · change goodLine w 3; rw [goodLine_3_iff]
    rintro ⟨h0, h1, h2, h3, h5, h6⟩
    exact h.2.2.2.2.2 h6
  · change goodLine w 4; rw [goodLine_4_iff]
    rintro ⟨h4, h52, h63⟩
    have h20 : w 2 = 0 := h.2.2.1
    have h30 : w 3 = 0 := h.2.2.2.1
    have h60 : w 6 = 0 := by rw [h63, h30]
    exact h.2.2.2.2.2 h60
  · change goodLine w 5; rw [goodLine_5_iff]
    rintro ⟨h0, h1, h2, h3, h46⟩
    have h40 : w 4 = 0 := h.2.2.2.2.1
    have h60 : w 6 = 0 := by rw [← h46, h40]
    exact h.2.2.2.2.2 h60

/-- Under `Case4`, all basis lines except line `4` are good. -/
lemma goodLines_of_Case4 {w : Fin 7 → K} (h : Case4 w) :
    ∀ r : Fin 6, r ≠ 4 → goodLine w r := by
  intro r hr
  fin_cases r
  · change goodLine w 0; rw [goodLine_0_iff]
    rintro ⟨h4, h5, h6⟩
    rcases h.2.2.2 with h2 | h3
    · apply h2
      rw [h.2.1] at h5
      exact h5
    · apply h3
      rw [h.2.2.1] at h6
      exact h6
  · change goodLine w 1; rw [goodLine_1_iff]
    rintro ⟨h0, h1, h2, h3, h4⟩
    rcases h.2.2.2 with h2' | h3'
    · exact h2' h2
    · exact h3' h3
  · change goodLine w 2; rw [goodLine_2_iff]
    rintro ⟨h0, h1, h2, h3, h5, h6⟩
    rcases h.2.2.2 with h2' | h3'
    · exact h2' h2
    · exact h3' h3
  · change goodLine w 3; rw [goodLine_3_iff]
    rintro ⟨h0, h1, h2, h3, h5, h6⟩
    rcases h.2.2.2 with h2' | h3'
    · exact h2' h2
    · exact h3' h3
  · exact (hr rfl).elim
  · change goodLine w 5; rw [goodLine_5_iff]
    rintro ⟨h0, h1, h2, h3, h46⟩
    rcases h.2.2.2 with h2' | h3'
    · exact h2' h2
    · exact h3' h3

/-- Under `Case5`, all basis lines except line `5` are good. -/
lemma goodLines_of_Case5 {w : Fin 7 → K} (h : Case5 w) :
    ∀ r : Fin 6, r ≠ 5 → goodLine w r := by
  intro r hr
  rcases h with ⟨h0, h1, h2, h3, h46, h4ne⟩
  fin_cases r
  · change goodLine w 0; rw [goodLine_0_iff]
    rintro ⟨h4, h5, h6⟩
    exact h4ne h4
  · change goodLine w 1; rw [goodLine_1_iff]
    rintro ⟨h0', h1', h2', h3', h4'⟩
    exact h4ne h4'
  · change goodLine w 2; rw [goodLine_2_iff]
    rintro ⟨h0', h1', h2', h3', h5, h6⟩
    exact h4ne (by rw [h46]; exact h6)
  · change goodLine w 3; rw [goodLine_3_iff]
    rintro ⟨h0', h1', h2', h3', h5, h6⟩
    exact h4ne (by rw [h46]; exact h6)
  · change goodLine w 4; rw [goodLine_4_iff]
    rintro ⟨h4', h52, h63⟩
    exact h4ne h4'
  · exact (hr rfl).elim


/-! ## Explicit rank-one identities used in the subcases -/

lemma out_e4_vA_eq :
    out (Pi.single (4 : Fin 7) (1 : K)) (vA (K := K)) =
      K3Basis 12 - K3Basis 13 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [out_apply, K3Basis, matE74, vA, e4v, Pi.single_apply]

lemma out_e3e4_vB_eq :
    out (Pi.single (3 : Fin 7) (1 : K) + Pi.single 4 1) (vB (K := K)) =
      -((2 : K) • K3Basis 9) - K3Basis 10 + K3Basis 12 + K3Basis 17 -
        K3Basis 18 + K3Basis 21 - K3Basis 22 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [out_apply, K3Basis, matE74, vB, e4v, e7v, Pi.single_apply, Matrix.smul_apply] <;> ring

lemma out_e0_vD_eq :
    out (Pi.single (0 : Fin 7) (1 : K)) (vD (K := K)) =
      K3Basis 0 - K3Basis 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [out_apply, K3Basis, matE74, vD, e4v, Pi.single_apply]

lemma out_e1_vD_eq :
    out (Pi.single (1 : Fin 7) (1 : K)) (vD (K := K)) =
      K3Basis 3 - K3Basis 4 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [out_apply, K3Basis, matE74, vD, e4v, Pi.single_apply]

lemma out_e2_vD_eq :
    out (Pi.single (2 : Fin 7) (1 : K)) (vD (K := K)) =
      K3Basis 6 - K3Basis 7 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [out_apply, K3Basis, matE74, vD, e4v, Pi.single_apply]

lemma out_e3_vD_eq :
    out (Pi.single (3 : Fin 7) (1 : K)) (vD (K := K)) =
      K3Basis 9 - K3Basis 10 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [out_apply, K3Basis, matE74, vD, e4v, Pi.single_apply]

lemma out_e3e4_vE_eq :
    out (Pi.single (3 : Fin 7) (1 : K) + Pi.single 4 1) (vE (K := K)) =
      -K3Basis 9 - K3Basis 10 + K3Basis 12 + K3Basis 13 +
        K3Basis 17 - K3Basis 18 + K3Basis 21 - K3Basis 22 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [out_apply, K3Basis, matE74, vE, e4v, e7v, Pi.single_apply, Matrix.smul_apply] <;> ring

lemma out_e0_vG_eq :
    out (Pi.single (0 : Fin 7) (1 : K)) (vG (K := K)) =
      K3Basis 0 + K3Basis 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [out_apply, K3Basis, matE74, vG, e4v, Pi.single_apply]

lemma out_e1_vG_eq :
    out (Pi.single (1 : Fin 7) (1 : K)) (vG (K := K)) =
      K3Basis 3 + K3Basis 4 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [out_apply, K3Basis, matE74, vG, e4v, Pi.single_apply]

lemma out_e2_vG_eq :
    out (Pi.single (2 : Fin 7) (1 : K)) (vG (K := K)) =
      K3Basis 6 + K3Basis 7 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [out_apply, K3Basis, matE74, vG, e4v, Pi.single_apply]

lemma out_e3_vG_eq :
    out (Pi.single (3 : Fin 7) (1 : K)) (vG (K := K)) =
      K3Basis 9 + K3Basis 10 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [out_apply, K3Basis, matE74, vG, e4v, Pi.single_apply]

lemma out_e5_vH_eq :
    out (Pi.single (5 : Fin 7) (1 : K)) (vH (K := K)) =
      K3Basis 14 + K3Basis 15 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [out_apply, K3Basis, matE74, vH, e4v, Pi.single_apply]

lemma out_e6_vH_eq :
    out (Pi.single (6 : Fin 7) (1 : K)) (vH (K := K)) =
      K3Basis 17 + K3Basis 18 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [out_apply, K3Basis, matE74, vH, e4v, Pi.single_apply]


/-! ## Membership of the extra basis vectors in the four cases -/

lemma K3Basis_mem_badSpan_Case0_of_ne {w : Fin 7 → K} (h : Case0 w)
    {k : Fin 23} (hk : rightIndex k ≠ 0) : K3Basis k ∈ badSpan w := by
  apply K3Basis_mem_badSpan_of_goodLine
  exact goodLines_of_Case0 h (rightIndex k) hk

lemma K3Basis_mem_badSpan_Case1_of_ne {w : Fin 7 → K} (h : Case1 w)
    {k : Fin 23} (hk : rightIndex k ≠ 1) : K3Basis k ∈ badSpan w := by
  apply K3Basis_mem_badSpan_of_goodLine
  exact goodLines_of_Case1 h (rightIndex k) hk

lemma K3Basis_mem_badSpan_Case4_of_ne {w : Fin 7 → K} (h : Case4 w)
    {k : Fin 23} (hk : rightIndex k ≠ 4) : K3Basis k ∈ badSpan w := by
  apply K3Basis_mem_badSpan_of_goodLine
  exact goodLines_of_Case4 h (rightIndex k) hk

/-- Under `Case0`, `K3Basis 12` lies in `badSpan w`. -/
lemma K3Basis12_mem_Case0 {w : Fin 7 → K} (h : Case0 w) :
    K3Basis 12 ∈ badSpan w := by
  have hgen : out (Pi.single (4 : Fin 7) (1 : K)) (vA (K := K)) ∈ badSpan w := by
    apply out_mem_badSpan_of_goodAt (goodAt_Case0_vA h)
    rw [out_mem_kerK3_iff]
    simp [vA, e4v, Pi.single_apply]
  rw [out_e4_vA_eq] at hgen
  have h13 : K3Basis 13 ∈ badSpan w :=
    K3Basis_mem_badSpan_Case0_of_ne h (by norm_num [rightIndex])
  have hsum := (badSpan w).add_mem hgen h13
  simpa using hsum

/-- Under `Case0`, `K3Basis 17` lies in `badSpan w`. -/
lemma K3Basis17_mem_Case0 {w : Fin 7 → K} (h : Case0 w) :
    K3Basis 17 ∈ badSpan w := by
  have hgen : out (Pi.single (3 : Fin 7) (1 : K) + Pi.single 4 1) (vB (K := K)) ∈
      badSpan w := by
    apply out_mem_badSpan_of_goodAt (goodAt_Case0_vB h)
    rw [out_mem_kerK3_iff]
    simp [vB, e4v, Pi.single_apply]
  rw [out_e3e4_vB_eq] at hgen
  have h9 : K3Basis 9 ∈ badSpan w :=
    K3Basis_mem_badSpan_Case0_of_ne h (by norm_num [rightIndex])
  have h10 : K3Basis 10 ∈ badSpan w :=
    K3Basis_mem_badSpan_Case0_of_ne h (by norm_num [rightIndex])
  have h12 : K3Basis 12 ∈ badSpan w := K3Basis12_mem_Case0 h
  have h18 : K3Basis 18 ∈ badSpan w :=
    K3Basis_mem_badSpan_Case0_of_ne h (by norm_num [rightIndex])
  have h21 : K3Basis 21 ∈ badSpan w :=
    K3Basis_mem_badSpan_Case0_of_ne h (by norm_num [rightIndex])
  have h22 : K3Basis 22 ∈ badSpan w :=
    K3Basis_mem_badSpan_Case0_of_ne h (by norm_num [rightIndex])
  have hknown : -((2 : K) • K3Basis 9) - K3Basis 10 + K3Basis 12 -
      K3Basis 18 + K3Basis 21 - K3Basis 22 ∈ badSpan w := by
    have hA : -((2 : K) • K3Basis 9) ∈ badSpan w :=
      (badSpan w).neg_mem ((badSpan w).smul_mem (2 : K) h9)
    have hB : -((2 : K) • K3Basis 9) - K3Basis 10 ∈ badSpan w :=
      (badSpan w).sub_mem hA h10
    have hC : -((2 : K) • K3Basis 9) - K3Basis 10 + K3Basis 12 ∈ badSpan w :=
      (badSpan w).add_mem hB h12
    have hD : -((2 : K) • K3Basis 9) - K3Basis 10 + K3Basis 12 -
        K3Basis 18 ∈ badSpan w := (badSpan w).sub_mem hC h18
    have hE : -((2 : K) • K3Basis 9) - K3Basis 10 + K3Basis 12 -
        K3Basis 18 + K3Basis 21 ∈ badSpan w := (badSpan w).add_mem hD h21
    exact (badSpan w).sub_mem hE h22
  have hdiff := (badSpan w).sub_mem hgen hknown
  convert hdiff using 1
  module

/-- Under `Case1`, `K3Basis 0, 3, 6, 9` lie in `badSpan w`. -/
lemma K3Basis_mem_Case1_extras {w : Fin 7 → K} (h : Case1 w) :
    K3Basis 0 ∈ badSpan w ∧ K3Basis 3 ∈ badSpan w ∧
      K3Basis 6 ∈ badSpan w ∧ K3Basis 9 ∈ badSpan w := by
  have hgen0 : out (Pi.single (0 : Fin 7) (1 : K)) (vD (K := K)) ∈ badSpan w := by
    apply out_mem_badSpan_of_goodAt (goodAt_Case1_vD h)
    rw [out_mem_kerK3_iff]
    simp [vD, e4v, Pi.single_apply]
  have hgen1 : out (Pi.single (1 : Fin 7) (1 : K)) (vD (K := K)) ∈ badSpan w := by
    apply out_mem_badSpan_of_goodAt (goodAt_Case1_vD h)
    rw [out_mem_kerK3_iff]
    simp [vD, e4v, Pi.single_apply]
  have hgen2 : out (Pi.single (2 : Fin 7) (1 : K)) (vD (K := K)) ∈ badSpan w := by
    apply out_mem_badSpan_of_goodAt (goodAt_Case1_vD h)
    rw [out_mem_kerK3_iff]
    simp [vD, e4v, Pi.single_apply]
  have hgen3 : out (Pi.single (3 : Fin 7) (1 : K)) (vD (K := K)) ∈ badSpan w := by
    apply out_mem_badSpan_of_goodAt (goodAt_Case1_vD h)
    rw [out_mem_kerK3_iff]
    simp [vD, e4v, Pi.single_apply]
  rw [out_e0_vD_eq] at hgen0
  rw [out_e1_vD_eq] at hgen1
  rw [out_e2_vD_eq] at hgen2
  rw [out_e3_vD_eq] at hgen3
  have h1 : K3Basis 1 ∈ badSpan w :=
    K3Basis_mem_badSpan_Case1_of_ne h (by norm_num [rightIndex])
  have h4 : K3Basis 4 ∈ badSpan w :=
    K3Basis_mem_badSpan_Case1_of_ne h (by norm_num [rightIndex])
  have h7 : K3Basis 7 ∈ badSpan w :=
    K3Basis_mem_badSpan_Case1_of_ne h (by norm_num [rightIndex])
  have h10 : K3Basis 10 ∈ badSpan w :=
    K3Basis_mem_badSpan_Case1_of_ne h (by norm_num [rightIndex])
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hsum := (badSpan w).add_mem hgen0 h1
    simpa using hsum
  · have hsum := (badSpan w).add_mem hgen1 h4
    simpa using hsum
  · have hsum := (badSpan w).add_mem hgen2 h7
    simpa using hsum
  · have hsum := (badSpan w).add_mem hgen3 h10
    simpa using hsum

/-- Under `Case4`, `K3Basis 21` lies in `badSpan w`. -/
lemma K3Basis21_mem_Case4 {w : Fin 7 → K} (h : Case4 w) :
    K3Basis 21 ∈ badSpan w := by
  have hgen : out (Pi.single (3 : Fin 7) (1 : K) + Pi.single 4 1) (vE (K := K)) ∈
      badSpan w := by
    apply out_mem_badSpan_of_goodAt (goodAt_Case4_vE h)
    rw [out_mem_kerK3_iff]
    simp [vE, e4v, Pi.single_apply]
  rw [out_e3e4_vE_eq] at hgen
  have h9 : K3Basis 9 ∈ badSpan w :=
    K3Basis_mem_badSpan_Case4_of_ne h (by norm_num [rightIndex])
  have h10 : K3Basis 10 ∈ badSpan w :=
    K3Basis_mem_badSpan_Case4_of_ne h (by norm_num [rightIndex])
  have h12 : K3Basis 12 ∈ badSpan w :=
    K3Basis_mem_badSpan_Case4_of_ne h (by norm_num [rightIndex])
  have h13 : K3Basis 13 ∈ badSpan w :=
    K3Basis_mem_badSpan_Case4_of_ne h (by norm_num [rightIndex])
  have h17 : K3Basis 17 ∈ badSpan w :=
    K3Basis_mem_badSpan_Case4_of_ne h (by norm_num [rightIndex])
  have h18 : K3Basis 18 ∈ badSpan w :=
    K3Basis_mem_badSpan_Case4_of_ne h (by norm_num [rightIndex])
  have h22 : K3Basis 22 ∈ badSpan w :=
    K3Basis_mem_badSpan_Case4_of_ne h (by norm_num [rightIndex])
  have hknown : -K3Basis 9 - K3Basis 10 + K3Basis 12 + K3Basis 13 +
      K3Basis 17 - K3Basis 18 - K3Basis 22 ∈ badSpan w := by
    have hA : -K3Basis 9 ∈ badSpan w := (badSpan w).neg_mem h9
    have hB : -K3Basis 9 - K3Basis 10 ∈ badSpan w :=
      (badSpan w).sub_mem hA h10
    have hC : -K3Basis 9 - K3Basis 10 + K3Basis 12 ∈ badSpan w :=
      (badSpan w).add_mem hB h12
    have hD : -K3Basis 9 - K3Basis 10 + K3Basis 12 + K3Basis 13 ∈ badSpan w :=
      (badSpan w).add_mem hC h13
    have hE : -K3Basis 9 - K3Basis 10 + K3Basis 12 + K3Basis 13 +
        K3Basis 17 ∈ badSpan w := (badSpan w).add_mem hD h17
    have hF : -K3Basis 9 - K3Basis 10 + K3Basis 12 + K3Basis 13 +
        K3Basis 17 - K3Basis 18 ∈ badSpan w := (badSpan w).sub_mem hE h18
    exact (badSpan w).sub_mem hF h22
  have hdiff := (badSpan w).sub_mem hgen hknown
  convert hdiff using 1
  module


/-! ## Fibres of `rightIndex` and dimension lower bounds -/

lemma rightIndex_eq_zero_iff (k : Fin 23) :
    rightIndex k = 0 ↔ k = 12 ∨ k = 14 ∨ k = 17 := by
  fin_cases k <;> simp [rightIndex]

lemma rightIndex_eq_one_iff (k : Fin 23) :
    rightIndex k = 1 ↔ k = 0 ∨ k = 3 ∨ k = 6 ∨ k = 9 ∨ k = 13 := by
  fin_cases k <;> simp [rightIndex]

lemma rightIndex_eq_four_iff (k : Fin 23) :
    rightIndex k = 4 ↔ k = 20 ∨ k = 21 := by
  fin_cases k <;> simp [rightIndex]

lemma rightIndex_eq_five_iff (k : Fin 23) :
    rightIndex k = 5 ↔ k = 22 := by
  fin_cases k <;> simp [rightIndex]

lemma finrank_badSpan_ge_of_subset (w : Fin 7 → K) (s : Finset (Fin 23)) (n : ℕ)
    (hs : n ≤ s.card)
    (h : ∀ k ∈ s, K3Basis k ∈ badSpan w) :
    n ≤ Module.finrank K (badSpan w) := by
  let f : ↥s → Fin 23 := fun x => x.1
  have hf : Function.Injective f := by intro a b hab; exact Subtype.ext hab
  let b : ↥s → Mat74 K := (K3Basis (K := K)) ∘ f
  have hb : LinearIndependent K b :=
    (K3Basis_linearIndependent (K := K)).comp f hf
  have hspan_le : Submodule.span K (Set.range b) ≤ badSpan w := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x, rfl⟩
    change K3Basis x.1 ∈ badSpan w
    exact h x.1 x.2
  have hdim := Submodule.finrank_mono hspan_le
  rw [finrank_span_eq_card hb] at hdim
  have hcard : Fintype.card ↥s = s.card := Fintype.card_coe s
  rw [hcard] at hdim
  exact le_trans hs hdim

lemma card_erase_fin23 (a : Fin 23) : (Finset.univ.erase a).card = 22 := by
  rw [Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ,
    Fintype.card_fin]

lemma finrank_badSpan_ge_22_of_all_good {w : Fin 7 → K}
    (h : ∀ r : Fin 6, goodLine w r) :
    22 ≤ Module.finrank K (badSpan w) := by
  apply finrank_badSpan_ge_of_subset w Finset.univ 22
  · rw [Finset.card_univ, Fintype.card_fin]
    norm_num
  · intro k hk
    exact K3Basis_mem_badSpan_of_goodLine (h (rightIndex k))

lemma finrank_badSpan_ge_22_of_Case0 {w : Fin 7 → K} (h : Case0 w) :
    22 ≤ Module.finrank K (badSpan w) := by
  apply finrank_badSpan_ge_of_subset w (Finset.univ.erase 14) 22
  · rw [card_erase_fin23]
  · intro k hk
    rcases Finset.mem_erase.mp hk with ⟨hk14, -⟩
    by_cases hr0 : rightIndex k = 0
    · rcases (rightIndex_eq_zero_iff k).mp hr0 with hk12 | hk14' | hk17
      · rw [hk12]
        exact K3Basis12_mem_Case0 h
      · exact (hk14 hk14').elim
      · rw [hk17]
        exact K3Basis17_mem_Case0 h
    · exact K3Basis_mem_badSpan_Case0_of_ne h hr0

lemma finrank_badSpan_ge_22_of_Case1 {w : Fin 7 → K} (h : Case1 w) :
    22 ≤ Module.finrank K (badSpan w) := by
  apply finrank_badSpan_ge_of_subset w (Finset.univ.erase 13) 22
  · rw [card_erase_fin23]
  · intro k hk
    rcases Finset.mem_erase.mp hk with ⟨hk13, -⟩
    by_cases hr1 : rightIndex k = 1
    · rcases (rightIndex_eq_one_iff k).mp hr1 with hk0 | hk3 | hk6 | hk9 | hk13'
      · rw [hk0]
        exact (K3Basis_mem_Case1_extras h).1
      · rw [hk3]
        exact (K3Basis_mem_Case1_extras h).2.1
      · rw [hk6]
        exact (K3Basis_mem_Case1_extras h).2.2.1
      · rw [hk9]
        exact (K3Basis_mem_Case1_extras h).2.2.2
      · exact (hk13 hk13').elim
    · exact K3Basis_mem_badSpan_Case1_of_ne h hr1

lemma finrank_badSpan_ge_22_of_Case4 {w : Fin 7 → K} (h : Case4 w) :
    22 ≤ Module.finrank K (badSpan w) := by
  apply finrank_badSpan_ge_of_subset w (Finset.univ.erase 20) 22
  · rw [card_erase_fin23]
  · intro k hk
    rcases Finset.mem_erase.mp hk with ⟨hk20, -⟩
    by_cases hr4 : rightIndex k = 4
    · rcases (rightIndex_eq_four_iff k).mp hr4 with hk20' | hk21
      · exact (hk20 hk20').elim
      · rw [hk21]
        exact K3Basis21_mem_Case4 h
    · exact K3Basis_mem_badSpan_Case4_of_ne h hr4

lemma finrank_badSpan_ge_22_of_Case5 {w : Fin 7 → K} (h : Case5 w) :
    22 ≤ Module.finrank K (badSpan w) := by
  apply finrank_badSpan_ge_of_subset w (Finset.univ.erase 22) 22
  · rw [card_erase_fin23]
  · intro k hk
    rcases Finset.mem_erase.mp hk with ⟨hk22, -⟩
    apply K3Basis_mem_badSpan_of_goodLine
    apply goodLines_of_Case5 h
    intro h5
    exact hk22 ((rightIndex_eq_five_iff k).mp h5)

/-! ## Coverage of the non-special annihilators -/

lemma non_special_case_dichotomy (w : Fin 7 → K)
    (hA1 : ¬ SpecialA1 w) (hA2 : ¬ SpecialA2 w) (hA3 : ¬ SpecialA3 w) :
    Case0 w ∨ Case1 w ∨ Case4 w ∨ Case5 w ∨ (∀ r : Fin 6, goodLine w r) := by
  by_cases h0 : Case0 w
  · exact Or.inl h0
  by_cases h1 : Case1 w
  · exact Or.inr (Or.inl h1)
  by_cases h4 : Case4 w
  · exact Or.inr (Or.inr (Or.inl h4))
  by_cases h5 : Case5 w
  · exact Or.inr (Or.inr (Or.inr (Or.inl h5)))
  refine Or.inr (Or.inr (Or.inr (Or.inr ?_)))
  intro r
  fin_cases r
  · change goodLine w 0
    rw [goodLine_0_iff]
    rintro ⟨hw4, hw5, hw6⟩
    by_cases h23 : w 2 ≠ 0 ∨ w 3 ≠ 0
    · exact h0 ⟨hw4, hw5, hw6, h23⟩
    · have h2 : w 2 = 0 := by
        by_contra hh
        exact h23 (Or.inl hh)
      have h3 : w 3 = 0 := by
        by_contra hh
        exact h23 (Or.inr hh)
      exact hA1 ⟨h2, h3, hw4, hw5, hw6⟩
  · change goodLine w 1
    rw [goodLine_1_iff]
    rintro ⟨hw0, hw1, hw2, hw3, hw4⟩
    by_cases h6 : w 6 ≠ 0
    · exact h1 ⟨hw0, hw1, hw2, hw3, hw4, h6⟩
    · have h6z : w 6 = 0 := by
        by_contra hh
        exact h6 hh
      exact hA3 ⟨hw0, hw1, hw2, hw3, hw4, h6z⟩
  · change goodLine w 2
    rw [goodLine_2_iff]
    rintro ⟨hw0, hw1, hw2, hw3, hw5, hw6⟩
    exact hA2 ⟨hw0, hw1, hw2, hw3, hw5, hw6⟩
  · change goodLine w 3
    rw [goodLine_3_iff]
    rintro ⟨hw0, hw1, hw2, hw3, hw5, hw6⟩
    exact hA2 ⟨hw0, hw1, hw2, hw3, hw5, hw6⟩
  · change goodLine w 4
    rw [goodLine_4_iff]
    rintro ⟨hw4, hw52, hw63⟩
    by_cases h23 : w 2 ≠ 0 ∨ w 3 ≠ 0
    · exact h4 ⟨hw4, hw52, hw63, h23⟩
    · have h2 : w 2 = 0 := by
        by_contra hh
        exact h23 (Or.inl hh)
      have h3 : w 3 = 0 := by
        by_contra hh
        exact h23 (Or.inr hh)
      have hw5 : w 5 = 0 := by rw [hw52, h2]
      have hw6 : w 6 = 0 := by rw [hw63, h3]
      exact hA1 ⟨h2, h3, hw4, hw5, hw6⟩
  · change goodLine w 5
    rw [goodLine_5_iff]
    rintro ⟨hw0, hw1, hw2, hw3, hw46⟩
    by_cases h4ne : w 4 ≠ 0
    · exact h5 ⟨hw0, hw1, hw2, hw3, hw46, h4ne⟩
    · have h4z : w 4 = 0 := by
        by_contra hh
        exact h4ne hh
      have h6z : w 6 = 0 := by rw [← hw46, h4z]
      exact hA3 ⟨hw0, hw1, hw2, hw3, h4z, h6z⟩


/-! ## Row multiplication and rank lemmas -/

lemma vecMul_out (w : Fin 7 → K) (u : Fin 7 → K) (v : Fin 4 → K) :
    w ᵥ* (out u v) = (w ⬝ᵥ u) • v := by
  ext j
  rw [Matrix.vecMul_apply_eq_sum, dotProduct, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  simp only [out_apply]
  ring

lemma vecMul_sub (w : Fin 7 → K) (A B : Mat74 K) :
    w ᵥ* (A - B) = w ᵥ* A - w ᵥ* B := by
  ext j
  simp [Matrix.vecMul_apply_eq_sum, Matrix.sub_apply, mul_sub,
    Finset.sum_sub_distrib]

lemma rank_smul_eq (a : K) (ha : a ≠ 0) (M : Mat74 K) :
    (a • M).rank = M.rank := by
  rw [← Matrix.rank_eq_finrank_span_cols, ← Matrix.rank_eq_finrank_span_cols]
  have hspan : Submodule.span K (Set.range (a • M).col) =
      Submodule.span K (Set.range M.col) := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      have hcol : (a • M).col j = a • M.col j := by
        ext i
        simp [Matrix.col_apply, Matrix.smul_apply]
      rw [hcol]
      exact Submodule.smul_mem _ a (Submodule.subset_span ⟨j, rfl⟩)
    · rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      have hcol : M.col j = a⁻¹ • (a • M).col j := by
        ext i
        simp [Matrix.col_apply, Matrix.smul_apply, smul_eq_mul]
        field_simp
      rw [hcol]
      exact Submodule.smul_mem _ a⁻¹ (Submodule.subset_span ⟨j, rfl⟩)
  rw [hspan]

lemma rank_K3Basis_smul {k : Fin 23} {a : K} (ha : a ≠ 0) :
    Matrix.rank (a • K3Basis (K := K) k) = 1 := by
  rw [rank_smul_eq a ha, (rank_one_bases_K3 (K := K)).1 k |>.2]

/-! ## Independent pairs and coefficients -/

lemma exists_indep_pair_of_span_top {ι : Type*} [Fintype ι]
    (u : ι → (Fin 2 → K)) (hspan : Submodule.span K (Set.range u) = ⊤) :
    ∃ i j, LinearIndependent K ![u i, u j] := by
  classical
  have hex : ∃ i, u i ≠ 0 := by
    by_contra h
    push_neg at h
    have hbot : Submodule.span K (Set.range u) = ⊥ := by
      rw [Submodule.span_eq_bot]
      rintro x ⟨i, rfl⟩
      exact h i
    rw [hbot] at hspan
    have hfr := congrArg
      (fun S : Submodule K (Fin 2 → K) => Module.finrank K S) hspan
    rw [finrank_bot, finrank_top, Module.finrank_fin_fun] at hfr
    norm_num at hfr
  by_contra hno
  push_neg at hno
  obtain ⟨i0, hi0⟩ := hex
  have hprop : ∀ j, ∃ c : K, u j = c • u i0 := by
    intro j
    by_contra hj
    push_neg at hj
    have hli : LinearIndependent K ![u j, u i0] := by
      rw [linearIndependent_fin2]
      refine ⟨hi0, ?_⟩
      intro a ha
      exact hj a (by simpa using ha.symm)
    exact hno j i0 hli
  have hle : Submodule.span K (Set.range u) ≤ Submodule.span K {u i0} := by
    rw [Submodule.span_le]
    rintro x ⟨j, rfl⟩
    obtain ⟨c, hc⟩ := hprop j
    rw [hc]
    exact Submodule.smul_mem _ c (Submodule.subset_span (by simp))
  rw [hspan] at hle
  have hmono := Submodule.finrank_mono hle
  have hli1 : LinearIndependent K (fun _ : Unit => u i0) := by
    rw [linearIndependent_unique_iff]
    exact hi0
  have hcard := finrank_span_eq_card hli1
  have hrange : Set.range (fun _ : Unit => u i0) = ({u i0} : Set (Fin 2 → K)) := by
    ext x
    simp only [Set.mem_range, Set.mem_singleton_iff, exists_const]
    exact eq_comm
  rw [hrange] at hcard
  rw [finrank_top, Module.finrank_fin_fun, hcard] at hmono
  norm_num at hmono

lemma exists_indep_with_pair {x y z : Fin 2 → K}
    (hxy : LinearIndependent K ![x, y]) (hz : z ≠ 0) :
    LinearIndependent K ![z, x] ∨ LinearIndependent K ![z, y] := by
  have hxy' := linearIndependent_fin2.mp hxy
  have hx : x ≠ 0 := by
    intro hx0
    exact hxy'.2 0 (by simp [hx0])
  by_cases hzx : ∃ c : K, z = c • x
  · right
    rcases hzx with ⟨c, rfl⟩
    have hc : c ≠ 0 := by
      intro hc0
      exact hz (by rw [hc0, zero_smul])
    rw [linearIndependent_fin2]
    refine ⟨by simpa using hxy'.1, ?_⟩
    intro a ha
    have ha' : a • y = c • x := by simpa using ha
    have hxeq : x = (c⁻¹ * a) • y := by
      have h1 : c⁻¹ • (c • x) = c⁻¹ • (a • y) := by rw [ha']
      simpa [smul_smul, inv_mul_cancel₀ hc] using h1
    exact hxy'.2 (c⁻¹ * a) (by simpa using hxeq.symm)
  · left
    rw [linearIndependent_fin2]
    refine ⟨by simpa using hx, ?_⟩
    intro a ha
    exact hzx ⟨a, by simpa using ha.symm⟩

lemma exists_coeffs_of_indep {x y t : Fin 2 → K}
    (hxy : LinearIndependent K ![x, y]) :
    ∃ a c : K, t = a • x + c • y := by
  have hfin : Module.finrank K (Submodule.span K (Set.range ![x, y])) = 2 := by
    rw [finrank_span_eq_card hxy]
    norm_num
  have htop : Submodule.span K (Set.range ![x, y]) = ⊤ :=
    hxy.span_eq_top_of_card_eq_finrank' (by simp [Module.finrank_fin_fun])
  have ht : t ∈ Submodule.span K (Set.range ![x, y]) := by
    rw [htop]
    trivial
  rw [Submodule.mem_span_range_iff_exists_fun] at ht
  obtain ⟨d, hd⟩ := ht
  refine ⟨d 0, d 1, ?_⟩
  rw [← hd]
  simp [Fin.sum_univ_two]

lemma coefficients_ne_zero_of_avoid
    (T : AffineSubspace K (Mat74 K))
    (hno1 : ¬ ∃ A ∈ T, Matrix.rank A ≤ 1)
    (π : kerK3 (K := K) →ₗ[K] (Fin 2 → K))
    (b : Fin 2 → K) (hb0 : b ≠ 0)
    (hπT : ∀ (A : Mat74 K) (hA : A ∈ kerK3 (K := K)),
      A ∈ T ↔ π ⟨A, hA⟩ = b)
    {U R : kerK3 (K := K)}
    (hU1 : Matrix.rank (U : Mat74 K) = 1)
    (hR1 : Matrix.rank (R : Mat74 K) = 1)
    {α β : K} (hcoef : b = α • π U + β • π R) :
    α ≠ 0 ∧ β ≠ 0 := by
  constructor
  · intro hα
    have hβ : β ≠ 0 := by
      intro hβ
      apply hb0
      rw [hcoef, hα, hβ, zero_smul, zero_smul, add_zero]
    have hRmem : ((β • R : kerK3 (K := K)) : Mat74 K) ∈ T := by
      rw [hπT ((β • R : kerK3 (K := K)) : Mat74 K) (β • R : kerK3 (K := K)).property]
      change π (β • R) = b
      rw [hcoef, hα, map_smul, zero_smul, zero_add]
    have hRrank : Matrix.rank ((β • R : kerK3 (K := K)) : Mat74 K) ≤ 1 := by
      change Matrix.rank (β • (R : Mat74 K)) ≤ 1
      rw [rank_smul_eq β hβ, hR1]
    exact hno1 ⟨((β • R : kerK3 (K := K)) : Mat74 K), hRmem, hRrank⟩
  · intro hβ
    have hα : α ≠ 0 := by
      intro hα
      apply hb0
      rw [hcoef, hα, hβ, zero_smul, zero_smul, add_zero]
    have hUmem : ((α • U : kerK3 (K := K)) : Mat74 K) ∈ T := by
      rw [hπT ((α • U : kerK3 (K := K)) : Mat74 K) (α • U : kerK3 (K := K)).property]
      change π (α • U) = b
      rw [hcoef, hβ, map_smul, zero_smul, add_zero]
    have hUrank : Matrix.rank ((α • U : kerK3 (K := K)) : Mat74 K) ≤ 1 := by
      change Matrix.rank (α • (U : Mat74 K)) ≤ 1
      rw [rank_smul_eq α hα, hU1]
    exact hno1 ⟨((α • U : kerK3 (K := K)) : Mat74 K), hUmem, hUrank⟩

lemma pairing_row_relation
    (T : AffineSubspace K (Mat74 K))
    (hno1 : ¬ ∃ A ∈ T, Matrix.rank A ≤ 1)
    (hrow2 : ∀ A ∈ T, Matrix.rank A = 2 → (w : Fin 7 → K) ᵥ* A = 0)
    (π : kerK3 (K := K) →ₗ[K] (Fin 2 → K))
    (b : Fin 2 → K) (hb0 : b ≠ 0)
    (hπT : ∀ (A : Mat74 K) (hA : A ∈ kerK3 (K := K)),
      A ∈ T ↔ π ⟨A, hA⟩ = b)
    {U R : kerK3 (K := K)}
    (hU1 : Matrix.rank (U : Mat74 K) = 1)
    (hR1 : Matrix.rank (R : Mat74 K) = 1)
    (hUR : LinearIndependent K ![π U, π R])
    {α β : K} (hcoef : b = α • π U + β • π R) :
    α • (w ᵥ* (U : Mat74 K)) + β • (w ᵥ* (R : Mat74 K)) = 0 := by
  have hne := coefficients_ne_zero_of_avoid T hno1 π b hb0 hπT hU1 hR1 hcoef
  rcases hne with ⟨hα, hβ⟩
  let A : kerK3 (K := K) := α • U + β • R
  have hAπ : π A = b := by
    change π (α • U + β • R) = b
    rw [map_add, map_smul, map_smul, hcoef]
  have hA_T : (A : Mat74 K) ∈ T := by
    rw [hπT (A : Mat74 K) A.property]
    exact hAπ
  have hrank_le : Matrix.rank (A : Mat74 K) ≤ 2 := by
    have h1 : Matrix.rank (α • (U : Mat74 K)) = 1 := by
      rw [rank_smul_eq α hα, hU1]
    have h2 : Matrix.rank (β • (R : Mat74 K)) = 1 := by
      rw [rank_smul_eq β hβ, hR1]
    have hsum := ZpdAffineRankA4.rank_add_le (α • (U : Mat74 K))
      (β • (R : Mat74 K))
    have hAmat : (A : Mat74 K) = α • (U : Mat74 K) + β • (R : Mat74 K) := rfl
    rw [hAmat]
    exact le_trans hsum (by rw [h1, h2])
  have hrank_not : ¬ Matrix.rank (A : Mat74 K) ≤ 1 := by
    intro hle
    exact hno1 ⟨(A : Mat74 K), hA_T, hle⟩
  have hge2 : 2 ≤ Matrix.rank (A : Mat74 K) := by
    by_contra hlt
    exact hrank_not (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt))
  have hrank_eq : Matrix.rank (A : Mat74 K) = 2 := le_antisymm hrank_le hge2
  have hrowA := hrow2 (A : Mat74 K) hA_T hrank_eq
  have hAmat : (A : Mat74 K) = α • (U : Mat74 K) + β • (R : Mat74 K) := rfl
  rw [hAmat, Matrix.vecMul_add, Matrix.vecMul_smul, Matrix.vecMul_smul] at hrowA
  exact hrowA

end ZpdA3Pair

/-! ## Fibre presentation of a codimension-two affine subspace -/

namespace ZpdA3Pair

variable {K : Type*} [Field K]

lemma finrank_ker_map_fin2 (π : kerK3 (K := K) →ₗ[K] (Fin 2 → K))
    (hπ : Function.Surjective π) :
    Module.finrank K (LinearMap.ker π) = 21 := by
  have h := LinearMap.finrank_range_add_finrank_ker π
  have hrange : LinearMap.range π = ⊤ := LinearMap.range_eq_top.mpr hπ
  rw [hrange, finrank_top, Module.finrank_fin_fun, finrank_kerK3] at h
  have h' : 2 + Module.finrank K (LinearMap.ker π) = 2 + 21 := by
    rw [h]
  exact Nat.add_left_cancel h'

lemma direction_le_kerK3 {T : AffineSubspace K (Mat74 K)}
    (hcont : ∀ A ∈ T, A ∈ kerK3 (K := K)) :
    T.direction ≤ kerK3 (K := K) := by
  have hle : T ≤ (kerK3 (K := K)).toAffineSubspace := hcont
  have hdir := AffineSubspace.direction_le hle
  rwa [Submodule.toAffineSubspace_direction] at hdir

lemma exists_fibre_presentation_K3
    (T : AffineSubspace K (Mat74 K))
    (hcont : ∀ A ∈ T, A ∈ kerK3 (K := K))
    (hcodim : Module.finrank K (kerK3 (K := K)) - Module.finrank K T.direction = 2)
    (h0 : (0 : Mat74 K) ∉ T) :
    ∃ (π : kerK3 (K := K) →ₗ[K] (Fin 2 → K)) (b : Fin 2 → K),
      Function.Surjective π ∧ b ≠ 0 ∧
      ∀ (A : Mat74 K) (hA : A ∈ kerK3 (K := K)),
        A ∈ T ↔ π ⟨A, hA⟩ = b := by
  classical
  have hne : (T : Set (Mat74 K)).Nonempty := by
    rcases (T : Set (Mat74 K)).eq_empty_or_nonempty with hT | hT
    · exfalso
      have hdir : T.direction = ⊥ := by
        rw [AffineSubspace.direction_eq_vectorSpan, hT]
        simp only [vectorSpan_empty]
      rw [hdir, finrank_bot, finrank_kerK3] at hcodim
      norm_num at hcodim
    · exact hT
  obtain ⟨p, hpT⟩ := hne
  let V := kerK3 (K := K)
  let pV : V := ⟨p, hcont p hpT⟩
  let D : Submodule K V := T.direction.comap V.subtype
  have hDle : T.direction ≤ V := direction_le_kerK3 hcont
  have hDfin : Module.finrank K D = Module.finrank K T.direction :=
    (Submodule.comapSubtypeEquivOfLe (p := T.direction) (q := V) hDle).finrank_eq
  have hdir_le : Module.finrank K T.direction ≤ 23 := by
    have h := Submodule.finrank_mono hDle
    rw [finrank_kerK3] at h
    exact h
  have hTdir : Module.finrank K T.direction = 21 := by
    have h := hcodim
    rw [finrank_kerK3] at h
    rw [Nat.sub_eq_iff_eq_add hdir_le] at h
    rw [show (23 : ℕ) = 2 + 21 by norm_num] at h
    exact (Nat.add_left_cancel h).symm
  have hD21 : Module.finrank K D = 21 := by rw [hDfin, hTdir]
  let Q := V ⧸ D
  have hQ : Module.finrank K Q = 2 := by
    have h := Submodule.finrank_quotient_add_finrank D
    rw [hD21, finrank_kerK3] at h
    have h' : Module.finrank K Q + 21 = 2 + 21 := by
      rw [h]
    exact Nat.add_right_cancel h'
  let e : Q ≃ₗ[K] (Fin 2 → K) :=
    LinearEquiv.ofFinrankEq Q (Fin 2 → K)
      (by rw [hQ, Module.finrank_fin_fun (R := K) (n := 2)])
  let π : V →ₗ[K] (Fin 2 → K) := e.toLinearMap.comp D.mkQ
  have hπ : Function.Surjective π := by
    have h1 : Function.Surjective (D.mkQ : V → Q) :=
      LinearMap.range_eq_top.mp (Submodule.range_mkQ D)
    exact e.surjective.comp h1
  have hker : LinearMap.ker π = D := by
    change (e.toLinearMap.comp D.mkQ).ker = D
    rw [LinearMap.ker_comp, LinearMap.ker_eq_bot.mpr e.injective]
    exact Submodule.ker_mkQ D
  let b : Fin 2 → K := π pV
  have hfibre : ∀ (A : Mat74 K) (hA : A ∈ V), A ∈ T ↔ π ⟨A, hA⟩ = b := by
    intro A hA
    constructor
    · intro hAT
      have hsub : A -ᵥ p ∈ T.direction :=
        (AffineSubspace.vsub_right_mem_direction_iff_mem hpT A).mpr hAT
      rw [vsub_eq_sub] at hsub
      have hmemD : (⟨A, hA⟩ : V) - pV ∈ D := by
        rw [Submodule.mem_comap]
        exact hsub
      have hker0 : (⟨A, hA⟩ : V) - pV ∈ LinearMap.ker π := by
        rw [hker]
        exact hmemD
      have h0' : π (⟨A, hA⟩ - pV) = 0 := hker0
      have hsub' : π ⟨A, hA⟩ - π pV = 0 := by
        simpa only [map_sub] using h0'
      exact sub_eq_zero.mp hsub'
    · intro hb
      have hzero : π (⟨A, hA⟩ - pV) = 0 := by
        rw [map_sub, hb, sub_self]
      have hmemD : (⟨A, hA⟩ : V) - pV ∈ D := by
        rw [← hker, LinearMap.mem_ker]
        exact hzero
      have hmemdir : A - p ∈ T.direction := by
        have h := (Submodule.mem_comap.mp hmemD)
        simpa using h
      have hsub : A -ᵥ p ∈ T.direction := by
        rwa [vsub_eq_sub]
      exact (AffineSubspace.vsub_right_mem_direction_iff_mem hpT A).mp hsub
  have hb0 : b ≠ 0 := by
    intro hb
    have hpker : π pV = 0 := hb
    have hpD : pV ∈ D := by
      rw [← hker]
      exact hpker
    have hpd : p ∈ T.direction := by
      have h := Submodule.mem_comap.mp hpD
      simpa using h
    have hneg : (0 : Mat74 K) -ᵥ p ∈ T.direction := by
      rw [vsub_eq_sub, zero_sub]
      exact T.direction.neg_mem hpd
    have h0T : (0 : Mat74 K) ∈ T :=
      (AffineSubspace.vsub_right_mem_direction_iff_mem hpT 0).mp hneg
    exact h0 h0T
  exact ⟨π, b, hπ, hb0, hfibre⟩

/-! ## The rank-one basis inside `kerK3` -/

lemma span_K3BasisV :
    Submodule.span K (Set.range (fun k : Fin 23 =>
      (⟨K3Basis (K := K) k, K3Basis_mem_kerK3 k⟩ : kerK3 (K := K)))) = ⊤ := by
  apply le_antisymm le_top
  intro v _
  have hv : (v : Mat74 K) ∈ Submodule.span K (Set.range (K3Basis (K := K))) := by
    rw [rank_one_bases_K3.2]
    exact v.2
  rw [Submodule.mem_span_range_iff_exists_fun] at hv
  obtain ⟨c, hc⟩ := hv
  rw [Submodule.mem_span_range_iff_exists_fun]
  refine ⟨c, ?_⟩
  apply Subtype.ext
  rw [← hc]
  simp only [Submodule.coe_sum, Submodule.coe_smul, Submodule.coe_mk]

lemma span_image_K3BasisV (π : kerK3 (K := K) →ₗ[K] (Fin 2 → K))
    (hπ : Function.Surjective π) :
    Submodule.span K (Set.range (fun k : Fin 23 =>
      π (⟨K3Basis (K := K) k, K3Basis_mem_kerK3 k⟩ : kerK3 (K := K)))) = ⊤ := by
  let bV : Fin 23 → kerK3 (K := K) := fun k =>
    ⟨K3Basis k, K3Basis_mem_kerK3 k⟩
  have hmap : Submodule.map π (Submodule.span K (Set.range bV)) =
      Submodule.span K (Set.range (fun k => π (bV k))) := by
    rw [Submodule.map_span]
    congr 1
    ext y
    constructor
    · rintro ⟨_, ⟨k, rfl⟩, rfl⟩
      exact ⟨k, rfl⟩
    · rintro ⟨k, rfl⟩
      exact ⟨bV k, ⟨k, rfl⟩, rfl⟩
  rw [span_K3BasisV] at hmap
  rw [Submodule.map_top] at hmap
  rw [LinearMap.range_eq_top.mpr hπ] at hmap
  exact hmap.symm

/-! ## Choosing two rank-one matrices with independent images -/

lemma exists_indep_K3Basis_images
    (π : kerK3 (K := K) →ₗ[K] (Fin 2 → K))
    (hπ : Function.Surjective π) :
    ∃ i j : Fin 23,
      Matrix.rank (K3Basis (K := K) i) = 1 ∧
      Matrix.rank (K3Basis (K := K) j) = 1 ∧
      LinearIndependent K
        ![π (⟨K3Basis (K := K) i, K3Basis_mem_kerK3 i⟩ : kerK3 (K := K)),
          π (⟨K3Basis (K := K) j, K3Basis_mem_kerK3 j⟩ : kerK3 (K := K))] := by
  let u : Fin 23 → (Fin 2 → K) := fun k =>
    π (⟨K3Basis k, K3Basis_mem_kerK3 k⟩ : kerK3 (K := K))
  have hspan : Submodule.span K (Set.range u) = ⊤ := span_image_K3BasisV π hπ
  obtain ⟨i, j, hij⟩ := exists_indep_pair_of_span_top u hspan
  exact ⟨i, j, rank_K3Basis i, rank_K3Basis j, hij⟩

/-! ## Pairing relation consequences -/

lemma row_relation_of_indep
    (T : AffineSubspace K (Mat74 K))
    (hno1 : ¬ ∃ A ∈ T, Matrix.rank A ≤ 1)
    {w : Fin 7 → K}
    (hrow2 : ∀ A ∈ T, Matrix.rank A = 2 → w ᵥ* A = 0)
    (π : kerK3 (K := K) →ₗ[K] (Fin 2 → K))
    (b : Fin 2 → K) (hb0 : b ≠ 0)
    (hπT : ∀ (A : Mat74 K) (hA : A ∈ kerK3 (K := K)),
      A ∈ T ↔ π ⟨A, hA⟩ = b)
    {U V : kerK3 (K := K)}
    (hU1 : Matrix.rank (U : Mat74 K) = 1)
    (hV1 : Matrix.rank (V : Mat74 K) = 1)
    (hUV : LinearIndependent K ![π U, π V]) :
    ∃ a c : K, a ≠ 0 ∧ c ≠ 0 ∧
      a • (w ᵥ* (U : Mat74 K)) + c • (w ᵥ* (V : Mat74 K)) = 0 := by
  obtain ⟨a, c, hcoef⟩ := exists_coeffs_of_indep hUV
  have hne := coefficients_ne_zero_of_avoid T hno1 π b hb0 hπT hU1 hV1 hcoef
  refine ⟨a, c, hne.1, hne.2, ?_⟩
  exact pairing_row_relation (w := w) T hno1 hrow2 π b hb0 hπT hU1 hV1 hUV hcoef

lemma row_eq_zero_of_relation {x y : Fin 4 → K} {a c : K}
    (ha : a ≠ 0) (h : a • x + c • y = 0) (hy : y = 0) : x = 0 := by
  rw [hy, smul_zero, add_zero] at h
  exact (smul_eq_zero.mp h).resolve_left ha

lemma row_prop_of_relation {x y : Fin 4 → K} {a c : K}
    (ha : a ≠ 0) (hc : c ≠ 0) (h : a • x + c • y = 0) :
    ∃ μ : K, μ ≠ 0 ∧ y = μ • x := by
  refine ⟨-(c⁻¹ * a), ?_, ?_⟩
  · intro hμ
    have h0 : c⁻¹ * a = 0 := neg_eq_zero.mp hμ
    rcases mul_eq_zero.mp h0 with hc' | ha'
    · exact (inv_ne_zero hc) hc'
    · exact ha ha'
  · have h1 : c • y = -(a • x) := by
      rw [eq_neg_iff_add_eq_zero, add_comm]
      exact h
    have h2 : y = c⁻¹ • (-(a • x)) := by
      have hthis := congrArg (fun z => c⁻¹ • z) h1
      have hL : c⁻¹ • (c • y) = y := inv_smul_smul₀ hc y
      rw [hL] at hthis
      exact hthis
    have h3 : c⁻¹ • (-(a • x)) = (-(c⁻¹ * a)) • x := by
      rw [smul_neg, smul_smul, ← neg_smul]
    exact h2.trans h3

lemma row_prop_left_of_relation {x y : Fin 4 → K} {a c : K}
    (ha : a ≠ 0) (hc : c ≠ 0) (h : a • x + c • y = 0) :
    ∃ μ : K, μ ≠ 0 ∧ x = μ • y := by
  refine ⟨-(a⁻¹ * c), ?_, ?_⟩
  · intro hμ
    have h0 : a⁻¹ * c = 0 := neg_eq_zero.mp hμ
    rcases mul_eq_zero.mp h0 with h' | h'
    · exact (inv_ne_zero ha) h'
    · exact hc h'
  · have h1 : a • x = -(c • y) := by
      rw [eq_neg_iff_add_eq_zero]
      exact h
    have h2 : x = a⁻¹ • (-(c • y)) := by
      have hthis := congrArg (fun z => a⁻¹ • z) h1
      have hL : a⁻¹ • (a • x) = x := inv_smul_smul₀ ha x
      rw [hL] at hthis
      exact hthis
    have h3 : a⁻¹ • (-(c • y)) = (-(a⁻¹ * c)) • y := by
      rw [smul_neg, smul_smul, ← neg_smul]
    exact h2.trans h3

/-! ## Vanishing on `badSpan` in Case A -/

lemma badSpan_le_ker_of_generators_zero
    (π : kerK3 (K := K) →ₗ[K] (Fin 2 → K))
    (w : Fin 7 → K)
    (hgen : ∀ (A : Mat74 K) (hA : A ∈ kerK3 (K := K))
      (u : Fin 7 → K) (v : Fin 4 → K),
      A = out u v → w ⬝ᵥ u ≠ 0 → π ⟨A, hA⟩ = 0) :
    ∀ x (hx : x ∈ badSpan w), π ⟨x, badSpan_le_kerK3 w hx⟩ = 0 := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem a ha =>
      rcases ha with ⟨hA, u, v, hAeq, hdot⟩
      exact hgen a hA u v hAeq hdot
  | zero => exact map_zero π
  | add a b ha hb iha ihb =>
      have hsum : (⟨a + b, badSpan_le_kerK3 w (Submodule.add_mem _ ha hb)⟩ :
          kerK3 (K := K)) =
          (⟨a, badSpan_le_kerK3 w ha⟩ : kerK3 (K := K)) +
            (⟨b, badSpan_le_kerK3 w hb⟩ : kerK3 (K := K)) := Subtype.ext rfl
      rw [hsum, map_add, iha, ihb, add_zero]
  | smul c a ha iha =>
      have hsm : (⟨c • a, badSpan_le_kerK3 w (Submodule.smul_mem _ c ha)⟩ :
          kerK3 (K := K)) = c • (⟨a, badSpan_le_kerK3 w ha⟩ : kerK3 (K := K)) :=
        Subtype.ext rfl
      rw [hsm, map_smul, iha, smul_zero]

lemma finrank_badSpan_le_21_of_maps_zero
    (π : kerK3 (K := K) →ₗ[K] (Fin 2 → K))
    (hπ : Function.Surjective π)
    (w : Fin 7 → K)
    (hzero : ∀ v : kerK3 (K := K), (v : Mat74 K) ∈ badSpan w → π v = 0) :
    Module.finrank K (badSpan w) ≤ 21 := by
  let Wv : Submodule K (kerK3 (K := K)) :=
    (badSpan w).comap (kerK3 (K := K)).subtype
  have hle : Wv ≤ LinearMap.ker π := by
    intro v hv
    rw [LinearMap.mem_ker]
    exact hzero v (by simpa [Wv] using hv)
  have h1 : Module.finrank K Wv ≤ Module.finrank K (LinearMap.ker π) :=
    Submodule.finrank_mono hle
  rw [finrank_ker_map_fin2 π hπ] at h1
  have he := (Submodule.comapSubtypeEquivOfLe (p := badSpan w)
    (q := kerK3 (K := K)) (badSpan_le_kerK3 w)).finrank_eq
  rwa [he] at h1

lemma badSpan_le_ker_of_caseA
    (T : AffineSubspace K (Mat74 K))
    (hno1 : ¬ ∃ A ∈ T, Matrix.rank A ≤ 1)
    {w : Fin 7 → K}
    (hrow2 : ∀ A ∈ T, Matrix.rank A = 2 → w ᵥ* A = 0)
    (π : kerK3 (K := K) →ₗ[K] (Fin 2 → K))
    (b : Fin 2 → K) (hb0 : b ≠ 0)
    (hπT : ∀ (A : Mat74 K) (hA : A ∈ kerK3 (K := K)),
      A ∈ T ↔ π ⟨A, hA⟩ = b)
    {R S : kerK3 (K := K)}
    (hR1 : Matrix.rank (R : Mat74 K) = 1)
    (hS1 : Matrix.rank (S : Mat74 K) = 1)
    (hRS : LinearIndependent K ![π R, π S])
    (hwR : w ᵥ* (R : Mat74 K) = 0)
    (hwS : w ᵥ* (S : Mat74 K) = 0) :
    ∀ x (hx : x ∈ badSpan w), π ⟨x, badSpan_le_kerK3 w hx⟩ = 0 := by
  apply badSpan_le_ker_of_generators_zero π w
  intro A hA u v hAeq hdot
  set U : kerK3 (K := K) := ⟨A, hA⟩ with hUdef
  by_contra hne
  have hu : u ≠ 0 := by
    intro hu0
    apply hdot
    rw [hu0]
    exact dotProduct_zero w
  have hv : v ≠ 0 := by
    intro hv0
    apply hne
    have hA0 : A = 0 := by
      rw [hAeq]
      ext i j
      simp [out, hv0]
    have hU0 : U = 0 := Subtype.ext hA0
    rw [hU0, map_zero]
  have hU1 : Matrix.rank (U : Mat74 K) = 1 := by
    change Matrix.rank A = 1
    rw [hAeq]
    exact rank_out_eq_one u v hu hv
  have hwU_calc : w ᵥ* (U : Mat74 K) = (w ⬝ᵥ u) • v := by
    change w ᵥ* A = _
    rw [hAeq]
    exact vecMul_out w u v
  rcases exists_indep_with_pair hRS hne with hIR | hIS
  · obtain ⟨a, c, ha, hc, hrel⟩ :=
      row_relation_of_indep (T := T) (hno1 := hno1) (w := w) (hrow2 := hrow2)
        (π := π) (b := b) (hb0 := hb0) (hπT := hπT)
        (U := U) (V := R) hU1 hR1 hIR
    have hwU : w ᵥ* (U : Mat74 K) = 0 := row_eq_zero_of_relation ha hrel hwR
    rw [hwU_calc] at hwU
    have hv0 : v = 0 := (smul_eq_zero.mp hwU).resolve_left hdot
    exact hv hv0
  · obtain ⟨a, c, ha, hc, hrel⟩ :=
      row_relation_of_indep (T := T) (hno1 := hno1) (w := w) (hrow2 := hrow2)
        (π := π) (b := b) (hb0 := hb0) (hπT := hπT)
        (U := U) (V := S) hU1 hS1 hIS
    have hwU : w ᵥ* (U : Mat74 K) = 0 := row_eq_zero_of_relation ha hrel hwS
    rw [hwU_calc] at hwU
    have hv0 : v = 0 := (smul_eq_zero.mp hwU).resolve_left hdot
    exact hv hv0

/-! ## Vanishing on an arbitrary spanned subspace -/

lemma span_maps_zero {s : Set (Mat74 K)}
    (hs : ∀ A ∈ s, A ∈ kerK3 (K := K))
    (π : kerK3 (K := K) →ₗ[K] (Fin 2 → K))
    (hgen : ∀ A (hA : A ∈ s),
      π ⟨A, hs A hA⟩ = 0) :
    ∀ x (hx : x ∈ Submodule.span K s),
      π ⟨x, Submodule.span_le.mpr hs hx⟩ = 0 := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem a ha => exact hgen a ha
  | zero => exact map_zero π
  | add a b ha hb iha ihb =>
      have hsum : (⟨a + b, Submodule.span_le.mpr hs (Submodule.add_mem _ ha hb)⟩ :
          kerK3 (K := K)) =
          (⟨a, Submodule.span_le.mpr hs ha⟩ : kerK3 (K := K)) +
            (⟨b, Submodule.span_le.mpr hs hb⟩ : kerK3 (K := K)) := Subtype.ext rfl
      rw [hsum, map_add, iha, ihb, add_zero]
  | smul c a ha iha =>
      have hsm : (⟨c • a, Submodule.span_le.mpr hs (Submodule.smul_mem _ c ha)⟩ :
          kerK3 (K := K)) =
          c • (⟨a, Submodule.span_le.mpr hs ha⟩ : kerK3 (K := K)) :=
        Subtype.ext rfl
      rw [hsm, map_smul, iha, smul_zero]

lemma finrank_span_le_21_of_maps_zero
    (π : kerK3 (K := K) →ₗ[K] (Fin 2 → K))
    (hπ : Function.Surjective π)
    (s : Set (Mat74 K)) (hs : ∀ A ∈ s, A ∈ kerK3 (K := K))
    (hzero : ∀ x (hx : x ∈ Submodule.span K s),
      π ⟨x, Submodule.span_le.mpr hs hx⟩ = 0) :
    Module.finrank K (Submodule.span K s) ≤ 21 := by
  let W := Submodule.span K s
  have hWle : W ≤ kerK3 (K := K) := Submodule.span_le.mpr hs
  let Wv : Submodule K (kerK3 (K := K)) := W.comap (kerK3 (K := K)).subtype
  have hle : Wv ≤ LinearMap.ker π := by
    intro v hv
    rw [LinearMap.mem_ker]
    exact hzero v.1 (by simpa [Wv, W] using hv)
  have h1 : Module.finrank K Wv ≤ Module.finrank K (LinearMap.ker π) :=
    Submodule.finrank_mono hle
  rw [finrank_ker_map_fin2 π hπ] at h1
  have he := (Submodule.comapSubtypeEquivOfLe (p := W)
    (q := kerK3 (K := K)) hWle).finrank_eq
  rwa [he] at h1

lemma rankOneOutsideK3_le_kerK3 (v0 : Fin 4 → K) :
    ∀ A ∈ ZpdAffineA3.K3Data.rankOneOutsideK3 (K := K) v0,
      A ∈ kerK3 (K := K) := fun _ hA => hA.1

lemma outsideSpanK3_data_le_kerK3 (v0 : Fin 4 → K) :
    ZpdAffineA3.K3Data.outsideSpanK3 (K := K) v0 ≤ kerK3 (K := K) :=
  Submodule.span_le.mpr (rankOneOutsideK3_le_kerK3 v0)

lemma paper_outsideSpanK3_eq (v0 : Fin 4 → K) :
    ZpdPaperAudit.outsideSpanK3 (K := K) v0 =
      ZpdAffineA3.K3Data.outsideSpanK3 (K := K) v0 := rfl

/-! ## Case B: the outside-line span maps to zero -/

lemma outsideSpan_le_ker_of_caseB
    (T : AffineSubspace K (Mat74 K))
    (hno1 : ¬ ∃ A ∈ T, Matrix.rank A ≤ 1)
    {w : Fin 7 → K}
    (hrow2 : ∀ A ∈ T, Matrix.rank A = 2 → w ᵥ* A = 0)
    (π : kerK3 (K := K) →ₗ[K] (Fin 2 → K))
    (b : Fin 2 → K) (hb0 : b ≠ 0)
    (hπT : ∀ (A : Mat74 K) (hA : A ∈ kerK3 (K := K)),
      A ∈ T ↔ π ⟨A, hA⟩ = b)
    {i : Fin 23} (hwR : w ᵥ* (K3Basis (K := K) i) ≠ 0)
    {S : kerK3 (K := K)}
    (hS1 : Matrix.rank (S : Mat74 K) = 1)
    (hRS : LinearIndependent K
      ![π (⟨K3Basis (K := K) i, K3Basis_mem_kerK3 i⟩ : kerK3 (K := K)), π S])
    (hwS : ∃ μ : K, μ ≠ 0 ∧
      w ᵥ* (S : Mat74 K) = μ • (w ᵥ* (K3Basis (K := K) i))) :
    ∀ x (hx : x ∈ ZpdAffineA3.K3Data.outsideSpanK3 (K := K)
        (rightVector (K := K) i)),
      π ⟨x, outsideSpanK3_data_le_kerK3 (rightVector (K := K) i) hx⟩ = 0 := by
  let Ri : kerK3 (K := K) :=
    ⟨K3Basis (K := K) i, K3Basis_mem_kerK3 i⟩
  have hRi1 : Matrix.rank (Ri : Mat74 K) = 1 := rank_K3Basis i
  let v0 : Fin 4 → K := rightVector (K := K) i
  have hRfac : (Ri : Mat74 K) = out (leftVector (K := K) i) v0 :=
    K3Basis_eq_outer i
  have hwRcalc : w ᵥ* (Ri : Mat74 K) =
      (w ⬝ᵥ leftVector (K := K) i) • v0 := by
    rw [hRfac]
    exact vecMul_out w (leftVector (K := K) i) v0
  have hwRsub : w ᵥ* (Ri : Mat74 K) ≠ 0 := by
    simpa [Ri] using hwR
  apply span_maps_zero (s := ZpdAffineA3.K3Data.rankOneOutsideK3 (K := K) v0)
    (rankOneOutsideK3_le_kerK3 v0) π
  intro A hA
  rcases hA with ⟨hAker, u, v, hAeq, hu, hv, hnot⟩
  set U : kerK3 (K := K) := ⟨A, hAker⟩ with hUdef
  by_contra hne
  have hU1 : Matrix.rank (U : Mat74 K) = 1 := by
    change Matrix.rank A = 1
    rw [hAeq]
    exact rank_out_eq_one u v hu hv
  have hwUcalc : w ᵥ* (U : Mat74 K) = (w ⬝ᵥ u) • v := by
    change w ᵥ* A = _
    rw [hAeq]
    exact vecMul_out w u v
  have hmult : ∃ μ : K, μ ≠ 0 ∧ w ᵥ* (U : Mat74 K) = μ • w ᵥ* (Ri : Mat74 K) := by
    rcases exists_indep_with_pair hRS hne with hIR | hIS
    · obtain ⟨a, c, ha, hc, hrel⟩ :=
        row_relation_of_indep (T := T) (hno1 := hno1) (w := w) (hrow2 := hrow2)
          (π := π) (b := b) (hb0 := hb0) (hπT := hπT)
          (U := U) (V := Ri) hU1 hRi1 hIR
      exact row_prop_left_of_relation ha hc hrel
    · obtain ⟨a, c, ha, hc, hrel⟩ :=
        row_relation_of_indep (T := T) (hno1 := hno1) (w := w) (hrow2 := hrow2)
          (π := π) (b := b) (hb0 := hb0) (hπT := hπT)
          (U := U) (V := S) hU1 hS1 hIS
      obtain ⟨μ1, hμ1, h1⟩ := row_prop_left_of_relation ha hc hrel
      obtain ⟨μ2, hμ2, h2⟩ := hwS
      refine ⟨μ1 * μ2, mul_ne_zero hμ1 hμ2, ?_⟩
      rw [h1, h2]
      module
  obtain ⟨μ, hμ, hμeq0⟩ := hmult
  have hwU_ne : w ᵥ* (U : Mat74 K) ≠ 0 := by
    intro h0
    rw [hμeq0] at h0
    rcases smul_eq_zero.mp h0 with hμ0 | hR0
    · exact hμ hμ0
    · exact hwRsub hR0
  have haa : w ⬝ᵥ u ≠ 0 := by
    intro h0
    apply hwU_ne
    rw [hwUcalc, h0, zero_smul]
  have hμeq : (w ⬝ᵥ u) • v = μ • ((w ⬝ᵥ leftVector (K := K) i) • v0) := by
    rw [hwUcalc, hwRcalc] at hμeq0
    exact hμeq0
  have hveq : v = ((w ⬝ᵥ u)⁻¹ * (μ * (w ⬝ᵥ leftVector (K := K) i))) • v0 := by
    have h2 : (w ⬝ᵥ u)⁻¹ • ((w ⬝ᵥ u) • v) =
        (w ⬝ᵥ u)⁻¹ • (μ • ((w ⬝ᵥ leftVector (K := K) i) • v0)) := by
      rw [hμeq]
    have hL : (w ⬝ᵥ u)⁻¹ • ((w ⬝ᵥ u) • v) = v := inv_smul_smul₀ haa v
    rw [hL] at h2
    have hR : (w ⬝ᵥ u)⁻¹ • (μ • ((w ⬝ᵥ leftVector (K := K) i) • v0)) =
        ((w ⬝ᵥ u)⁻¹ * (μ * (w ⬝ᵥ leftVector (K := K) i))) • v0 := by
      module
    rw [hR] at h2
    exact h2
  exact hnot ⟨_, hveq⟩

lemma caseB_false
    (T : AffineSubspace K (Mat74 K))
    (hno1 : ¬ ∃ A ∈ T, Matrix.rank A ≤ 1)
    {w : Fin 7 → K}
    (hrow2 : ∀ A ∈ T, Matrix.rank A = 2 → w ᵥ* A = 0)
    (π : kerK3 (K := K) →ₗ[K] (Fin 2 → K))
    (hπ : Function.Surjective π)
    (b : Fin 2 → K) (hb0 : b ≠ 0)
    (hπT : ∀ (A : Mat74 K) (hA : A ∈ kerK3 (K := K)),
      A ∈ T ↔ π ⟨A, hA⟩ = b)
    {i : Fin 23} (hwR : w ᵥ* (K3Basis (K := K) i) ≠ 0)
    {S : kerK3 (K := K)}
    (hS1 : Matrix.rank (S : Mat74 K) = 1)
    (hRS : LinearIndependent K
      ![π (⟨K3Basis (K := K) i, K3Basis_mem_kerK3 i⟩ : kerK3 (K := K)), π S])
    (hwS : ∃ μ : K, μ ≠ 0 ∧
      w ᵥ* (S : Mat74 K) = μ • (w ᵥ* (K3Basis (K := K) i))) : False := by
  let v0 : Fin 4 → K := rightVector (K := K) i
  have hmap := outsideSpan_le_ker_of_caseB T hno1 hrow2 π b hb0 hπT
    hwR hS1 hRS hwS
  have hzero := span_maps_zero
    (s := ZpdAffineA3.K3Data.rankOneOutsideK3 (K := K) v0)
    (rankOneOutsideK3_le_kerK3 v0) π
    (fun A hA => hmap A (Submodule.subset_span hA))
  have hle21 : Module.finrank K (ZpdAffineA3.K3Data.outsideSpanK3 (K := K) v0) ≤ 21 :=
    finrank_span_le_21_of_maps_zero π hπ _ (rankOneOutsideK3_le_kerK3 v0) hzero
  have hge22 : 22 ≤ Module.finrank K (ZpdAffineA3.K3Data.outsideSpanK3 (K := K) v0) :=
    ZpdAffineA3.K3Data.outside_line_K3 v0 (rightVector_ne_zero i)
  have hle : 22 ≤ 21 := le_trans hge22 hle21
  exact (by norm_num : ¬ (22 : ℕ) ≤ 21) hle

/-! ## Outer products, linear sections and the final contradiction pattern -/

lemma rank_out_le_one (u : Fin 7 → K) (v : Fin 4 → K) :
    Matrix.rank (out (K := K) u v) ≤ 1 := by
  by_cases hu : u = 0
  · have h0 : out (K := K) u v = 0 := by
      rw [hu]
      ext i j
      simp [out]
    rw [h0, Matrix.rank_zero]
    norm_num
  · by_cases hv : v = 0
    · have h0 : out (K := K) u v = 0 := by
        rw [hv]
        ext i j
        simp [out]
      rw [h0, Matrix.rank_zero]
      norm_num
    · rw [rank_out_eq_one u v hu hv]

lemma rank_out_add_out_le_two (u u' : Fin 7 → K) (v v' : Fin 4 → K) :
    Matrix.rank (out (K := K) u v + out (K := K) u' v') ≤ 2 := by
  have h := ZpdAffineRankA4.rank_add_le (out (K := K) u v) (out (K := K) u' v')
  have h1 := rank_out_le_one u v
  have h2 := rank_out_le_one u' v'
  calc Matrix.rank (out (K := K) u v + out (K := K) u' v')
      ≤ Matrix.rank (out (K := K) u v) + Matrix.rank (out (K := K) u' v') := h
    _ ≤ 1 + 1 := Nat.add_le_add h1 h2
    _ = 2 := by norm_num

noncomputable def outLeft (v : Fin 4 → K) :
    (Fin 7 → K) →ₗ[K] Mat74 K where
  toFun u := out (K := K) u v
  map_add' u₁ u₂ := by
    ext i j
    simp only [out_apply, Matrix.add_apply, Pi.add_apply, add_mul]
  map_smul' c u := by
    ext i j
    simp only [out_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

lemma factor_through_section {m : ℕ}
    (π : kerK3 (K := K) →ₗ[K] (Fin 2 → K))
    (hπ : Function.Surjective π)
    (φ : kerK3 (K := K) →ₗ[K] (Fin m → K))
    (sec : (Fin m → K) →ₗ[K] kerK3 (K := K))
    (hsec : ∀ q, φ (sec q) = q)
    (hker : ∀ v : kerK3 (K := K), φ v = 0 → π v = 0) :
    ∃ ψ : (Fin m → K) →ₗ[K] (Fin 2 → K),
      (∀ v : kerK3 (K := K), ψ (φ v) = π v) ∧ Function.Surjective ψ := by
  let ψ : (Fin m → K) →ₗ[K] (Fin 2 → K) := π.comp sec
  have hψ : ∀ v : kerK3 (K := K), ψ (φ v) = π v := by
    intro v
    have hmem : v - sec (φ v) ∈ LinearMap.ker φ := by
      rw [LinearMap.mem_ker, map_sub, hsec]
      abel
    have h0 : π (v - sec (φ v)) = 0 := hker _ hmem
    rw [map_sub] at h0
    have := sub_eq_zero.mp h0
    change π (sec (φ v)) = π v
    exact this.symm
  refine ⟨ψ, hψ, ?_⟩
  intro y
  obtain ⟨v, hv⟩ := hπ y
  exact ⟨φ v, by rw [show ψ (φ v) = π v from hψ v, hv]⟩

lemma contradiction_of_matrix
    (T : AffineSubspace K (Mat74 K))
    (hno1 : ¬ ∃ A ∈ T, Matrix.rank A ≤ 1)
    {w : Fin 7 → K}
    (hrow2 : ∀ A ∈ T, Matrix.rank A = 2 → w ᵥ* A = 0)
    (A : Mat74 K) (hAT : A ∈ T)
    (hrank : Matrix.rank A ≤ 2) (hwA : w ᵥ* A ≠ 0) : False := by
  by_cases h1 : Matrix.rank A ≤ 1
  · exact hno1 ⟨A, hAT, h1⟩
  · have hge : 2 ≤ Matrix.rank A := Nat.succ_le_of_lt (Nat.lt_of_not_le h1)
    have h2 : Matrix.rank A = 2 := le_antisymm hrank hge
    exact hwA (hrow2 A hAT h2)

/-! ## Special case A1: the column-0 projection -/

noncomputable def vcoord {m : ℕ} (i : Fin m) (j : Fin 7) :
    (Fin m → K) →ₗ[K] (Fin 7 → K) where
  toFun q := q i • Pi.single j (1 : K)
  map_add' p q := by
    ext k
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul]
  map_smul' c p := by
    ext k
    simp [Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_comm]

lemma vcoord_apply {m : ℕ} (i : Fin m) (j : Fin 7) (q : Fin m → K) (k : Fin 7) :
    vcoord (K := K) i j q k = if k = j then q i else 0 := by
  by_cases hk : k = j
  · subst hk
    simp [vcoord, Pi.smul_apply, smul_eq_mul, LinearMap.coe_mk, AddHom.coe_mk]
  · simp [vcoord, Pi.smul_apply, smul_eq_mul, LinearMap.coe_mk, AddHom.coe_mk, hk]

noncomputable def kerRestrict {m : ℕ} (f : (Fin m → K) →ₗ[K] Mat74 K)
    (hf : ∀ q, f q ∈ kerK3 (K := K)) : (Fin m → K) →ₗ[K] kerK3 (K := K) where
  toFun q := ⟨f q, hf q⟩
  map_add' p q := Subtype.ext (f.map_add p q)
  map_smul' c p := Subtype.ext (f.map_smul c p)

noncomputable def phi1 : kerK3 (K := K) →ₗ[K] (Fin 5 → K) where
  toFun M := ![M.1 2 0, M.1 3 0, M.1 4 0, M.1 5 0, M.1 6 0]
  map_add' M N := by
    ext j
    fin_cases j <;> simp
  map_smul' c M := by
    ext j
    fin_cases j <;> simp

noncomputable def a1Vec0 : (Fin 5 → K) →ₗ[K] (Fin 7 → K) :=
  vcoord (K := K) 0 2 + vcoord 1 3 + vcoord 2 4 + vcoord 3 5 + vcoord 4 6

noncomputable def a1Vec1Lin : (Fin 5 → K) →ₗ[K] (Fin 7 → K) :=
  -(vcoord (K := K) 0 5) - vcoord 1 6

noncomputable def a1Lin0 : (Fin 5 → K) →ₗ[K] Mat74 K :=
  (outLeft (e4v 0)).comp (a1Vec0 (K := K)) +
    (outLeft (e4v 1)).comp (a1Vec1Lin (K := K))

lemma a1Vec0_apply (q : Fin 5 → K) (k : Fin 7) :
    a1Vec0 (K := K) q k =
      (if k = 2 then q 0 else 0) + (if k = 3 then q 1 else 0) +
        (if k = 4 then q 2 else 0) + (if k = 5 then q 3 else 0) +
          (if k = 6 then q 4 else 0) := by
  simp [a1Vec0, vcoord_apply, add_assoc]

lemma a1Vec1Lin_apply (q : Fin 5 → K) (k : Fin 7) :
    a1Vec1Lin (K := K) q k =
      - (if k = 5 then q 0 else 0) - (if k = 6 then q 1 else 0) := by
  simp [a1Vec1Lin, vcoord_apply]

lemma a1Lin0_mem_kerK3 (q : Fin 5 → K) :
    a1Lin0 (K := K) q ∈ kerK3 (K := K) := by
  rw [mem_kerK3_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [a1Lin0, a1Vec0_apply, a1Vec1Lin_apply, outLeft, out_apply, e4v,
      Pi.single_apply]

lemma phi1_a1Lin0 (q : Fin 5 → K) :
    phi1 (K := K) ⟨a1Lin0 (K := K) q, a1Lin0_mem_kerK3 (K := K) q⟩ = q := by
  ext j
  fin_cases j <;>
    simp [phi1, a1Lin0, a1Vec0_apply, a1Vec1Lin_apply, outLeft, out_apply, e4v,
      Pi.single_apply]

noncomputable def a1Sec : (Fin 5 → K) →ₗ[K] kerK3 (K := K) :=
  kerRestrict (a1Lin0 (K := K)) (a1Lin0_mem_kerK3 (K := K))

lemma phi1_a1Sec (q : Fin 5 → K) :
    phi1 (K := K) (a1Sec (K := K) q) = q :=
  phi1_a1Lin0 (K := K) q

noncomputable def a1Vec1Par (α β : K) (q : Fin 5 → K) : Fin 7 → K :=
  a1Vec1Lin (K := K) q + α • e7v 0 + β • e7v 1

lemma a1Vec1Par_apply (α β : K) (q : Fin 5 → K) (k : Fin 7) :
    a1Vec1Par (K := K) α β q k =
      - (if k = 5 then q 0 else 0) - (if k = 6 then q 1 else 0) +
        (if k = 0 then α else 0) + (if k = 1 then β else 0) := by
  simp [a1Vec1Par, a1Vec1Lin_apply, e7v, Pi.single_apply, Pi.smul_apply,
    smul_eq_mul, add_assoc]

noncomputable def a1Mat (α β : K) (q : Fin 5 → K) : Mat74 K :=
  out (K := K) (a1Vec0 (K := K) q) (e4v 0) +
    out (K := K) (a1Vec1Par (K := K) α β q) (e4v 1)

lemma a1Mat_mem_kerK3 (α β : K) (q : Fin 5 → K) :
    a1Mat (K := K) α β q ∈ kerK3 (K := K) := by
  rw [mem_kerK3_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [a1Mat, a1Vec0_apply, a1Vec1Par_apply, out_apply, e4v, e7v,
      Pi.single_apply]

lemma phi1_a1Mat (α β : K) (q : Fin 5 → K) :
    phi1 (K := K) ⟨a1Mat (K := K) α β q, a1Mat_mem_kerK3 (K := K) α β q⟩ = q := by
  ext j
  fin_cases j <;>
    simp [phi1, a1Mat, a1Vec0_apply, a1Vec1Par_apply, out_apply, e4v, e7v,
      Pi.single_apply]

lemma a1Mat_rank_le_two (α β : K) (q : Fin 5 → K) :
    Matrix.rank (a1Mat (K := K) α β q) ≤ 2 :=
  rank_out_add_out_le_two (a1Vec0 (K := K) q) (a1Vec1Par (K := K) α β q)
    (e4v 0) (e4v 1)

lemma a1Mat_vecMul (α β : K) (q : Fin 5 → K) (w : Fin 7 → K) :
    w ᵥ* a1Mat (K := K) α β q =
      (w ⬝ᵥ a1Vec0 (K := K) q) • e4v (0 : Fin 4) +
        (w ⬝ᵥ a1Vec1Par (K := K) α β q) • e4v (1 : Fin 4) := by
  rw [a1Mat, Matrix.vecMul_add, vecMul_out, vecMul_out]

/-! ## The A1 combinatorial kernel inclusion -/

lemma goodAt_A1_lines {w : Fin 7 → K} (h01 : w 0 ≠ 0 ∨ w 1 ≠ 0)
    {r : Fin 6} (hr : r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 5) :
    goodAt w (lineRep (K := K) r) := by
  rcases h01 with h0 | h1
  · refine ⟨Pi.single 0 1, ?_, ?_⟩
    · rcases hr with rfl | rfl | rfl | rfl <;>
        simp [mem_Uv_iff, lineRep, e4v, Pi.single_apply]
    · rw [dotProduct_single_one]
      exact h0
  · refine ⟨Pi.single 1 1, ?_, ?_⟩
    · rcases hr with rfl | rfl | rfl | rfl <;>
        simp [mem_Uv_iff, lineRep, e4v, Pi.single_apply]
    · rw [dotProduct_single_one]
      exact h1

lemma rightIndex_good_A1 {k : Fin 23}
    (hk : k ∉ ({12, 14, 17, 20, 21} : Finset (Fin 23))) :
    rightIndex k = 1 ∨ rightIndex k = 2 ∨ rightIndex k = 3 ∨ rightIndex k = 5 := by
  fin_cases k <;> simp [rightIndex] at hk ⊢

lemma ker_phi1_le_badSpan {w : Fin 7 → K} (h : SpecialA1 w) (hw : w ≠ 0) :
    ∀ v : kerK3 (K := K), phi1 v = 0 → (v : Mat74 K) ∈ badSpan w := by
  have h01 : w 0 ≠ 0 ∨ w 1 ≠ 0 := by
    by_contra hc
    push_neg at hc
    apply hw
    funext i
    fin_cases i <;>
      simp [h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2, hc.1, hc.2]
  intro v hv
  have h20 : v.1 2 0 = 0 := by
    have hh := congrFun hv 0
    simpa [phi1] using hh
  have h30 : v.1 3 0 = 0 := by
    have hh := congrFun hv 1
    simpa [phi1] using hh
  have h40 : v.1 4 0 = 0 := by
    have hh := congrFun hv 2
    simpa [phi1] using hh
  have h50 : v.1 5 0 = 0 := by
    have hh := congrFun hv 3
    simpa [phi1] using hh
  have h60 : v.1 6 0 = 0 := by
    have hh := congrFun hv 4
    simpa [phi1] using hh
  have hsum := sum_K3Coeff_smul_K3Basis (K := K) (v : Mat74 K) v.2
  rw [← hsum]
  apply Submodule.sum_mem
  intro k _
  by_cases hk : k ∈ ({12, 14, 17, 20, 21} : Finset (Fin 23))
  · have hcoef : K3Coeff (K := K) (v : Mat74 K) k = 0 := by
      have hk' : k = 12 ∨ k = 14 ∨ k = 17 ∨ k = 20 ∨ k = 21 := by
        simpa using hk
      rcases hk' with rfl | rfl | rfl | rfl | rfl
      all_goals simp [K3Coeff, h20, h30, h40, h50, h60]
    rw [hcoef, zero_smul]
    exact Submodule.zero_mem _
  · apply Submodule.smul_mem
    apply K3Basis_mem_badSpan_of_goodLine
    exact goodAt_A1_lines h01 (rightIndex_good_A1 hk)

lemma specialA1_contradiction
    (T : AffineSubspace K (Mat74 K))
    (hno1 : ¬ ∃ A ∈ T, Matrix.rank A ≤ 1)
    {w : Fin 7 → K} (hw : SpecialA1 w) (hwne : w ≠ 0)
    (hrow2 : ∀ A ∈ T, Matrix.rank A = 2 → w ᵥ* A = 0)
    (π : kerK3 (K := K) →ₗ[K] (Fin 2 → K))
    (hπ : Function.Surjective π)
    (b : Fin 2 → K) (hb0 : b ≠ 0)
    (hπT : ∀ (A : Mat74 K) (hA : A ∈ kerK3 (K := K)),
      A ∈ T ↔ π ⟨A, hA⟩ = b)
    (hbad : ∀ v : kerK3 (K := K), (v : Mat74 K) ∈ badSpan w → π v = 0) :
    False := by
  have h01 : w 0 ≠ 0 ∨ w 1 ≠ 0 := by
    by_contra hc
    push_neg at hc
    apply hwne
    funext i
    fin_cases i <;>
      simp [hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1, hw.2.2.2.2, hc.1, hc.2]
  have hker : ∀ v : kerK3 (K := K), phi1 v = 0 → π v = 0 := by
    intro v hv
    exact hbad v (ker_phi1_le_badSpan hw hwne v hv)
  obtain ⟨ψ, hψ, hψsurj⟩ :=
    factor_through_section π hπ phi1 (a1Sec (K := K)) (phi1_a1Sec (K := K)) hker
  obtain ⟨q, hq⟩ := hψsurj b
  obtain ⟨α, β, hαβ⟩ : ∃ α β : K, w 0 * α + w 1 * β ≠ 0 := by
    rcases h01 with h0 | h1
    · refine ⟨1, 0, ?_⟩
      simpa using h0
    · refine ⟨0, 1, ?_⟩
      simpa using h1
  let A : Mat74 K := a1Mat (K := K) α β q
  have hAker : A ∈ kerK3 (K := K) := a1Mat_mem_kerK3 (K := K) α β q
  have hφA : phi1 (K := K) ⟨A, hAker⟩ = q := phi1_a1Mat (K := K) α β q
  have hdiff : (⟨A, hAker⟩ : kerK3 (K := K)) - a1Sec (K := K) q ∈
      LinearMap.ker (phi1 (K := K)) := by
    rw [LinearMap.mem_ker, map_sub, hφA, phi1_a1Sec]
    abel
  have hπdiff : π (⟨A, hAker⟩ - a1Sec (K := K) q) = 0 := hker _ hdiff
  have hπA : π ⟨A, hAker⟩ = b := by
    rw [map_sub] at hπdiff
    have heq : π ⟨A, hAker⟩ = π (a1Sec (K := K) q) := sub_eq_zero.mp hπdiff
    rw [heq, ← hψ (a1Sec (K := K) q), phi1_a1Sec, hq]
  have hAT : A ∈ T := (hπT A hAker).mpr hπA
  have hdot0 : w ⬝ᵥ a1Vec0 (K := K) q = 0 := by
    rw [dotProduct, Fin.sum_univ_seven]
    simp [a1Vec0_apply, hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1, hw.2.2.2.2]
  have hdot1 : w ⬝ᵥ a1Vec1Par (K := K) α β q = w 0 * α + w 1 * β := by
    rw [dotProduct, Fin.sum_univ_seven]
    simp [a1Vec1Par_apply, hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1,
      hw.2.2.2.2]
  have hwA : w ᵥ* A ≠ 0 := by
    rw [show A = a1Mat (K := K) α β q from rfl, a1Mat_vecMul, hdot0, hdot1,
      zero_smul, zero_add]
    intro h0
    have h2 := congrFun h0 1
    simp [e4v, Pi.single_apply] at h2
    exact hαβ h2
  exact contradiction_of_matrix T hno1 hrow2 A hAT
    (a1Mat_rank_le_two (K := K) α β q) hwA

/-! ## Special case A2: the column-3 projection -/

noncomputable def phi2 : kerK3 (K := K) →ₗ[K] (Fin 6 → K) where
  toFun M := ![M.1 0 3, M.1 1 3, M.1 2 3, M.1 3 3, M.1 5 3, M.1 6 3]
  map_add' M N := by
    ext j
    fin_cases j <;> simp
  map_smul' c M := by
    ext j
    fin_cases j <;> simp

noncomputable def a2Vec : (Fin 6 → K) →ₗ[K] (Fin 7 → K) :=
  vcoord (K := K) 0 0 + vcoord 1 1 + vcoord 2 2 + vcoord 3 3 +
    vcoord 4 5 + vcoord 5 6

lemma a2Vec_apply (q : Fin 6 → K) (k : Fin 7) :
    a2Vec (K := K) q k =
      (if k = 0 then q 0 else 0) + (if k = 1 then q 1 else 0) +
        (if k = 2 then q 2 else 0) + (if k = 3 then q 3 else 0) +
          (if k = 5 then q 4 else 0) + (if k = 6 then q 5 else 0) := by
  simp [a2Vec, vcoord_apply, add_assoc]

noncomputable def a2Lin (i : Fin 6) : (Fin 6 → K) →ₗ[K] Mat74 K :=
  (outLeft (e4v 3)).comp (a2Vec (K := K)) +
    (outLeft (e4v 1)).comp (vcoord (K := K) i 4)

lemma a2Lin_mem_kerK3 (i : Fin 6) (q : Fin 6 → K) :
    a2Lin (K := K) i q ∈ kerK3 (K := K) := by
  rw [mem_kerK3_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [a2Lin, a2Vec_apply, vcoord_apply, outLeft, out_apply, e4v, Pi.single_apply]

lemma phi2_a2Lin (i : Fin 6) (q : Fin 6 → K) :
    phi2 (K := K) ⟨a2Lin (K := K) i q, a2Lin_mem_kerK3 (K := K) i q⟩ = q := by
  ext j
  fin_cases j <;>
    simp [phi2, a2Lin, a2Vec_apply, vcoord_apply, outLeft, out_apply, e4v,
      Pi.single_apply]

noncomputable def a2Sec : (Fin 6 → K) →ₗ[K] kerK3 (K := K) :=
  kerRestrict (a2Lin (K := K) 0) (a2Lin_mem_kerK3 (K := K) 0)

lemma phi2_a2Sec (q : Fin 6 → K) :
    phi2 (K := K) (a2Sec (K := K) q) = q :=
  phi2_a2Lin (K := K) 0 q

lemma a2Lin_rank_le_two (i : Fin 6) (q : Fin 6 → K) :
    Matrix.rank (a2Lin (K := K) i q) ≤ 2 := by
  change Matrix.rank (out (a2Vec (K := K) q) (e4v 3) +
    out (vcoord (K := K) i 4 q) (e4v 1)) ≤ 2
  exact rank_out_add_out_le_two _ _ _ _

lemma a2Lin_vecMul (i : Fin 6) (q : Fin 6 → K) (w : Fin 7 → K) :
    w ᵥ* a2Lin (K := K) i q =
      (w ⬝ᵥ a2Vec (K := K) q) • e4v (3 : Fin 4) +
        (w ⬝ᵥ vcoord (K := K) i 4 q) • e4v (1 : Fin 4) := by
  change w ᵥ* (out (a2Vec q) (e4v 3) + out (vcoord i 4 q) (e4v 1)) = _
  rw [Matrix.vecMul_add, vecMul_out, vecMul_out]

lemma goodAt_A2_lines {w : Fin 7 → K} (h : SpecialA2 w) (hw4 : w 4 ≠ 0)
    {r : Fin 6} (hr : r = 0 ∨ r = 1 ∨ r = 4 ∨ r = 5) :
    goodAt w (lineRep (K := K) r) := by
  have hw3 : w 3 = 0 := h.2.2.2.1
  have hw6 : w 6 = 0 := h.2.2.2.2.2
  rcases hr with rfl | rfl | rfl | rfl
  · refine ⟨Pi.single 4 1, ?_, ?_⟩
    · simp [mem_Uv_iff, lineRep, e4v, Pi.single_apply]
    · rw [dotProduct_single_one]
      exact hw4
  · refine ⟨Pi.single 4 1, ?_, ?_⟩
    · simp [mem_Uv_iff, lineRep, e4v, Pi.single_apply]
    · rw [dotProduct_single_one]
      exact hw4
  · refine ⟨Pi.single 4 1, ?_, ?_⟩
    · simp [mem_Uv_iff, lineRep, e4v, Pi.single_apply]
    · rw [dotProduct_single_one]
      exact hw4
  · refine ⟨Pi.single 4 1 - Pi.single 6 1, ?_, ?_⟩
    · simp [mem_Uv_iff, lineRep, e4v, Pi.single_apply]
    · rw [dotProduct_sub, dotProduct_single_one, dotProduct_single_one, hw6,
        sub_zero]
      exact hw4

lemma goodAt_A2_0 {w : Fin 7 → K} (h : SpecialA2 w) (hw4 : w 4 ≠ 0) :
    goodAt w (lineRep (K := K) 0) := goodAt_A2_lines h hw4 (Or.inl rfl)

lemma goodAt_A2_1 {w : Fin 7 → K} (h : SpecialA2 w) (hw4 : w 4 ≠ 0) :
    goodAt w (lineRep (K := K) 1) := goodAt_A2_lines h hw4 (Or.inr (Or.inl rfl))

lemma goodAt_A2_4 {w : Fin 7 → K} (h : SpecialA2 w) (hw4 : w 4 ≠ 0) :
    goodAt w (lineRep (K := K) 4) :=
  goodAt_A2_lines h hw4 (Or.inr (Or.inr (Or.inl rfl)))

lemma goodAt_A2_5 {w : Fin 7 → K} (h : SpecialA2 w) (hw4 : w 4 ≠ 0) :
    goodAt w (lineRep (K := K) 5) :=
  goodAt_A2_lines h hw4 (Or.inr (Or.inr (Or.inr rfl)))

lemma goodAt_A2_vH {w : Fin 7 → K} (h : SpecialA2 w) (hw4 : w 4 ≠ 0) :
    goodAt w (vH (K := K)) := by
  refine ⟨Pi.single 4 1 - Pi.single 3 1, mem_Uv_vH_e3e4 (K := K), ?_⟩
  rw [dotProduct_sub, dotProduct_single_one, dotProduct_single_one,
    h.2.2.2.1, sub_zero]
  exact hw4

lemma out_mem_badSpan_of_Uv {w : Fin 7 → K} {v : Fin 4 → K} {u : Fin 7 → K}
    (hgood : goodAt w v) (hu : u ∈ Uv v) : out u v ∈ badSpan w :=
  out_mem_badSpan_of_goodAt hgood ((mem_Uv_iff_out_mem_kerK3 v u).mp hu)

lemma K3Basis1_mem_badSpan_A2 {w : Fin 7 → K} (h : SpecialA2 w) (hw4 : w 4 ≠ 0) :
    K3Basis (K := K) 1 ∈ badSpan w := by
  have hout : out (e7v (0 : Fin 7)) (lineRep (K := K) 5) ∈ badSpan w :=
    out_mem_badSpan_of_Uv (goodAt_A2_5 h hw4)
      (by simp [mem_Uv_lineRep5, e7v, Pi.single_apply])
  have hk : K3Basis (K := K) 0 ∈ badSpan w := by
    apply K3Basis_mem_badSpan_of_goodLine
    simpa [rightIndex] using goodAt_A2_1 h hw4
  have hsub := (badSpan w).sub_mem hout hk
  convert hsub using 1
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [K3Basis, matE74, lineRep, out_apply, e7v, e4v, Pi.single_apply]

lemma K3Basis4_mem_badSpan_A2 {w : Fin 7 → K} (h : SpecialA2 w) (hw4 : w 4 ≠ 0) :
    K3Basis (K := K) 4 ∈ badSpan w := by
  have hout : out (e7v (1 : Fin 7)) (lineRep (K := K) 5) ∈ badSpan w :=
    out_mem_badSpan_of_Uv (goodAt_A2_5 h hw4)
      (by simp [mem_Uv_lineRep5, e7v, Pi.single_apply])
  have hk : K3Basis (K := K) 3 ∈ badSpan w := by
    apply K3Basis_mem_badSpan_of_goodLine
    simpa [rightIndex] using goodAt_A2_1 h hw4
  have hsub := (badSpan w).sub_mem hout hk
  convert hsub using 1
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [K3Basis, matE74, lineRep, out_apply, e7v, e4v, Pi.single_apply]

lemma K3Basis7_mem_badSpan_A2 {w : Fin 7 → K} (h : SpecialA2 w) (hw4 : w 4 ≠ 0) :
    K3Basis (K := K) 7 ∈ badSpan w := by
  have hout : out (e7v (2 : Fin 7)) (lineRep (K := K) 5) ∈ badSpan w :=
    out_mem_badSpan_of_Uv (goodAt_A2_5 h hw4)
      (by simp [mem_Uv_lineRep5, e7v, Pi.single_apply])
  have hk : K3Basis (K := K) 6 ∈ badSpan w := by
    apply K3Basis_mem_badSpan_of_goodLine
    simpa [rightIndex] using goodAt_A2_1 h hw4
  have hsub := (badSpan w).sub_mem hout hk
  convert hsub using 1
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [K3Basis, matE74, lineRep, out_apply, e7v, e4v, Pi.single_apply]

lemma K3Basis10_mem_badSpan_A2 {w : Fin 7 → K} (h : SpecialA2 w) (hw4 : w 4 ≠ 0) :
    K3Basis (K := K) 10 ∈ badSpan w := by
  have hout : out (e7v (3 : Fin 7)) (lineRep (K := K) 5) ∈ badSpan w :=
    out_mem_badSpan_of_Uv (goodAt_A2_5 h hw4)
      (by simp [mem_Uv_lineRep5, e7v, Pi.single_apply])
  have hk : K3Basis (K := K) 9 ∈ badSpan w := by
    apply K3Basis_mem_badSpan_of_goodLine
    simpa [rightIndex] using goodAt_A2_1 h hw4
  have hsub := (badSpan w).sub_mem hout hk
  convert hsub using 1
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [K3Basis, matE74, lineRep, out_apply, e7v, e4v, Pi.single_apply]

lemma K3Basis15_mem_badSpan_A2 {w : Fin 7 → K} (h : SpecialA2 w) (hw4 : w 4 ≠ 0) :
    K3Basis (K := K) 15 ∈ badSpan w := by
  have hout : out (e7v (5 : Fin 7)) (vH (K := K)) ∈ badSpan w :=
    out_mem_badSpan_of_Uv (goodAt_A2_vH h hw4)
      (by simp [mem_Uv_iff, vH, e4v, e7v, Pi.single_apply])
  have hk : K3Basis (K := K) 14 ∈ badSpan w := by
    apply K3Basis_mem_badSpan_of_goodLine
    simpa [rightIndex] using goodAt_A2_0 h hw4
  have hsub := (badSpan w).sub_mem hout hk
  convert hsub using 1
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [K3Basis, matE74, vH, out_apply, e7v, e4v, Pi.single_apply]

lemma K3Basis18_mem_badSpan_A2 {w : Fin 7 → K} (h : SpecialA2 w) (hw4 : w 4 ≠ 0) :
    K3Basis (K := K) 18 ∈ badSpan w := by
  have hout : out (e7v (6 : Fin 7)) (vH (K := K)) ∈ badSpan w :=
    out_mem_badSpan_of_Uv (goodAt_A2_vH h hw4)
      (by simp [mem_Uv_iff, vH, e4v, e7v, Pi.single_apply])
  have hk : K3Basis (K := K) 17 ∈ badSpan w := by
    apply K3Basis_mem_badSpan_of_goodLine
    simpa [rightIndex] using goodAt_A2_0 h hw4
  have hsub := (badSpan w).sub_mem hout hk
  convert hsub using 1
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [K3Basis, matE74, vH, out_apply, e7v, e4v, Pi.single_apply]

lemma rightIndex_A2_cases {k : Fin 23}
    (hk : k ∉ ({2, 5, 8, 11, 16, 19} : Finset (Fin 23))) :
    rightIndex k = 0 ∨ rightIndex k = 1 ∨ rightIndex k = 4 ∨ rightIndex k = 5 ∨
      k = 1 ∨ k = 4 ∨ k = 7 ∨ k = 10 ∨ k = 15 ∨ k = 18 := by
  fin_cases k <;> simp [rightIndex, Finset.mem_insert, Finset.mem_singleton] at hk ⊢

lemma K3Basis_mem_badSpan_of_SpecialA2 {w : Fin 7 → K} (h : SpecialA2 w)
    (hw4 : w 4 ≠ 0) :
    ∀ k : Fin 23, k ∉ ({2, 5, 8, 11, 16, 19} : Finset (Fin 23)) →
      K3Basis (K := K) k ∈ badSpan w := by
  intro k hk
  rcases rightIndex_A2_cases hk with hr | hr | hr | hr | rfl | rfl | rfl | rfl | rfl | rfl
  · apply K3Basis_mem_badSpan_of_goodLine
    rw [hr]
    exact goodAt_A2_0 h hw4
  · apply K3Basis_mem_badSpan_of_goodLine
    rw [hr]
    exact goodAt_A2_1 h hw4
  · apply K3Basis_mem_badSpan_of_goodLine
    rw [hr]
    exact goodAt_A2_4 h hw4
  · apply K3Basis_mem_badSpan_of_goodLine
    rw [hr]
    exact goodAt_A2_5 h hw4
  · exact K3Basis1_mem_badSpan_A2 h hw4
  · exact K3Basis4_mem_badSpan_A2 h hw4
  · exact K3Basis7_mem_badSpan_A2 h hw4
  · exact K3Basis10_mem_badSpan_A2 h hw4
  · exact K3Basis15_mem_badSpan_A2 h hw4
  · exact K3Basis18_mem_badSpan_A2 h hw4

lemma ker_phi2_le_badSpan {w : Fin 7 → K} (h : SpecialA2 w) (hw : w ≠ 0) :
    ∀ v : kerK3 (K := K), phi2 v = 0 → (v : Mat74 K) ∈ badSpan w := by
  have hw4 : w 4 ≠ 0 := by
    intro h4
    apply hw
    funext i
    fin_cases i <;>
      simp [h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2, h4]
  intro v hv
  have h03 : v.1 0 3 = 0 := by
    have hh := congrFun hv 0
    simpa [phi2] using hh
  have h13 : v.1 1 3 = 0 := by
    have hh := congrFun hv 1
    simpa [phi2] using hh
  have h23 : v.1 2 3 = 0 := by
    have hh := congrFun hv 2
    simpa [phi2] using hh
  have h33 : v.1 3 3 = 0 := by
    have hh := congrFun hv 3
    simpa [phi2] using hh
  have h53 : v.1 5 3 = 0 := by
    have hh := congrFun hv 4
    simpa [phi2] using hh
  have h63 : v.1 6 3 = 0 := by
    have hh := congrFun hv 5
    simpa [phi2] using hh
  have hsum := sum_K3Coeff_smul_K3Basis (K := K) (v : Mat74 K) v.2
  rw [← hsum]
  apply Submodule.sum_mem
  intro k _
  by_cases hk : k ∈ ({2, 5, 8, 11, 16, 19} : Finset (Fin 23))
  · have hcoef : K3Coeff (K := K) (v : Mat74 K) k = 0 := by
      have hk' : k = 2 ∨ k = 5 ∨ k = 8 ∨ k = 11 ∨ k = 16 ∨ k = 19 := by
        simpa using hk
      rcases hk' with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals simp [K3Coeff, h03, h13, h23, h33, h53, h63]
    rw [hcoef, zero_smul]
    exact Submodule.zero_mem _
  · exact Submodule.smul_mem _ _
      (K3Basis_mem_badSpan_of_SpecialA2 h hw4 k hk)

lemma specialA2_contradiction
    (T : AffineSubspace K (Mat74 K))
    (hno1 : ¬ ∃ A ∈ T, Matrix.rank A ≤ 1)
    {w : Fin 7 → K} (hw : SpecialA2 w) (hwne : w ≠ 0)
    (hrow2 : ∀ A ∈ T, Matrix.rank A = 2 → w ᵥ* A = 0)
    (π : kerK3 (K := K) →ₗ[K] (Fin 2 → K))
    (hπ : Function.Surjective π)
    (b : Fin 2 → K) (hb0 : b ≠ 0)
    (hπT : ∀ (A : Mat74 K) (hA : A ∈ kerK3 (K := K)),
      A ∈ T ↔ π ⟨A, hA⟩ = b)
    (hbad : ∀ v : kerK3 (K := K), (v : Mat74 K) ∈ badSpan w → π v = 0) :
    False := by
  have hw4 : w 4 ≠ 0 := by
    intro h4
    apply hwne
    funext i
    fin_cases i <;>
      simp [hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1, hw.2.2.2.2.1, hw.2.2.2.2.2, h4]
  have hker : ∀ v : kerK3 (K := K), phi2 v = 0 → π v = 0 := by
    intro v hv
    exact hbad v (ker_phi2_le_badSpan hw hwne v hv)
  obtain ⟨ψ, hψ, hψsurj⟩ :=
    factor_through_section π hπ phi2 (a2Sec (K := K)) (phi2_a2Sec (K := K)) hker
  obtain ⟨q, hq⟩ := hψsurj b
  have hqne : q ≠ 0 := by
    intro hq0
    apply hb0
    rw [← hq, hq0, map_zero]
  have hex : ∃ i : Fin 6, q i ≠ 0 := by
    by_contra h
    push_neg at h
    exact hqne (funext fun i => h i)
  obtain ⟨i, hi⟩ := hex
  let A : Mat74 K := a2Lin (K := K) i q
  have hAker : A ∈ kerK3 (K := K) := a2Lin_mem_kerK3 (K := K) i q
  have hφA : phi2 (K := K) ⟨A, hAker⟩ = q := phi2_a2Lin (K := K) i q
  have hdiff : (⟨A, hAker⟩ : kerK3 (K := K)) - a2Sec (K := K) q ∈
      LinearMap.ker (phi2 (K := K)) := by
    rw [LinearMap.mem_ker, map_sub, hφA, phi2_a2Sec]
    abel
  have hπdiff : π (⟨A, hAker⟩ - a2Sec (K := K) q) = 0 := hker _ hdiff
  have hπA : π ⟨A, hAker⟩ = b := by
    rw [map_sub] at hπdiff
    have heq : π ⟨A, hAker⟩ = π (a2Sec (K := K) q) := sub_eq_zero.mp hπdiff
    rw [heq, ← hψ (a2Sec (K := K) q), phi2_a2Sec, hq]
  have hAT : A ∈ T := (hπT A hAker).mpr hπA
  have hdot0 : w ⬝ᵥ a2Vec (K := K) q = 0 := by
    rw [dotProduct, Fin.sum_univ_seven]
    simp [a2Vec_apply, hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1, hw.2.2.2.2.1,
      hw.2.2.2.2.2]
  have hdot1 : w ⬝ᵥ vcoord (K := K) i 4 q = w 4 * q i := by
    rw [dotProduct, Fin.sum_univ_seven]
    simp [vcoord_apply, hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1, hw.2.2.2.2.1,
      hw.2.2.2.2.2]
  have hwA : w ᵥ* A ≠ 0 := by
    rw [show A = a2Lin (K := K) i q from rfl, a2Lin_vecMul, hdot0, hdot1,
      zero_smul, zero_add]
    intro h0
    have h2 : w 4 * q i = 0 := by
      have h3 := congrFun h0 1
      simpa only [Pi.smul_apply, e4v, Pi.single_apply, if_true, smul_eq_mul,
        mul_one, Pi.zero_apply] using h3
    exact (mul_ne_zero hw4 hi) h2
  exact contradiction_of_matrix T hno1 hrow2 A hAT
    (a2Lin_rank_le_two (K := K) i q) hwA

/-! ## Special case A3: the row-5 projection, generic field -/

lemma SpecialA3_w5_ne_zero {w : Fin 7 → K} (h : SpecialA3 w) (hw : w ≠ 0) :
    w 5 ≠ 0 := by
  intro h5
  apply hw
  funext i
  fin_cases i <;>
    simp [h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2, h5]

noncomputable def vJ : Fin 4 → K := e4v 0 + e4v 1 + e4v 2

lemma goodAt_A3_lines {w : Fin 7 → K} (h : SpecialA3 w) (hw5 : w 5 ≠ 0)
    {r : Fin 6} (hr : r = 0 ∨ r = 2 ∨ r = 3 ∨ r = 4) :
    goodAt w (lineRep (K := K) r) := by
  have hw2 : w 2 = 0 := h.2.2.1
  rcases hr with rfl | rfl | rfl | rfl
  · refine ⟨Pi.single 5 1, ?_, ?_⟩
    · simp [mem_Uv_iff, lineRep, e4v, Pi.single_apply]
    · rw [dotProduct_single_one]
      exact hw5
  · refine ⟨Pi.single 5 1, ?_, ?_⟩
    · simp [mem_Uv_iff, lineRep, e4v, Pi.single_apply]
    · rw [dotProduct_single_one]
      exact hw5
  · refine ⟨Pi.single 5 1, ?_, ?_⟩
    · simp [mem_Uv_iff, lineRep, e4v, Pi.single_apply]
    · rw [dotProduct_single_one]
      exact hw5
  · refine ⟨Pi.single 5 1 - Pi.single 2 1, ?_, ?_⟩
    · simp [mem_Uv_iff, lineRep, e4v, Pi.single_apply]
    · rw [dotProduct_sub, dotProduct_single_one, dotProduct_single_one, hw2,
        sub_zero]
      exact hw5

lemma goodAt_A3_0 {w : Fin 7 → K} (h : SpecialA3 w) (hw5 : w 5 ≠ 0) :
    goodAt w (lineRep (K := K) 0) := goodAt_A3_lines h hw5 (Or.inl rfl)

lemma goodAt_A3_2 {w : Fin 7 → K} (h : SpecialA3 w) (hw5 : w 5 ≠ 0) :
    goodAt w (lineRep (K := K) 2) :=
  goodAt_A3_lines h hw5 (Or.inr (Or.inl rfl))

lemma goodAt_A3_3 {w : Fin 7 → K} (h : SpecialA3 w) (hw5 : w 5 ≠ 0) :
    goodAt w (lineRep (K := K) 3) :=
  goodAt_A3_lines h hw5 (Or.inr (Or.inr (Or.inl rfl)))

lemma goodAt_A3_4 {w : Fin 7 → K} (h : SpecialA3 w) (hw5 : w 5 ≠ 0) :
    goodAt w (lineRep (K := K) 4) :=
  goodAt_A3_lines h hw5 (Or.inr (Or.inr (Or.inr rfl)))

lemma goodAt_A3_vH {w : Fin 7 → K} (h : SpecialA3 w) (hw5 : w 5 ≠ 0) :
    goodAt w (vH (K := K)) := by
  refine ⟨Pi.single 5 1, ?_, ?_⟩
  · simp [mem_Uv_iff, vH, e4v, Pi.single_apply]
  · rw [dotProduct_single_one]
    exact hw5

lemma goodAt_A3_vJ {w : Fin 7 → K} (h : SpecialA3 w) (hw5 : w 5 ≠ 0) :
    goodAt w (vJ (K := K)) := by
  refine ⟨Pi.single 5 1 - Pi.single 2 1, ?_, ?_⟩
  · simp [mem_Uv_iff, vJ, e4v, Pi.single_apply]
  · rw [dotProduct_sub, dotProduct_single_one, dotProduct_single_one,
      h.2.2.1, sub_zero]
    exact hw5

lemma K3Basis9_mem_badSpan_A3 {w : Fin 7 → K} (h : SpecialA3 w) (hw5 : w 5 ≠ 0) :
    K3Basis (K := K) 9 ∈ badSpan w := by
  have h1 : out (e7v (4 : Fin 7)) (lineRep (K := K) 0) ∈ badSpan w :=
    out_mem_badSpan_of_Uv (goodAt_A3_0 h hw5)
      (by rw [mem_Uv_lineRep0]; simp [e7v, Pi.single_apply])
  have h2 : out (e7v (4 : Fin 7)) (lineRep (K := K) 4) ∈ badSpan w :=
    out_mem_badSpan_of_Uv (goodAt_A3_4 h hw5)
      (by rw [mem_Uv_lineRep4]; simp [e7v, Pi.single_apply])
  have h3 : out (e7v (4 : Fin 7) - e7v 3) (vH (K := K)) ∈ badSpan w :=
    out_mem_badSpan_of_Uv (goodAt_A3_vH h hw5)
      (by simp [mem_Uv_iff, vH, e7v, e4v, Pi.single_apply])
  have h4 : out (e7v (4 : Fin 7) - e7v 3) (vJ (K := K)) ∈ badSpan w :=
    out_mem_badSpan_of_Uv (goodAt_A3_vJ h hw5)
      (by simp [mem_Uv_iff, vJ, e7v, e4v, Pi.single_apply])
  have hcomb := (badSpan w).sub_mem
    ((badSpan w).add_mem
      ((badSpan w).add_mem ((badSpan w).neg_mem h1) h2) h3) h4
  convert hcomb using 1
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [K3Basis, matE74, lineRep, vH, vJ, out_apply, e7v, e4v, Pi.single_apply]

lemma K3Basis13_mem_badSpan_A3 {w : Fin 7 → K} (h : SpecialA3 w) (hw5 : w 5 ≠ 0) :
    K3Basis (K := K) 13 ∈ badSpan w := by
  have h1 : out (e7v (4 : Fin 7)) (lineRep (K := K) 0) ∈ badSpan w :=
    out_mem_badSpan_of_Uv (goodAt_A3_0 h hw5)
      (by rw [mem_Uv_lineRep0]; simp [e7v, Pi.single_apply])
  have h2 : out (e7v (4 : Fin 7)) (lineRep (K := K) 4) ∈ badSpan w :=
    out_mem_badSpan_of_Uv (goodAt_A3_4 h hw5)
      (by rw [mem_Uv_lineRep4]; simp [e7v, Pi.single_apply])
  have hcomb := (badSpan w).sub_mem h2 h1
  convert hcomb using 1
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [K3Basis, matE74, lineRep, out_apply, e7v, e4v, Pi.single_apply]

lemma K3Basis22_mem_badSpan_A3 {w : Fin 7 → K} (h : SpecialA3 w) (hw5 : w 5 ≠ 0) :
    K3Basis (K := K) 22 ∈ badSpan w := by
  have h1 : out (e7v (4 : Fin 7)) (lineRep (K := K) 0) ∈ badSpan w :=
    out_mem_badSpan_of_Uv (goodAt_A3_0 h hw5)
      (by rw [mem_Uv_lineRep0]; simp [e7v, Pi.single_apply])
  have h2 : out (e7v (6 : Fin 7)) (lineRep (K := K) 0) ∈ badSpan w :=
    out_mem_badSpan_of_Uv (goodAt_A3_0 h hw5)
      (by rw [mem_Uv_lineRep0]; simp [e7v, Pi.single_apply])
  have h3 : out (e7v (3 : Fin 7)) (lineRep (K := K) 2) ∈ badSpan w :=
    out_mem_badSpan_of_Uv (goodAt_A3_2 h hw5)
      (by rw [mem_Uv_lineRep2]; simp [e7v, Pi.single_apply])
  have h4 : out (e7v (6 : Fin 7)) (lineRep (K := K) 2) ∈ badSpan w :=
    out_mem_badSpan_of_Uv (goodAt_A3_2 h hw5)
      (by rw [mem_Uv_lineRep2]; simp [e7v, Pi.single_apply])
  have h5 : out (e7v (6 : Fin 7) - e7v 3) (lineRep (K := K) 4) ∈ badSpan w :=
    out_mem_badSpan_of_Uv (goodAt_A3_4 h hw5)
      (by rw [mem_Uv_lineRep4]; simp [e7v, Pi.single_apply])
  have h6 : out (e7v (4 : Fin 7) - e7v 3) (vJ (K := K)) ∈ badSpan w :=
    out_mem_badSpan_of_Uv (goodAt_A3_vJ h hw5)
      (by simp [mem_Uv_iff, vJ, e7v, e4v, Pi.single_apply])
  have hcomb := (badSpan w).add_mem
    ((badSpan w).sub_mem
      ((badSpan w).sub_mem
        ((badSpan w).add_mem
          ((badSpan w).add_mem ((badSpan w).neg_mem h1) h2) h3) h4) h5) h6
  convert hcomb using 1
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [K3Basis, matE74, lineRep, vJ, out_apply, e7v, e4v, Pi.single_apply]

lemma K3Basis6_mem_badSpan_A3 {w : Fin 7 → K} (h : SpecialA3 w) (hw5 : w 5 ≠ 0)
    {a : K} (ha0 : a ≠ 0) (ha1 : a ≠ 1) :
    K3Basis (K := K) 6 ∈ badSpan w := by
  let ua : Fin 7 → K := -(e7v (2 : Fin 7)) + a • e7v 5
  let va : Fin 4 → K := e4v (0 : Fin 4) + a⁻¹ • e4v 1
  have hinv : a⁻¹ * a = 1 := inv_mul_cancel₀ ha0
  have ha_inv_ne : a⁻¹ ≠ 0 := inv_ne_zero ha0
  have hsub1 : a - 1 ≠ 0 := sub_ne_zero.mpr ha1
  have hK : out ua va ∈ kerK3 (K := K) := by
    rw [out_mem_kerK3_iff]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [ua, va, e7v, e4v, Pi.single_apply, hinv]
  have hdot : w ⬝ᵥ ua ≠ 0 := by
    rw [dotProduct, Fin.sum_univ_seven]
    simp [ua, e7v, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1,
      h.2.2.2.2.2]
    exact ⟨hw5, ha0⟩
  have hg : out ua va ∈ badSpan w := out_mem_badSpan hK hdot
  have h20 : K3Basis (K := K) 20 ∈ badSpan w := by
    apply K3Basis_mem_badSpan_of_goodLine
    simpa [rightIndex] using goodAt_A3_4 h hw5
  have h14 : K3Basis (K := K) 14 ∈ badSpan w := by
    apply K3Basis_mem_badSpan_of_goodLine
    simpa [rightIndex] using goodAt_A3_0 h hw5
  have hprev : out ua va + K3Basis (K := K) 20 - (a - 1) • K3Basis (K := K) 14 ∈
      badSpan w :=
    (badSpan w).sub_mem ((badSpan w).add_mem hg h20)
      ((badSpan w).smul_mem (a - 1) h14)
  have hscalar : (1 : K) - a⁻¹ ≠ 0 := by
    intro h0
    have h1 : a⁻¹ = 1 := (sub_eq_zero.mp h0).symm
    have haeq : a = 1 := by
      have := congrArg (fun x : K => x⁻¹) h1
      simpa using this
    exact ha1 haeq
  have hscalar' : (1 : K) + (-a⁻¹) ≠ 0 := by
    simpa [sub_eq_add_neg] using hscalar
  have hsmul := (badSpan w).smul_mem ((1 : K) - a⁻¹)⁻¹ hprev
  convert hsmul using 1
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [K3Basis, matE74, out_apply, ua, va, e7v, e4v, Pi.single_apply,
      Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, ha0, ha1,
      inv_mul_cancel₀ hscalar]
  all_goals
    field_simp [ha0, ha_inv_ne, hscalar, hscalar', hsub1, hinv]
    ring

lemma rightIndex_A3_cases {k : Fin 23}
    (hk : k ∉ ({0, 3} : Finset (Fin 23))) :
    rightIndex k = 0 ∨ rightIndex k = 2 ∨ rightIndex k = 3 ∨ rightIndex k = 4 ∨
      k = 6 ∨ k = 9 ∨ k = 13 ∨ k = 22 := by
  fin_cases k <;>
    simp [rightIndex, Finset.mem_insert, Finset.mem_singleton] at hk ⊢

lemma K3Basis_mem_badSpan_of_SpecialA3_gen {w : Fin 7 → K} (h : SpecialA3 w)
    (hw5 : w 5 ≠ 0) {a : K} (ha0 : a ≠ 0) (ha1 : a ≠ 1) :
    ∀ k : Fin 23, k ∉ ({0, 3} : Finset (Fin 23)) →
      K3Basis (K := K) k ∈ badSpan w := by
  intro k hk
  rcases rightIndex_A3_cases hk with hr | hr | hr | hr | rfl | rfl | rfl | rfl
  · apply K3Basis_mem_badSpan_of_goodLine
    rw [hr]
    exact goodAt_A3_0 h hw5
  · apply K3Basis_mem_badSpan_of_goodLine
    rw [hr]
    exact goodAt_A3_2 h hw5
  · apply K3Basis_mem_badSpan_of_goodLine
    rw [hr]
    exact goodAt_A3_3 h hw5
  · apply K3Basis_mem_badSpan_of_goodLine
    rw [hr]
    exact goodAt_A3_4 h hw5
  · exact K3Basis6_mem_badSpan_A3 h hw5 ha0 ha1
  · exact K3Basis9_mem_badSpan_A3 h hw5
  · exact K3Basis13_mem_badSpan_A3 h hw5
  · exact K3Basis22_mem_badSpan_A3 h hw5

noncomputable def phiG : kerK3 (K := K) →ₗ[K] (Fin 2 → K) where
  toFun M := ![M.1 0 1, M.1 1 1]
  map_add' M N := by
    ext j
    fin_cases j <;> simp
  map_smul' c M := by
    ext j
    fin_cases j <;> simp

noncomputable def a3Col1Vec : (Fin 2 → K) →ₗ[K] (Fin 7 → K) :=
  vcoord (K := K) 0 0 + vcoord 1 1

lemma a3Col1Vec_apply (q : Fin 2 → K) (k : Fin 7) :
    a3Col1Vec (K := K) q k =
      (if k = 0 then q 0 else 0) + (if k = 1 then q 1 else 0) := by
  simp [a3Col1Vec, vcoord_apply]

noncomputable def a3Lin (i : Fin 2) : (Fin 2 → K) →ₗ[K] Mat74 K :=
  (outLeft (e4v 1)).comp (a3Col1Vec (K := K)) +
    (outLeft (e4v 0)).comp (vcoord (K := K) i 5)

lemma a3Lin_mem_kerK3 (i : Fin 2) (q : Fin 2 → K) :
    a3Lin (K := K) i q ∈ kerK3 (K := K) := by
  rw [mem_kerK3_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [a3Lin, a3Col1Vec_apply, vcoord_apply, outLeft, out_apply, e4v,
      Pi.single_apply]

lemma phiG_a3Lin (i : Fin 2) (q : Fin 2 → K) :
    phiG (K := K) ⟨a3Lin (K := K) i q, a3Lin_mem_kerK3 (K := K) i q⟩ = q := by
  ext j
  fin_cases j <;>
    simp [phiG, a3Lin, a3Col1Vec_apply, vcoord_apply, outLeft, out_apply, e4v,
      Pi.single_apply]

noncomputable def a3Sec : (Fin 2 → K) →ₗ[K] kerK3 (K := K) :=
  kerRestrict (a3Lin (K := K) 0) (a3Lin_mem_kerK3 (K := K) 0)

lemma phiG_a3Sec (q : Fin 2 → K) :
    phiG (K := K) (a3Sec (K := K) q) = q :=
  phiG_a3Lin (K := K) 0 q

lemma a3Lin_rank_le_two (i : Fin 2) (q : Fin 2 → K) :
    Matrix.rank (a3Lin (K := K) i q) ≤ 2 := by
  change Matrix.rank (out (a3Col1Vec (K := K) q) (e4v 1) +
    out (vcoord (K := K) i 5 q) (e4v 0)) ≤ 2
  exact rank_out_add_out_le_two _ _ _ _

lemma a3Lin_vecMul (i : Fin 2) (q : Fin 2 → K) (w : Fin 7 → K) :
    w ᵥ* a3Lin (K := K) i q =
      (w ⬝ᵥ a3Col1Vec (K := K) q) • e4v (1 : Fin 4) +
        (w ⬝ᵥ vcoord (K := K) i 5 q) • e4v (0 : Fin 4) := by
  change w ᵥ* (out (a3Col1Vec q) (e4v 1) + out (vcoord i 5 q) (e4v 0)) = _
  rw [Matrix.vecMul_add, vecMul_out, vecMul_out]

lemma ker_phiG_le_badSpan_gen {w : Fin 7 → K} (h : SpecialA3 w) (hw : w ≠ 0)
    {a : K} (ha0 : a ≠ 0) (ha1 : a ≠ 1) :
    ∀ v : kerK3 (K := K), phiG (K := K) v = 0 → (v : Mat74 K) ∈ badSpan w := by
  have hw5 := SpecialA3_w5_ne_zero h hw
  intro v hv
  have h01 : v.1 0 1 = 0 := by
    have hh := congrFun hv 0
    simpa [phiG] using hh
  have h11 : v.1 1 1 = 0 := by
    have hh := congrFun hv 1
    simpa [phiG] using hh
  have hsum := sum_K3Coeff_smul_K3Basis (K := K) (v : Mat74 K) v.2
  rw [← hsum]
  apply Submodule.sum_mem
  intro k _
  by_cases hk : k ∈ ({0, 3} : Finset (Fin 23))
  · have hcoef : K3Coeff (K := K) (v : Mat74 K) k = 0 := by
      have hk' : k = 0 ∨ k = 3 := by simpa using hk
      rcases hk' with rfl | rfl <;> simp [K3Coeff, h01, h11]
    rw [hcoef, zero_smul]
    exact Submodule.zero_mem _
  · exact Submodule.smul_mem _ _
      (K3Basis_mem_badSpan_of_SpecialA3_gen h hw5 ha0 ha1 k hk)

lemma specialA3_generic_contradiction
    (T : AffineSubspace K (Mat74 K))
    (hno1 : ¬ ∃ A ∈ T, Matrix.rank A ≤ 1)
    {w : Fin 7 → K} (hw : SpecialA3 w) (hwne : w ≠ 0)
    {a : K} (ha0 : a ≠ 0) (ha1 : a ≠ 1)
    (hrow2 : ∀ A ∈ T, Matrix.rank A = 2 → w ᵥ* A = 0)
    (π : kerK3 (K := K) →ₗ[K] (Fin 2 → K))
    (hπ : Function.Surjective π)
    (b : Fin 2 → K) (hb0 : b ≠ 0)
    (hπT : ∀ (A : Mat74 K) (hA : A ∈ kerK3 (K := K)),
      A ∈ T ↔ π ⟨A, hA⟩ = b)
    (hbad : ∀ v : kerK3 (K := K), (v : Mat74 K) ∈ badSpan w → π v = 0) :
    False := by
  have hw5 := SpecialA3_w5_ne_zero hw hwne
  have hker : ∀ v : kerK3 (K := K), phiG v = 0 → π v = 0 := by
    intro v hv
    exact hbad v (ker_phiG_le_badSpan_gen hw hwne ha0 ha1 v hv)
  obtain ⟨ψ, hψ, hψsurj⟩ :=
    factor_through_section π hπ phiG (a3Sec (K := K)) (phiG_a3Sec (K := K)) hker
  obtain ⟨q, hq⟩ := hψsurj b
  have hqne : q ≠ 0 := by
    intro hq0
    apply hb0
    rw [← hq, hq0, map_zero]
  have hex : ∃ i : Fin 2, q i ≠ 0 := by
    by_contra h
    push_neg at h
    exact hqne (funext fun i => h i)
  obtain ⟨i, hi⟩ := hex
  let A : Mat74 K := a3Lin (K := K) i q
  have hAker : A ∈ kerK3 (K := K) := a3Lin_mem_kerK3 (K := K) i q
  have hφA : phiG (K := K) ⟨A, hAker⟩ = q := phiG_a3Lin (K := K) i q
  have hdiff : (⟨A, hAker⟩ : kerK3 (K := K)) - a3Sec (K := K) q ∈
      LinearMap.ker (phiG (K := K)) := by
    rw [LinearMap.mem_ker, map_sub, hφA, phiG_a3Sec]
    abel
  have hπdiff : π (⟨A, hAker⟩ - a3Sec (K := K) q) = 0 := hker _ hdiff
  have hπA : π ⟨A, hAker⟩ = b := by
    rw [map_sub] at hπdiff
    have heq : π ⟨A, hAker⟩ = π (a3Sec (K := K) q) := sub_eq_zero.mp hπdiff
    rw [heq, ← hψ (a3Sec (K := K) q), phiG_a3Sec, hq]
  have hAT : A ∈ T := (hπT A hAker).mpr hπA
  have hdot0 : w ⬝ᵥ a3Col1Vec (K := K) q = 0 := by
    rw [dotProduct, Fin.sum_univ_seven]
    simp [a3Col1Vec_apply, hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1, hw.2.2.2.2.1,
      hw.2.2.2.2.2]
  have hdot1 : w ⬝ᵥ vcoord (K := K) i 5 q = w 5 * q i := by
    rw [dotProduct, Fin.sum_univ_seven]
    simp [vcoord_apply, hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1, hw.2.2.2.2.1,
      hw.2.2.2.2.2]
  have hwA : w ᵥ* A ≠ 0 := by
    rw [show A = a3Lin (K := K) i q from rfl, a3Lin_vecMul, hdot0, hdot1,
      zero_smul, zero_add]
    intro h0
    have h2 : w 5 * q i = 0 := by
      have h3 := congrFun h0 0
      simpa [e4v, Pi.single_apply] using h3
    exact (mul_ne_zero hw5 hi) h2
  exact contradiction_of_matrix T hno1 hrow2 A hAT
    (a3Lin_rank_le_two (K := K) i q) hwA

/-! ## Special case A3 over `F₂` -/

noncomputable def phiF : kerK3 (K := K) →ₗ[K] (Fin 3 → K) where
  toFun M := ![M.1 0 1, M.1 1 1, M.1 2 0 + M.1 2 1]
  map_add' M N := by
    ext j
    fin_cases j <;> simp <;> ring
  map_smul' c M := by
    ext j
    fin_cases j <;> simp <;> ring

noncomputable def a3fCol0 (i : Fin 3) : (Fin 3 → K) →ₗ[K] (Fin 7 → K) :=
  vcoord (K := K) (2 : Fin 3) 2 + vcoord i 5

noncomputable def a3fCol1 : (Fin 3 → K) →ₗ[K] (Fin 7 → K) :=
  vcoord (K := K) (0 : Fin 3) 0 + vcoord (1 : Fin 3) 1 - vcoord (2 : Fin 3) 5

lemma a3fCol0_apply (i : Fin 3) (q : Fin 3 → K) (k : Fin 7) :
    a3fCol0 (K := K) i q k =
      (if k = 2 then q 2 else 0) + (if k = 5 then q i else 0) := by
  simp [a3fCol0, vcoord_apply]

lemma a3fCol1_apply (q : Fin 3 → K) (k : Fin 7) :
    a3fCol1 (K := K) q k =
      (if k = 0 then q 0 else 0) + (if k = 1 then q 1 else 0) -
        (if k = 5 then q 2 else 0) := by
  simp [a3fCol1, vcoord_apply]

noncomputable def a3fLin (i : Fin 3) : (Fin 3 → K) →ₗ[K] Mat74 K :=
  (outLeft (e4v 0)).comp (a3fCol0 (K := K) i) +
    (outLeft (e4v 1)).comp (a3fCol1 (K := K))

lemma a3fLin_mem_kerK3 (i : Fin 3) (q : Fin 3 → K) :
    a3fLin (K := K) i q ∈ kerK3 (K := K) := by
  rw [mem_kerK3_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [a3fLin, a3fCol0_apply, a3fCol1_apply, outLeft, out_apply, e4v,
      Pi.single_apply]

lemma phiF_a3fLin (i : Fin 3) (q : Fin 3 → K) :
    phiF (K := K) ⟨a3fLin (K := K) i q, a3fLin_mem_kerK3 (K := K) i q⟩ = q := by
  ext j
  fin_cases j <;>
    simp [phiF, a3fLin, a3fCol0_apply, a3fCol1_apply, outLeft, out_apply, e4v,
      Pi.single_apply]

noncomputable def a3fSec : (Fin 3 → K) →ₗ[K] kerK3 (K := K) :=
  kerRestrict (a3fLin (K := K) 0) (a3fLin_mem_kerK3 (K := K) 0)

lemma phiF_a3fSec (q : Fin 3 → K) :
    phiF (K := K) (a3fSec (K := K) q) = q :=
  phiF_a3fLin (K := K) 0 q

lemma a3fLin_rank_le_two (i : Fin 3) (q : Fin 3 → K) :
    Matrix.rank (a3fLin (K := K) i q) ≤ 2 := by
  change Matrix.rank (out (a3fCol0 (K := K) i q) (e4v 0) +
    out (a3fCol1 (K := K) q) (e4v 1)) ≤ 2
  exact rank_out_add_out_le_two _ _ _ _

lemma a3fLin_vecMul (i : Fin 3) (q : Fin 3 → K) (w : Fin 7 → K) :
    w ᵥ* a3fLin (K := K) i q =
      (w ⬝ᵥ a3fCol0 (K := K) i q) • e4v (0 : Fin 4) +
        (w ⬝ᵥ a3fCol1 (K := K) q) • e4v (1 : Fin 4) := by
  change w ᵥ* (out (a3fCol0 i q) (e4v 0) + out (a3fCol1 q) (e4v 1)) = _
  rw [Matrix.vecMul_add, vecMul_out, vecMul_out]

lemma rightIndex_A3_F2_cases {k : Fin 23}
    (hk : k ∉ ({0, 3, 6} : Finset (Fin 23))) :
    rightIndex k = 0 ∨ rightIndex k = 2 ∨ rightIndex k = 3 ∨ rightIndex k = 4 ∨
      k = 9 ∨ k = 13 ∨ k = 22 := by
  fin_cases k <;>
    simp [rightIndex, Finset.mem_insert, Finset.mem_singleton] at hk ⊢

lemma K3Basis_mem_badSpan_of_SpecialA3_F2 {w : Fin 7 → K} (h : SpecialA3 w)
    (hw5 : w 5 ≠ 0) :
    ∀ k : Fin 23, k ∉ ({0, 3, 6} : Finset (Fin 23)) →
      K3Basis (K := K) k ∈ badSpan w := by
  intro k hk
  rcases rightIndex_A3_F2_cases hk with hr | hr | hr | hr | rfl | rfl | rfl
  · apply K3Basis_mem_badSpan_of_goodLine
    rw [hr]
    exact goodAt_A3_0 h hw5
  · apply K3Basis_mem_badSpan_of_goodLine
    rw [hr]
    exact goodAt_A3_2 h hw5
  · apply K3Basis_mem_badSpan_of_goodLine
    rw [hr]
    exact goodAt_A3_3 h hw5
  · apply K3Basis_mem_badSpan_of_goodLine
    rw [hr]
    exact goodAt_A3_4 h hw5
  · exact K3Basis9_mem_badSpan_A3 h hw5
  · exact K3Basis13_mem_badSpan_A3 h hw5
  · exact K3Basis22_mem_badSpan_A3 h hw5

lemma ker_phiF_le_badSpan {w : Fin 7 → K} (h : SpecialA3 w) (hw : w ≠ 0)
    (h2 : (2 : K) = 0) :
    ∀ v : kerK3 (K := K), phiF v = 0 → (v : Mat74 K) ∈ badSpan w := by
  have hw5 := SpecialA3_w5_ne_zero h hw
  intro v hv
  have h01 : v.1 0 1 = 0 := by
    have hh := congrFun hv 0
    simpa [phiF] using hh
  have h11 : v.1 1 1 = 0 := by
    have hh := congrFun hv 1
    simpa [phiF] using hh
  have hsum2 : v.1 2 0 + v.1 2 1 = 0 := by
    have hh := congrFun hv 2
    simpa [phiF] using hh
  have hx2 : v.1 2 0 + v.1 2 0 = 0 := by
    have hh := congrArg (fun c : K => c * v.1 2 0) h2
    simpa [two_mul] using hh
  have hk6 : K3Coeff (K := K) (v : Mat74 K) 6 = 0 := by
    have hidx : K3Coeff (K := K) (v : Mat74 K) 6 = v.1 2 1 - v.1 2 0 := by
      simp [K3Coeff]
    rw [hidx]
    linear_combination hsum2 - hx2
  have hsum := sum_K3Coeff_smul_K3Basis (K := K) (v : Mat74 K) v.2
  rw [← hsum]
  apply Submodule.sum_mem
  intro k _
  by_cases hk : k ∈ ({0, 3, 6} : Finset (Fin 23))
  · have hcoef : K3Coeff (K := K) (v : Mat74 K) k = 0 := by
      have hk' : k = 0 ∨ k = 3 ∨ k = 6 := by simpa using hk
      rcases hk' with rfl | rfl | rfl
      · simp [K3Coeff, h01]
      · simp [K3Coeff, h11]
      · exact hk6
    rw [hcoef, zero_smul]
    exact Submodule.zero_mem _
  · exact Submodule.smul_mem _ _
      (K3Basis_mem_badSpan_of_SpecialA3_F2 h hw5 k hk)

lemma specialA3_F2_contradiction
    (T : AffineSubspace K (Mat74 K))
    (hno1 : ¬ ∃ A ∈ T, Matrix.rank A ≤ 1)
    {w : Fin 7 → K} (hw : SpecialA3 w) (hwne : w ≠ 0)
    (hnot : ¬ ∃ a : K, a ≠ 0 ∧ a ≠ 1)
    (hrow2 : ∀ A ∈ T, Matrix.rank A = 2 → w ᵥ* A = 0)
    (π : kerK3 (K := K) →ₗ[K] (Fin 2 → K))
    (hπ : Function.Surjective π)
    (b : Fin 2 → K) (hb0 : b ≠ 0)
    (hπT : ∀ (A : Mat74 K) (hA : A ∈ kerK3 (K := K)),
      A ∈ T ↔ π ⟨A, hA⟩ = b)
    (hbad : ∀ v : kerK3 (K := K), (v : Mat74 K) ∈ badSpan w → π v = 0) :
    False := by
  have hw5 := SpecialA3_w5_ne_zero hw hwne
  have hall : ∀ a : K, a = 0 ∨ a = 1 := by
    intro a
    by_contra hc
    push_neg at hc
    exact hnot ⟨a, hc.1, hc.2⟩
  have h2 : (2 : K) = 0 := by
    rcases hall 2 with h | h
    · exact h
    · exfalso
      have hzero : (1 : K) = 0 := by linear_combination h
      exact one_ne_zero hzero
  have hker : ∀ v : kerK3 (K := K), phiF v = 0 → π v = 0 := by
    intro v hv
    exact hbad v (ker_phiF_le_badSpan hw hwne h2 v hv)
  obtain ⟨ψ, hψ, hψsurj⟩ :=
    factor_through_section π hπ phiF (a3fSec (K := K)) (phiF_a3fSec (K := K)) hker
  obtain ⟨q, hq⟩ := hψsurj b
  have hqne : q ≠ 0 := by
    intro hq0
    apply hb0
    rw [← hq, hq0, map_zero]
  have hex : ∃ i : Fin 3, q i ≠ 0 ∨ q 2 ≠ 0 := by
    by_cases hq2 : q 2 ≠ 0
    · exact ⟨(0 : Fin 3), Or.inr hq2⟩
    · have hq2z : q 2 = 0 := by
        by_contra hh
        exact hq2 hh
      have h01 : q 0 ≠ 0 ∨ q 1 ≠ 0 := by
        by_contra hc
        push_neg at hc
        apply hqne
        funext k
        fin_cases k <;> simp [hc.1, hc.2, hq2z]
      rcases h01 with h0 | h1
      · exact ⟨(0 : Fin 3), Or.inl h0⟩
      · exact ⟨(1 : Fin 3), Or.inl h1⟩
  obtain ⟨i, hi⟩ := hex
  let A : Mat74 K := a3fLin (K := K) i q
  have hAker : A ∈ kerK3 (K := K) := a3fLin_mem_kerK3 (K := K) i q
  have hφA : phiF (K := K) ⟨A, hAker⟩ = q := phiF_a3fLin (K := K) i q
  have hdiff : (⟨A, hAker⟩ : kerK3 (K := K)) - a3fSec (K := K) q ∈
      LinearMap.ker (phiF (K := K)) := by
    rw [LinearMap.mem_ker, map_sub, hφA, phiF_a3fSec]
    abel
  have hπdiff : π (⟨A, hAker⟩ - a3fSec (K := K) q) = 0 := hker _ hdiff
  have hπA : π ⟨A, hAker⟩ = b := by
    rw [map_sub] at hπdiff
    have heq : π ⟨A, hAker⟩ = π (a3fSec (K := K) q) := sub_eq_zero.mp hπdiff
    rw [heq, ← hψ (a3fSec (K := K) q), phiF_a3fSec, hq]
  have hAT : A ∈ T := (hπT A hAker).mpr hπA
  have hdot0 : w ⬝ᵥ a3fCol0 (K := K) i q = w 5 * q i := by
    rw [dotProduct, Fin.sum_univ_seven]
    simp [a3fCol0_apply, hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1, hw.2.2.2.2.1,
      hw.2.2.2.2.2]
  have hdot1 : w ⬝ᵥ a3fCol1 (K := K) q = - (w 5 * q 2) := by
    rw [dotProduct, Fin.sum_univ_seven]
    simp [a3fCol1_apply, hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1, hw.2.2.2.2.1,
      hw.2.2.2.2.2]
  have hwA : w ᵥ* A ≠ 0 := by
    rw [show A = a3fLin (K := K) i q from rfl, a3fLin_vecMul, hdot0, hdot1]
    intro h0
    have hc0 : w 5 * q i = 0 := by
      have hh := congrFun h0 0
      simpa [e4v, Pi.single_apply] using hh
    have hc1 : w 5 * q 2 = 0 := by
      have hh := congrFun h0 1
      simpa [e4v, Pi.single_apply] using hh
    have hqi0 : q i = 0 := by
      rcases mul_eq_zero.mp hc0 with h | h
      · exact absurd h hw5
      · exact h
    have hq20 : q 2 = 0 := by
      rcases mul_eq_zero.mp hc1 with h | h
      · exact absurd h hw5
      · exact h
    rcases hi with h | h
    · exact h hqi0
    · exact h hq20
  exact contradiction_of_matrix T hno1 hrow2 A hAT
    (a3fLin_rank_le_two (K := K) i q) hwA

/-! ## Assembling the pair dichotomy for K3 -/

lemma exists_pair_relation
    (T : AffineSubspace K (Mat74 K))
    (hno1 : ¬ ∃ A ∈ T, Matrix.rank A ≤ 1)
    {w : Fin 7 → K}
    (hrow2 : ∀ A ∈ T, Matrix.rank A = 2 → w ᵥ* A = 0)
    (π : kerK3 (K := K) →ₗ[K] (Fin 2 → K))
    (hπ : Function.Surjective π)
    (b : Fin 2 → K) (hb0 : b ≠ 0)
    (hπT : ∀ (A : Mat74 K) (hA : A ∈ kerK3 (K := K)),
      A ∈ T ↔ π ⟨A, hA⟩ = b) :
    ∃ (i j : Fin 23) (α β : K),
      LinearIndependent K
        ![π (⟨K3Basis (K := K) i, K3Basis_mem_kerK3 i⟩ : kerK3 (K := K)),
          π (⟨K3Basis (K := K) j, K3Basis_mem_kerK3 j⟩ : kerK3 (K := K))] ∧
      α ≠ 0 ∧ β ≠ 0 ∧
      α • (w ᵥ* (K3Basis (K := K) i)) + β • (w ᵥ* (K3Basis (K := K) j)) = 0 := by
  obtain ⟨i, j, hi1, hj1, hij⟩ := exists_indep_K3Basis_images π hπ
  let Ri : kerK3 (K := K) := ⟨K3Basis i, K3Basis_mem_kerK3 i⟩
  let Rj : kerK3 (K := K) := ⟨K3Basis j, K3Basis_mem_kerK3 j⟩
  obtain ⟨a, c, hcoef⟩ := exists_coeffs_of_indep hij
  have hne := coefficients_ne_zero_of_avoid T hno1 π b hb0 hπT
    (by simpa [Ri] using hi1) (by simpa [Rj] using hj1) hcoef
  refine ⟨i, j, a, c, hij, hne.1, hne.2, ?_⟩
  have hrel := pairing_row_relation (w := w) T hno1 hrow2 π b hb0 hπT
    (by simpa [Ri] using hi1) (by simpa [Rj] using hj1) hij hcoef
  simpa [Ri, Rj] using hrel

set_option maxHeartbeats 2000000

lemma caseA_false
    (T : AffineSubspace K (Mat74 K))
    (hno1 : ¬ ∃ A ∈ T, Matrix.rank A ≤ 1)
    {w : Fin 7 → K}
    (hrow2 : ∀ A ∈ T, Matrix.rank A = 2 → w ᵥ* A = 0)
    (π : kerK3 (K := K) →ₗ[K] (Fin 2 → K))
    (hπ : Function.Surjective π)
    (b : Fin 2 → K) (hb0 : b ≠ 0)
    (hπT : ∀ (A : Mat74 K) (hA : A ∈ kerK3 (K := K)),
      A ∈ T ↔ π ⟨A, hA⟩ = b)
    (hwne : w ≠ 0)
    (hbad : ∀ v : kerK3 (K := K), (v : Mat74 K) ∈ badSpan w → π v = 0) : False := by
  by_cases hA1 : SpecialA1 w
  · exact specialA1_contradiction T hno1 hA1 hwne hrow2 π hπ b hb0 hπT hbad
  · by_cases hA2 : SpecialA2 w
    · exact specialA2_contradiction T hno1 hA2 hwne hrow2 π hπ b hb0 hπT hbad
    · by_cases hA3 : SpecialA3 w
      · by_cases hexa : ∃ a : K, a ≠ 0 ∧ a ≠ 1
        · obtain ⟨a, ha0, ha1⟩ := hexa
          exact specialA3_generic_contradiction T hno1 hA3 hwne ha0 ha1
            hrow2 π hπ b hb0 hπT hbad
        · exact specialA3_F2_contradiction T hno1 hA3 hwne hexa
            hrow2 π hπ b hb0 hπT hbad
      · have hcases := non_special_case_dichotomy w hA1 hA2 hA3
        have hge : 22 ≤ Module.finrank K (badSpan w) := by
          rcases hcases with hc | hc | hc | hc | hc
          · exact finrank_badSpan_ge_22_of_Case0 hc
          · exact finrank_badSpan_ge_22_of_Case1 hc
          · exact finrank_badSpan_ge_22_of_Case4 hc
          · exact finrank_badSpan_ge_22_of_Case5 hc
          · exact finrank_badSpan_ge_22_of_all_good hc
        have hle21 : Module.finrank K (badSpan w) ≤ 21 :=
          finrank_badSpan_le_21_of_maps_zero π hπ w hbad
        have hle := le_trans hge hle21
        exact (by norm_num : ¬ (22 : ℕ) ≤ 21) hle

lemma main_pair_dichotomy_K3 :
    ZpdPaperAudit.PairDichotomy 4 (ZpdPaperAudit.paperK3 (K := K)) := by
  intro T hcont hcodim h0 τ hτ
  by_cases h1 : ∃ A ∈ T, Matrix.rank A ≤ 1
  · exact Or.inl h1
  · right
    by_contra h2
    obtain ⟨π, b, hπ, hb0, hπT⟩ :=
      exists_fibre_presentation_K3 T hcont hcodim h0
    obtain ⟨w, hwτ, hwne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hτ
    have hrow2 : ∀ A ∈ T, Matrix.rank A = 2 → w ᵥ* A = 0 := by
      intro A hAT hrank
      by_contra hwA
      apply h2
      refine ⟨A, hAT, hrank, ?_⟩
      unfold ZpdPaperAudit.ColPlaneNotInPerp
      intro hle
      apply hwA
      ext j
      have hcol : A.col j ∈ LinearMap.range A.mulVecLin := by
        refine ⟨Pi.single j 1, ?_⟩
        change A.mulVec (Pi.single j 1) = A.col j
        rw [Matrix.mulVec_single_one]
      have hperp := hle hcol
      have hdot : w ⬝ᵥ A.col j = 0 := hperp w hwτ
      simpa [Matrix.vecMul_apply_eq_sum, dotProduct, Matrix.col_apply] using hdot
    obtain ⟨i, j, α, β, hij, hα, hβ, hrel⟩ :=
      exists_pair_relation T h1 hrow2 π hπ b hb0 hπT (w := w)
    by_cases hwR : w ᵥ* (K3Basis (K := K) i) = 0
    · have hwS : w ᵥ* (K3Basis (K := K) j) = 0 := by
        have hh := hrel
        rw [hwR, smul_zero, zero_add] at hh
        exact (smul_eq_zero.mp hh).resolve_left hβ
      let Ri : kerK3 (K := K) := ⟨K3Basis i, K3Basis_mem_kerK3 i⟩
      let Rj : kerK3 (K := K) := ⟨K3Basis j, K3Basis_mem_kerK3 j⟩
      have hRi1 : Matrix.rank (Ri : Mat74 K) = 1 := by
        simpa [Ri] using rank_K3Basis (K := K) i
      have hRj1 : Matrix.rank (Rj : Mat74 K) = 1 := by
        simpa [Rj] using rank_K3Basis (K := K) j
      have hwRi : w ᵥ* (Ri : Mat74 K) = 0 := by simpa [Ri] using hwR
      have hwRj : w ᵥ* (Rj : Mat74 K) = 0 := by simpa [Rj] using hwS
      have hRS' : LinearIndependent K ![π Ri, π Rj] := hij
      have hbad_le := badSpan_le_ker_of_caseA
        (T := T) (hno1 := h1) (w := w) (hrow2 := hrow2)
        (π := π) (b := b) (hb0 := hb0) (hπT := hπT)
        (R := Ri) (S := Rj) hRi1 hRj1 hRS' hwRi hwRj
      have hbad : ∀ v : kerK3 (K := K), (v : Mat74 K) ∈ badSpan w → π v = 0 := by
        intro v hv
        have hveq : (⟨v.1, badSpan_le_kerK3 w hv⟩ : kerK3 (K := K)) = v :=
          Subtype.ext rfl
        rw [← hveq]
        exact hbad_le v.1 hv
      exact caseA_false T h1 hrow2 π hπ b hb0 hπT hwne hbad
    · have hwSprop : ∃ μ : K, μ ≠ 0 ∧
          w ᵥ* (K3Basis (K := K) j) = μ • (w ᵥ* (K3Basis (K := K) i)) :=
        row_prop_of_relation hα hβ hrel
      exact caseB_false T h1 hrow2 π hπ b hb0 hπT (i := i) hwR
        (S := (⟨K3Basis (K := K) j, K3Basis_mem_kerK3 j⟩ : kerK3 (K := K)))
        (rank_K3Basis j) hij hwSprop


end ZpdA3Pair
