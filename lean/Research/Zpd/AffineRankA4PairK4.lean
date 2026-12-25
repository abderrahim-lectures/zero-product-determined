import Research.Zpd.AffineRankA4Statements

/-!
# Pair dichotomy for `K₄` over every field

This file proves `ZpdPaperAudit.PairDichotomy 3 (paperK4 (K := K))`
(Theorem `thm:pair-dichotomy`, `K₄` half) over any field, following
Section 4 of `papers/zpd-affine-rank-a4.tex` and Section 2 of the repair
report `results/p38-a09-dim7-repair.md`.
-/

open Matrix ZpdPaperAudit ZpdAffineRankA4
open scoped BigOperators Matrix

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace ZpdPairK4

variable {K : Type*} [Field K]

/-- `7 × 3` matrices (as used in the `K₄` kernel block). -/
abbrev M73 (K : Type*) := Matrix (Fin 7) (Fin 3) K

/-! ## Row functional `wᵀ A` on `Mat_{7×3}` -/

/-- The row vector `wᵀ A` (entry `j` is `∑ i, w i * A i j`). -/
noncomputable def wRow (w : Fin 7 → K) (A : M73 K) : Fin 3 → K :=
  fun j => ∑ i : Fin 7, w i * A i j

lemma wRow_add (w : Fin 7 → K) (A B : M73 K) :
    wRow w (A + B) = wRow w A + wRow w B := by
  funext j
  simp only [wRow, Matrix.add_apply, mul_add, Finset.sum_add_distrib, Pi.add_apply]

lemma wRow_smul (w : Fin 7 → K) (c : K) (A : M73 K) :
    wRow w (c • A) = c • wRow w A := by
  funext j
  simp only [wRow, Matrix.smul_apply, smul_eq_mul, Pi.smul_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

lemma wRow_zero (w : Fin 7 → K) : wRow w (0 : M73 K) = 0 := by
  funext j
  simp only [wRow, Matrix.zero_apply, mul_zero, Finset.sum_const_zero, Pi.zero_apply]

/-- `wᵀ (u vᵀ) = (w · u) • v`. -/
lemma wRow_outer (w : Fin 7 → K) (u : Fin 7 → K) (v : Fin 3 → K) :
    wRow w (outer u v) = (w ⬝ᵥ u) • v := by
  funext j
  simp only [wRow, outer_apply, dotProduct, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  ring

lemma wRow_outer_ne_zero_iff (w : Fin 7 → K) (u : Fin 7 → K) (v : Fin 3 → K)
    (hv : v ≠ 0) : wRow w (outer u v) ≠ 0 ↔ w ⬝ᵥ u ≠ 0 := by
  rw [wRow_outer]
  constructor
  · intro h hdot
    exact h (by rw [hdot, zero_smul])
  · intro h hzero
    exact h ((smul_eq_zero.mp hzero).resolve_right hv)

/-- If the column plane of `A` lies in `τ^⊥` and `w ∈ τ`, then `wᵀ A = 0`. -/
lemma wRow_eq_zero_of_colPlane_le_vecPerp {A : M73 K} {τ : Submodule K (Fin 7 → K)}
    (hle : LinearMap.range A.mulVecLin ≤ vecPerp τ) {w : Fin 7 → K} (hw : w ∈ τ) :
    wRow w A = 0 := by
  funext j
  have hx : A.mulVec (Pi.single j 1) ∈ LinearMap.range A.mulVecLin :=
    ⟨Pi.single j 1, rfl⟩
  have hmem : A.mulVec (Pi.single j 1) ∈ vecPerp τ := hle hx
  have hdot : w ⬝ᵥ A.mulVec (Pi.single j 1) = 0 := hmem w hw
  have hmul : A.mulVec (Pi.single j 1) = fun i => A i j := by
    funext i
    rw [Matrix.mulVec_single_one]
    rfl
  rw [hmul] at hdot
  simpa [dotProduct, wRow] using hdot

lemma wRow_eq_zero_of_not_colPlaneNotInPerp {A : M73 K} {τ : Submodule K (Fin 7 → K)}
    (h : ¬ ColPlaneNotInPerp A τ) {w : Fin 7 → K} (hw : w ∈ τ) :
    wRow w A = 0 := by
  exact wRow_eq_zero_of_colPlane_le_vecPerp (by simpa [ColPlaneNotInPerp] using Classical.not_not.mp h) hw

/-! ## Linear map version of outer product -/

/-- The linear map `u ↦ u vᵀ`. -/
noncomputable def outerLM (v : Fin 3 → K) : (Fin 7 → K) →ₗ[K] M73 K where
  toFun u := outer u v
  map_add' u₁ u₂ := by
    ext i j
    simp [outer_apply, add_mul]
  map_smul' c u := by
    ext i j
    simp [outer_apply, mul_assoc]

lemma outerLM_apply (v : Fin 3 → K) (u : Fin 7 → K) : outerLM v u = outer u v := rfl

lemma outerLM_injective {v : Fin 3 → K} (hv : v ≠ 0) : Function.Injective (outerLM (K := K) v) := by
  intro u₁ u₂ h
  obtain ⟨j, hj⟩ : ∃ j, v j ≠ 0 := Function.ne_iff.mp hv
  funext i
  have hval := congrFun (congrFun h i) j
  simp only [outerLM_apply, outer_apply] at hval
  exact mul_right_cancel₀ hj hval

/-! ## Rank-one factorization -/

/-- A matrix of rank one is an outer product of two nonzero vectors. -/
lemma exists_outer_of_rank_eq_one {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n K) (hA : Matrix.rank A = 1) :
    ∃ (u : m → K), ∃ (v : n → K), A = outer u v ∧ u ≠ 0 ∧ v ≠ 0 := by
  classical
  let rng : Submodule K (m → K) := LinearMap.range A.mulVecLin
  have hrng : Module.finrank K rng = 1 := by
    rw [Matrix.finrank_range_mulVecLin]
    exact hA
  have hne : rng ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hrng
    norm_num at hrng
  obtain ⟨u, hu_mem, hu_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  let x0 : rng := ⟨u, hu_mem⟩
  have hx0 : x0 ≠ 0 := by
    intro h0
    exact hu_ne (congrArg Subtype.val h0)
  let cfun : n → K := fun j =>
    (exists_smul_eq_of_finrank_eq_one hrng hx0
      ⟨A.mulVec (Pi.single j 1), ⟨Pi.single j 1, rfl⟩⟩).choose
  have hcfun : ∀ j, cfun j • u = A.mulVec (Pi.single j 1) := by
    intro j
    have h := (exists_smul_eq_of_finrank_eq_one hrng hx0
      ⟨A.mulVec (Pi.single j 1), ⟨Pi.single j 1, rfl⟩⟩).choose_spec
    exact congrArg Subtype.val h
  refine ⟨u, cfun, ?_, hu_ne, ?_⟩
  · ext i j
    have h := congrFun (hcfun j) i
    have hmul : A.mulVec (Pi.single j 1) i = A i j := by
      rw [Matrix.mulVec_single_one]
      rfl
    rw [hmul] at h
    simp only [Pi.smul_apply, smul_eq_mul] at h
    simp only [outer_apply]
    rw [mul_comm (u i) (cfun j), h]
  · intro hv
    have hA0 : A = 0 := by
      ext i j
      have h := congrFun (hcfun j) i
      have hvj : cfun j = 0 := congrFun hv j
      rw [hvj, zero_smul] at h
      have hmul : A.mulVec (Pi.single j 1) i = A i j := by
        rw [Matrix.mulVec_single_one]
        rfl
      rw [hmul] at h
      exact h.symm
    rw [hA0, Matrix.rank_zero] at hA
    norm_num at hA

/-- A matrix in `K₄` which has rank `1` is an outer product. -/
lemma exists_outer_of_mem_K4_rank_eq_one {A : M73 K}
    (hAK : A ∈ ZpdAffineRankA4.K4) (hA : Matrix.rank A = 1) :
    ∃ (u : Fin 7 → K), ∃ (v : Fin 3 → K),
      A = outer u v ∧ u ≠ 0 ∧ v ≠ 0 :=
  exists_outer_of_rank_eq_one A hA

/-! ## The subspace `V₀ = {A ∈ K₄ : first column of bottom block is zero}` -/

/-- Eight linear constraints cutting out `V₀`: the five `K₄` constraints plus
`M₄₀ = M₅₀ = M₆₀ = 0`. -/
noncomputable def constraintV0 : M73 K →ₗ[K] (Fin 8 → K) :=
  LinearMap.pi
    ![entryLM (Fin 7) (Fin 3) 0 0,
      entryLM (Fin 7) (Fin 3) 1 0,
      entryLM (Fin 7) (Fin 3) 2 0,
      entryLM (Fin 7) (Fin 3) 3 0,
      entryLM (Fin 7) (Fin 3) 4 0 + entryLM (Fin 7) (Fin 3) 5 1 +
        entryLM (Fin 7) (Fin 3) 6 2,
      entryLM (Fin 7) (Fin 3) 4 0,
      entryLM (Fin 7) (Fin 3) 5 0,
      entryLM (Fin 7) (Fin 3) 6 0]

@[simp]
lemma constraintV0_apply (M : M73 K) :
    constraintV0 M =
      ![M 0 0, M 1 0, M 2 0, M 3 0, M 4 0 + M 5 1 + M 6 2,
        M 4 0, M 5 0, M 6 0] := by
  ext k
  fin_cases k <;> rfl

/-- The 13-dimensional subspace `V₀`. -/
noncomputable def V0 : Submodule K (M73 K) := LinearMap.ker (constraintV0 (K := K))

lemma mem_V0_iff (M : M73 K) :
    M ∈ V0 (K := K) ↔
      M 0 0 = 0 ∧ M 1 0 = 0 ∧ M 2 0 = 0 ∧ M 3 0 = 0 ∧
        M 4 0 + M 5 1 + M 6 2 = 0 ∧ M 4 0 = 0 ∧ M 5 0 = 0 ∧ M 6 0 = 0 := by
  rw [V0, LinearMap.mem_ker, constraintV0_apply]
  constructor
  · intro h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    have h2 := congrFun h 2
    have h3 := congrFun h 3
    have h4 := congrFun h 4
    have h5 := congrFun h 5
    have h6 := congrFun h 6
    have h7 := congrFun h 7
    simp only [Pi.zero_apply] at h0 h1 h2 h3 h4 h5 h6 h7
    exact ⟨by simpa using h0, by simpa using h1, by simpa using h2,
      by simpa using h3, by simpa using h4, by simpa using h5,
      by simpa using h6, by simpa using h7⟩
  · rintro ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩
    have h4' : M 5 1 + M 6 2 = 0 := by simpa [h5] using h4
    funext k
    fin_cases k <;> simp [h0, h1, h2, h3, h4', h5, h6, h7]

lemma V0_le_K4 : V0 (K := K) ≤ ZpdAffineRankA4.K4 := by
  intro M hM
  rw [ZpdAffineRankA4.mem_K4_iff]
  rcases (mem_V0_iff M).mp hM with ⟨h0, h1, h2, h3, h4, -, -, -⟩
  exact ⟨h0, h1, h2, h3, h4⟩

lemma mem_V0_iff_K4 (M : M73 K) (hM : M ∈ ZpdAffineRankA4.K4) :
    M ∈ V0 (K := K) ↔ M 4 0 = 0 ∧ M 5 0 = 0 ∧ M 6 0 = 0 := by
  constructor
  · intro hV
    rcases (mem_V0_iff M).mp hV with ⟨-, -, -, -, -, h4, h5, h6⟩
    exact ⟨h4, h5, h6⟩
  · rintro ⟨h4, h5, h6⟩
    rcases (ZpdAffineRankA4.mem_K4_iff M).mp hM with ⟨h0, h1, h2, h3, htr⟩
    exact (mem_V0_iff M).mpr ⟨h0, h1, h2, h3, htr, h4, h5, h6⟩

lemma constraintV0_surjective : Function.Surjective (constraintV0 (K := K)) := by
  intro v
  let M : M73 K := fun i j =>
    if j = 0 ∧ i = 0 then v 0
    else if j = 0 ∧ i = 1 then v 1
    else if j = 0 ∧ i = 2 then v 2
    else if j = 0 ∧ i = 3 then v 3
    else if j = 0 ∧ i = 4 then v 5
    else if j = 0 ∧ i = 5 then v 6
    else if j = 0 ∧ i = 6 then v 7
    else if j = 1 ∧ i = 5 then v 4 - v 5
    else 0
  refine ⟨M, ?_⟩
  rw [constraintV0_apply]
  ext k
  fin_cases k <;> simp [M]

lemma finrank_V0 : Module.finrank K (V0 (K := K)) = 13 := by
  have h := finrank_ker_surjective (K := K) (constraintV0 (K := K))
    (constraintV0_surjective (K := K))
  change Module.finrank K (LinearMap.ker (constraintV0 (K := K))) = 13
  rw [h]
  norm_num

/-! ## First-column map on `K₄` -/

/-- The linear map `K₄ → K³` taking `(M₄₀, M₅₀, M₆₀)`. -/
noncomputable def colMap : ZpdAffineRankA4.K4 (K := K) →ₗ[K] (Fin 3 → K) where
  toFun M := ![M.1 4 0, M.1 5 0, M.1 6 0]
  map_add' M N := by
    funext j
    fin_cases j <;> rfl
  map_smul' c M := by
    funext j
    fin_cases j <;> rfl

lemma colMap_apply (M : ZpdAffineRankA4.K4 (K := K)) :
    colMap M = ![M.1 4 0, M.1 5 0, M.1 6 0] := rfl

@[simp] lemma colMap_zero (M : ZpdAffineRankA4.K4 (K := K)) :
    colMap M 0 = M.1 4 0 := rfl

@[simp] lemma colMap_one (M : ZpdAffineRankA4.K4 (K := K)) :
    colMap M 1 = M.1 5 0 := rfl

@[simp] lemma colMap_two (M : ZpdAffineRankA4.K4 (K := K)) :
    colMap M 2 = M.1 6 0 := rfl

lemma colMap_surjective : Function.Surjective (colMap (K := K)) := by
  intro y
  let M : M73 K := fun i j =>
    if j = 0 ∧ i = 4 then y 0
    else if j = 0 ∧ i = 5 then y 1
    else if j = 0 ∧ i = 6 then y 2
    else if j = 1 ∧ i = 5 then - y 0
    else 0
  have hMK : M ∈ ZpdAffineRankA4.K4 := by
    rw [ZpdAffineRankA4.mem_K4_iff]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [M]
  refine ⟨⟨M, hMK⟩, ?_⟩
  funext j
  fin_cases j <;> simp [colMap, M]

/-- The kernel of `colMap` is the pulled-back subspace `V₀`. -/
lemma ker_colMap_eq :
    LinearMap.ker (colMap (K := K)) = Submodule.comap (ZpdAffineRankA4.K4.subtype) V0 := by
  ext M
  constructor
  · intro hM
    have h0 := congrFun hM 0
    have h1 := congrFun hM 1
    have h2 := congrFun hM 2
    rw [colMap_zero, Pi.zero_apply] at h0
    rw [colMap_one, Pi.zero_apply] at h1
    rw [colMap_two, Pi.zero_apply] at h2
    exact (mem_V0_iff_K4 M.1 M.2).mpr ⟨h0, h1, h2⟩
  · intro hM
    rcases (mem_V0_iff_K4 M.1 M.2).mp hM with ⟨h0, h1, h2⟩
    funext j
    fin_cases j <;> simp [colMap_apply, h0, h1, h2]

/-! ## Generic two-dimensional linear algebra -/

/-- In a 2-dimensional space, a spanning set contains a linearly independent pair. -/
lemma exists_linearIndependent_pair_of_span_eq_top
    {W : Type*} [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    (hW : Module.finrank K W = 2) {T : Set W}
    (hspan : Submodule.span K T = ⊤) :
    ∃ u ∈ T, ∃ v ∈ T, LinearIndependent K ![u, v] := by
  classical
  by_contra hno
  have hno' : ∀ u ∈ T, ∀ v ∈ T, ¬ LinearIndependent K ![u, v] := by
    intro u hu v hv h
    exact hno ⟨u, hu, v, hv, h⟩
  have hex : ∃ u ∈ T, u ≠ 0 := by
    by_contra h
    have hall : ∀ x ∈ T, x = 0 := by
      intro x hx
      by_contra hx0
      exact h ⟨x, hx, hx0⟩
    have hbot : Submodule.span K T = ⊥ := by
      rw [Submodule.span_eq_bot]
      exact hall
    rw [hspan] at hbot
    have h0 : Module.finrank K (⊤ : Submodule K W) = 0 := by
      rw [hbot, finrank_bot]
    rw [finrank_top, hW] at h0
    norm_num at h0
  obtain ⟨u0, hu0T, hu0ne⟩ := hex
  have hprop : ∀ v ∈ T, ∃ c : K, v = c • u0 := by
    intro v hv
    by_contra hc
    have hli : LinearIndependent K ![u0, v] := by
      rw [LinearIndependent.pair_iff]
      intro s t hst
      by_cases hs : s = 0
      · subst s
        simp only [zero_smul, zero_add] at hst
        have ht : t = 0 := by
          by_contra ht
          have hv0 : v = 0 := (smul_eq_zero.mp hst).resolve_left ht
          exact hc ⟨0, by simp only [zero_smul, hv0]⟩
        exact ⟨rfl, ht⟩
      · exfalso
        have htne : t ≠ 0 := by
          intro ht
          rw [ht, zero_smul, add_zero] at hst
          exact hs ((smul_eq_zero.mp hst).resolve_right hu0ne)
        have htv : t • v = -(s • u0) := by
          rw [eq_neg_iff_add_eq_zero, add_comm]
          exact hst
        apply hc
        refine ⟨-(t⁻¹ * s), ?_⟩
        calc v = t⁻¹ • (t • v) := by
              rw [smul_smul, inv_mul_cancel₀ htne, one_smul]
          _ = t⁻¹ • (-(s • u0)) := by rw [htv]
          _ = (-(t⁻¹ * s)) • u0 := by
              rw [smul_neg, smul_smul, neg_smul]
    exact hno' u0 hu0T v hv hli
  have hTle : T ⊆ (Submodule.span K ({u0} : Set W) : Set W) := by
    intro v hv
    obtain ⟨c, rfl⟩ := hprop v hv
    exact Submodule.smul_mem _ c (Submodule.subset_span (by simp))
  have hspan_le : Submodule.span K T ≤ Submodule.span K ({u0} : Set W) :=
    Submodule.span_le.mpr hTle
  have hdimle := Submodule.finrank_mono hspan_le
  rw [hspan, finrank_top, hW, finrank_span_singleton (v := u0) hu0ne] at hdimle
  norm_num at hdimle


/-! ## The bad span `S_w` and the slice lemma -/

/-- Nonzero rank-one matrices of `K₄` on which `wᵀ` does not vanish. -/
def badSet (w : Fin 7 → K) : Set (M73 K) :=
  {A | A ∈ ZpdAffineRankA4.K4 ∧ Matrix.rank A = 1 ∧ wRow w A ≠ 0}

/-- `S_w` is the span of `badSet w`. -/
noncomputable def badSpan (w : Fin 7 → K) : Submodule K (M73 K) :=
  Submodule.span K (badSet w)

lemma badSpan_le_K4 (w : Fin 7 → K) :
    badSpan w ≤ ZpdAffineRankA4.K4 := by
  apply Submodule.span_le.mpr
  rintro A ⟨hA, -, -⟩
  exact hA

lemma outer_mem_badSpan_of_good
    (w : Fin 7 → K) (v : Fin 3 → K) (hv : v ≠ 0)
    (u0 : Fin 7 → K) (h0K : outer u0 v ∈ ZpdAffineRankA4.K4)
    (hw0 : w ⬝ᵥ u0 ≠ 0)
    (u : Fin 7 → K) (huK : outer u v ∈ ZpdAffineRankA4.K4) :
    outer u v ∈ badSpan w := by
  let c : K := w ⬝ᵥ u0
  have hc : c ≠ 0 := hw0
  let a : K := (1 - w ⬝ᵥ u) / c
  let u1 : Fin 7 → K := u + a • u0
  have h1K : outer u1 v ∈ ZpdAffineRankA4.K4 := by
    have hlin : outer u1 v = outer u v + a • outer u0 v := by
      change outerLM v u1 = outerLM v u + a • outerLM v u0
      dsimp only [u1]
      rw [map_add, map_smul]
    rw [hlin]
    exact ZpdAffineRankA4.K4.add_mem huK (ZpdAffineRankA4.K4.smul_mem a h0K)
  have hw1 : w ⬝ᵥ u1 = 1 := by
    have hlin : w ⬝ᵥ u1 = w ⬝ᵥ u + a * (w ⬝ᵥ u0) := by
      simp only [u1, dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [show (∑ x, w x * (u x + a * u0 x)) =
          ∑ x, (w x * u x + w x * (a * u0 x)) by
        apply Finset.sum_congr rfl
        intro i _
        ring]
      rw [Finset.sum_add_distrib]
      congr 1
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [hlin]
    have hac : a * c = 1 - w ⬝ᵥ u := by
      dsimp [a]
      field_simp [hc]
    have h := congrArg (fun x => w ⬝ᵥ u + x) hac
    -- h : w·u + a*c = w·u + (1 - w·u)
    dsimp [c] at h
    rw [h]
    ring
  have hu1ne : u1 ≠ 0 := by
    intro h0
    rw [h0, dotProduct_zero] at hw1
    norm_num at hw1
  have hu0ne : u0 ≠ 0 := by
    intro h0
    rw [h0, dotProduct_zero] at hw0
    exact hw0 rfl
  have h1mem : outer u1 v ∈ badSpan w := by
    apply Submodule.subset_span
    refine ⟨h1K, rank_outer_eq_one u1 v hu1ne hv, ?_⟩
    rw [wRow_outer_ne_zero_iff w u1 v hv]
    rw [hw1]
    norm_num
  have h0mem : outer u0 v ∈ badSpan w := by
    apply Submodule.subset_span
    refine ⟨h0K, rank_outer_eq_one u0 v hu0ne hv, ?_⟩
    rw [wRow_outer_ne_zero_iff w u0 v hv]
    exact hw0
  have hdecomp : outer u v = outer u1 v - a • outer u0 v := by
    have hlin : outer u1 v = outer u v + a • outer u0 v := by
      change outerLM v u1 = outerLM v u + a • outerLM v u0
      dsimp only [u1]
      rw [map_add, map_smul]
    rw [hlin]; abel
  rw [hdecomp]
  exact Submodule.sub_mem _ h1mem (Submodule.smul_mem _ a h0mem)

/-! ## Two-dimensional independence helpers -/

/-- If `![a, z]` is not independent and `z ≠ 0`, then `a` is a multiple of `z`. -/
lemma eq_smul_of_not_linearIndependent_pair {W : Type*} [AddCommGroup W] [Module K W]
    {a z : W} (hz : z ≠ 0) (h : ¬ LinearIndependent K ![a, z]) :
    ∃ c : K, a = c • z := by
  rw [LinearIndependent.pair_iff] at h
  push_neg at h
  obtain ⟨s, t, hst, hne⟩ := h
  have hs : s ≠ 0 := by
    intro hs0
    have htne : t ≠ 0 := hne hs0
    rw [hs0, zero_smul, zero_add] at hst
    exact hz ((smul_eq_zero.mp hst).resolve_left htne)
  refine ⟨-(s⁻¹ * t), ?_⟩
  calc a = s⁻¹ • (s • a) := by
        rw [smul_smul, inv_mul_cancel₀ hs, one_smul]
    _ = s⁻¹ • (-(t • z)) := by
        have hsa : s • a = -(t • z) := (eq_neg_iff_add_eq_zero).mpr hst
        rw [hsa]
    _ = (-(s⁻¹ * t)) • z := by
        rw [smul_neg, smul_smul, neg_smul]

/-- In dimension two, if `![a, b]` is independent and `z ≠ 0`, then either
`![a, z]` or `![b, z]` is independent. -/
lemma pair_indep_left_or_right {W : Type*} [AddCommGroup W] [Module K W]
    {a b z : W} (hab : LinearIndependent K ![a, b]) (hz : z ≠ 0) :
    LinearIndependent K ![a, z] ∨ LinearIndependent K ![b, z] := by
  by_contra h
  have ha : ¬ LinearIndependent K ![a, z] := fun hh => h (Or.inl hh)
  have hb : ¬ LinearIndependent K ![b, z] := fun hh => h (Or.inr hh)
  obtain ⟨c1, hc1⟩ := eq_smul_of_not_linearIndependent_pair hz ha
  obtain ⟨c2, hc2⟩ := eq_smul_of_not_linearIndependent_pair hz hb
  have hzero : c2 • a + (-c1) • b = 0 := by
    rw [hc1, hc2, smul_smul, smul_smul]
    rw [show (c2 * c1) • z + ((-c1) * c2) • z =
        ((c2 * c1) + ((-c1) * c2)) • z by rw [add_smul]]
    rw [show (c2 * c1) + ((-c1) * c2) = 0 by ring, zero_smul]
  have hli := hab
  rw [LinearIndependent.pair_iff] at hli
  obtain ⟨hc2zero, hc1neg⟩ := hli c2 (-c1) hzero
  have hc1zero : c1 = 0 := by rw [neg_eq_zero] at hc1neg; exact hc1neg
  have ha0 : a = 0 := by rw [hc1, hc1zero, zero_smul]
  have hb0 : b = 0 := by rw [hc2, hc2zero, zero_smul]
  have hcontra := hli 1 0 (by rw [ha0, hb0]; simp)
  exact one_ne_zero hcontra.1

/-! ## The rank-one basis of `K₄` as vectors of `K₄` -/

/-- The `k`-th rank-one basis matrix of `K₄`, as an element of `K₄`. -/
noncomputable def K4BasisSub (k : Fin 16) : ZpdAffineRankA4.K4 (K := K) :=
  ⟨ZpdAffineRankA4.K4Basis (K := K) k, ZpdAffineRankA4.K4Basis_mem_K4 (K := K) k⟩

@[simp] lemma K4BasisSub_val (k : Fin 16) :
    (K4BasisSub (K := K) k).1 = ZpdAffineRankA4.K4Basis (K := K) k := rfl

lemma rank_K4BasisSub (k : Fin 16) : Matrix.rank (K4BasisSub (K := K) k).1 = 1 :=
  ZpdAffineRankA4.rank_K4Basis (K := K) k

lemma span_K4BasisSub_eq_top :
    Submodule.span K (Set.range (K4BasisSub (K := K))) = ⊤ := by
  rw [Submodule.eq_top_iff']
  intro x
  have hsum := ZpdAffineRankA4.sum_K4Coeff_smul_K4Basis (K := K) x.1 x.2
  have hx : x = ∑ k : Fin 16, ZpdAffineRankA4.K4Coeff (K := K) x.1 k •
      K4BasisSub (K := K) k := by
    apply Subtype.ext
    simpa [K4BasisSub] using hsum.symm
  rw [hx]
  exact Submodule.sum_mem _ fun k _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)


/-! ## Realizing a codimension-two affine subspace of `K₄` as a fibre -/

/-- A codimension-two affine subspace `T ⊆ K₄` avoiding zero is the fibre
`π⁻¹(b)` of a surjective linear map `π : K₄ → K²` whose kernel is
`T.direction`, and `b ≠ 0`. -/
lemma exists_fibre_codim2
    (T : AffineSubspace K (M73 K))
    (hTcont : AffContained T (ZpdAffineRankA4.K4))
    (hcodim : AffCodim (ZpdAffineRankA4.K4) T = 2)
    (h0 : (0 : M73 K) ∉ (T : Set (M73 K))) :
    ∃ (π : ZpdAffineRankA4.K4 (K := K) →ₗ[K] (Fin 2 → K)) (b : Fin 2 → K),
      Function.Surjective π ∧
      LinearMap.ker π = Submodule.comap (ZpdAffineRankA4.K4.subtype) T.direction ∧
      (∀ A (hA : A ∈ ZpdAffineRankA4.K4), π ⟨A, hA⟩ = b ↔ A ∈ T) ∧
      b ≠ 0 := by
  classical
  -- `T` is nonempty: an empty affine subspace has zero direction.
  have hTne : (T : Set (M73 K)).Nonempty := by
    by_contra hne
    rw [Set.not_nonempty_iff_eq_empty] at hne
    have hdirbot : T.direction = ⊥ := by
      rw [AffineSubspace.direction_eq_vectorSpan, hne]
      exact vectorSpan_empty (k := K) (V := M73 K) (P := M73 K)
    have hfin : Module.finrank K T.direction = 0 := by
      rw [hdirbot, finrank_bot]
    have hc := hcodim
    unfold AffCodim at hc
    rw [ZpdAffineRankA4.finrank_K4, hfin] at hc
    norm_num at hc
  obtain ⟨p, hpT⟩ := hTne
  have hTne2 : (T : Set (M73 K)).Nonempty := ⟨p, hpT⟩
  have hpV : p ∈ ZpdAffineRankA4.K4 := hTcont p hpT
  -- The direction of `T` lies in `K₄`.
  have hDK4 : T.direction ≤ ZpdAffineRankA4.K4 := by
    intro d hd
    rw [AffineSubspace.mem_direction_iff_eq_vsub hTne2] at hd
    rcases hd with ⟨p1, hp1, p2, hp2, rfl⟩
    have hsub : p1 -ᵥ p2 = p1 - p2 := vsub_eq_sub p1 p2
    have hp1K : p1 ∈ ZpdAffineRankA4.K4 := hTcont p1 hp1
    have hp2K : p2 ∈ ZpdAffineRankA4.K4 := hTcont p2 hp2
    rw [hsub]
    exact Submodule.sub_mem (ZpdAffineRankA4.K4 (K := K)) hp1K hp2K
  have hDfin : Module.finrank K T.direction = 14 := by
    have hDle : Module.finrank K T.direction ≤ Module.finrank K (ZpdAffineRankA4.K4) :=
      Submodule.finrank_mono hDK4
    have hc := hcodim
    unfold AffCodim at hc
    have h := (Nat.sub_eq_iff_eq_add hDle).mp hc
    rw [ZpdAffineRankA4.finrank_K4] at h
    -- h : 16 = finrank + 2
    have h' : 2 + Module.finrank K T.direction = 14 + 2 := by
      rw [← h]
    exact Nat.add_left_cancel h'
  let Dv : Submodule K (ZpdAffineRankA4.K4 (K := K)) :=
    Submodule.comap (ZpdAffineRankA4.K4 (K := K)).subtype T.direction
  have hDvfin : Module.finrank K Dv = 14 := by
    have he := Submodule.comapSubtypeEquivOfLe hDK4
    exact he.finrank_eq.trans hDfin
  have hquot : Module.finrank K (ZpdAffineRankA4.K4 (K := K) ⧸ Dv) = 2 := by
    have hrn := Submodule.finrank_quotient_add_finrank (R := K)
      (M := ZpdAffineRankA4.K4 (K := K)) (N := Dv)
    rw [ZpdAffineRankA4.finrank_K4, hDvfin] at hrn
    have h2 : Module.finrank K (ZpdAffineRankA4.K4 (K := K) ⧸ Dv) + 14 = 2 + 14 := by
      rw [hrn]
    exact Nat.add_right_cancel h2
  let eQ : (ZpdAffineRankA4.K4 (K := K) ⧸ Dv) ≃ₗ[K] (Fin 2 → K) :=
    LinearEquiv.ofFinrankEq (R := K)
      (M := ZpdAffineRankA4.K4 (K := K) ⧸ Dv) (M' := Fin 2 → K) (by
        rw [hquot, Module.finrank_fin_fun])
  let π : ZpdAffineRankA4.K4 (K := K) →ₗ[K] (Fin 2 → K) :=
    eQ.toLinearMap.comp Dv.mkQ
  have hπsurj : Function.Surjective π :=
    eQ.surjective.comp (Submodule.mkQ_surjective Dv)
  have hπker : LinearMap.ker π = Dv := by
    ext x
    constructor
    · intro hx
      have hx' : eQ (Dv.mkQ x) = 0 := hx
      have hmk0 : Dv.mkQ x = 0 := by
        apply eQ.injective
        rw [hx', map_zero]
      exact (Submodule.Quotient.mk_eq_zero Dv).mp hmk0
    · intro hx
      have hmk0 : Dv.mkQ x = 0 := (Submodule.Quotient.mk_eq_zero Dv).mpr hx
      change eQ (Dv.mkQ x) = 0
      rw [hmk0, map_zero]
  let b : Fin 2 → K := π ⟨p, hpV⟩
  have hfibre : ∀ A (hA : A ∈ ZpdAffineRankA4.K4), π ⟨A, hA⟩ = b ↔ A ∈ T := by
    intro A hA
    constructor
    · intro hπA
      have hmk_eq : Dv.mkQ ⟨A, hA⟩ = Dv.mkQ ⟨p, hpV⟩ := by
        apply eQ.injective
        exact hπA
      have hker0 : Dv.mkQ (⟨A, hA⟩ - ⟨p, hpV⟩) = 0 := by
        rw [map_sub, hmk_eq, sub_self]
      have hdiffDv : (⟨A, hA⟩ - ⟨p, hpV⟩ : ZpdAffineRankA4.K4 (K := K)) ∈ Dv := by
        have hmemker : (⟨A, hA⟩ - ⟨p, hpV⟩ : ZpdAffineRankA4.K4 (K := K)) ∈
            LinearMap.ker Dv.mkQ := LinearMap.mem_ker.mpr hker0
        rwa [Submodule.ker_mkQ] at hmemker
      have hdiffD : A - p ∈ T.direction := hdiffDv
      have hmem : (A - p) +ᵥ p ∈ T :=
        AffineSubspace.vadd_mem_of_mem_direction hdiffD hpT
      have hAeq : (A - p) + p = A := by abel
      rw [vadd_eq_add, hAeq] at hmem
      exact hmem
    · intro hAT
      have hdiffD : A -ᵥ p ∈ T.direction :=
        AffineSubspace.vsub_mem_direction hAT hpT
      have hdiffDv : (⟨A, hA⟩ - ⟨p, hpV⟩ : ZpdAffineRankA4.K4 (K := K)) ∈ Dv := by
        change A - p ∈ T.direction
        rwa [vsub_eq_sub] at hdiffD
      have hker0 : Dv.mkQ (⟨A, hA⟩ - ⟨p, hpV⟩) = 0 := by
        rw [← LinearMap.mem_ker, Submodule.ker_mkQ]
        exact hdiffDv
      have hmk_eq : Dv.mkQ ⟨A, hA⟩ = Dv.mkQ ⟨p, hpV⟩ := by
        have hsub : Dv.mkQ (⟨A, hA⟩ - ⟨p, hpV⟩) =
            Dv.mkQ ⟨A, hA⟩ - Dv.mkQ ⟨p, hpV⟩ := by rw [map_sub]
        rw [hsub] at hker0
        exact sub_eq_zero.mp hker0
      change eQ (Dv.mkQ ⟨A, hA⟩) = b
      rw [hmk_eq]
      rfl
  have hb0 : b ≠ 0 := by
    intro hb
    have h0T : (0 : M73 K) ∈ T := by
      apply (hfibre 0 (ZpdAffineRankA4.K4.zero_mem)).mp
      show π (0 : ZpdAffineRankA4.K4 (K := K)) = b
      rw [map_zero]
      exact hb.symm
    exact h0 h0T
  exact ⟨π, b, hπsurj, hπker, hfibre, hb0⟩


/-! ## Coordinate vectors `v = (0,v₁,v₂)` and `v = (1,a,b)` -/

/-- Bottom three coordinates of `w ∈ K⁷`. -/
noncomputable abbrev wBot (w : Fin 7 → K) : Fin 3 → K := ![w 4, w 5, w 6]

/-- The vector `(0, v₁, v₂) ∈ K³`. -/
noncomputable abbrev vZero0 (v1 v2 : K) : Fin 3 → K := ![0, v1, v2]

/-- The vector `(1, a, b) ∈ K³`. -/
noncomputable abbrev vOne (a b : K) : Fin 3 → K := ![1, a, b]

@[simp] lemma wBot_apply_zero (w : Fin 7 → K) : wBot w 0 = w 4 := rfl
@[simp] lemma wBot_apply_one (w : Fin 7 → K) : wBot w 1 = w 5 := rfl
@[simp] lemma wBot_apply_two (w : Fin 7 → K) : wBot w 2 = w 6 := rfl
@[simp] lemma vZero0_apply_zero (v1 v2 : K) : vZero0 v1 v2 0 = 0 := rfl
@[simp] lemma vZero0_apply_one (v1 v2 : K) : vZero0 v1 v2 1 = v1 := rfl
@[simp] lemma vZero0_apply_two (v1 v2 : K) : vZero0 v1 v2 2 = v2 := rfl
@[simp] lemma vOne_apply_zero (a b : K) : vOne a b 0 = 1 := rfl
@[simp] lemma vOne_apply_one (a b : K) : vOne a b 1 = a := rfl
@[simp] lemma vOne_apply_two (a b : K) : vOne a b 2 = b := rfl

lemma vZero0_ne_zero_iff (v1 v2 : K) : vZero0 v1 v2 ≠ 0 ↔ v1 ≠ 0 ∨ v2 ≠ 0 := by
  constructor
  · intro hv
    by_contra h
    have h1 : v1 = 0 := by by_contra h1; exact h (Or.inl h1)
    have h2 : v2 = 0 := by by_contra h2; exact h (Or.inr h2)
    apply hv
    funext j
    fin_cases j <;> simp [h1, h2]
  · intro h hv
    rcases h with h1 | h2
    · apply h1
      have := congrFun hv 1
      simpa using this
    · apply h2
      have := congrFun hv 2
      simpa using this

/-- Membership of an outer product in `K₄`. -/
lemma outer_mem_K4_iff (u : Fin 7 → K) (v : Fin 3 → K) :
    outer u v ∈ ZpdAffineRankA4.K4 ↔
      u 0 * v 0 = 0 ∧ u 1 * v 0 = 0 ∧ u 2 * v 0 = 0 ∧ u 3 * v 0 = 0 ∧
        u 4 * v 0 + u 5 * v 1 + u 6 * v 2 = 0 := by
  rw [ZpdAffineRankA4.mem_K4_iff]
  simp only [outer_apply]

/-- For any `a, b`, if `w_bot` is not proportional to `(1,a,b)`, there is a
vector `u₀` with `u₀ (1,a,b)ᵀ ∈ K₄` and `w · u₀ ≠ 0`. -/
lemma exists_good_u_one (w : Fin 7 → K) (a b : K)
    (hnot : ¬ PropLine (wBot w) (vOne a b)) :
    ∃ u0 : Fin 7 → K,
      outer u0 (vOne a b) ∈ ZpdAffineRankA4.K4 ∧ w ⬝ᵥ u0 ≠ 0 := by
  classical
  by_cases hA : -a * w 4 + w 5 ≠ 0
  · refine ⟨![0, 0, 0, 0, -a, 1, 0], ?_, ?_⟩
    · rw [outer_mem_K4_iff]
      refine ⟨by simp [vOne], by simp [vOne], by simp [vOne], by simp [vOne], ?_⟩
      simp [vOne]
    · have hdot : w ⬝ᵥ ![0, 0, 0, 0, -a, 1, 0] = -a * w 4 + w 5 := by
        simp [dotProduct, Fin.sum_univ_seven]
        ring
      rw [hdot]
      exact hA
  · have hA0 : -a * w 4 + w 5 = 0 := not_not.mp hA
    by_cases hB : -b * w 4 + w 6 ≠ 0
    · refine ⟨![0, 0, 0, 0, -b, 0, 1], ?_, ?_⟩
      · rw [outer_mem_K4_iff]
        refine ⟨by simp [vOne], by simp [vOne], by simp [vOne], by simp [vOne], ?_⟩
        simp [vOne]
      · have hdot : w ⬝ᵥ ![0, 0, 0, 0, -b, 0, 1] = -b * w 4 + w 6 := by
          simp [dotProduct, Fin.sum_univ_seven]
          ring
        rw [hdot]
        exact hB
    · exfalso
      have hB0 : -b * w 4 + w 6 = 0 := not_not.mp hB
      have hw5 : w 5 = a * w 4 := by
        have h := eq_neg_of_add_eq_zero_right hA0
        calc w 5 = -(-a * w 4) := h
          _ = a * w 4 := by ring
      have hw6 : w 6 = b * w 4 := by
        have h := eq_neg_of_add_eq_zero_right hB0
        calc w 6 = -(-b * w 4) := h
          _ = b * w 4 := by ring
      apply hnot
      refine ⟨w 4, ?_⟩
      funext j
      fin_cases j <;> simp [wBot, vOne, hw5, hw6, mul_comm]

/-- If `w₄ = 0`, `w_bot = (0,w₅,w₆)` is not proportional to
`(0,v₁,v₂) ≠ 0`, then there is `u₀` with `u₀ (0,v₁,v₂)ᵀ ∈ K₄` and
`w · u₀ ≠ 0`. -/
lemma exists_good_u_zero (w : Fin 7 → K) (v1 v2 : K)
    (hv : v1 ≠ 0 ∨ v2 ≠ 0) (hw4 : w 4 = 0)
    (hnot : ¬ PropLine (wBot w) (vZero0 v1 v2)) :
    ∃ u0 : Fin 7 → K,
      outer u0 (vZero0 v1 v2) ∈ ZpdAffineRankA4.K4 ∧ w ⬝ᵥ u0 ≠ 0 := by
  classical
  have hdet : w 6 * v1 - w 5 * v2 ≠ 0 := by
    intro h0
    apply hnot
    have hEq : w 6 * v1 = w 5 * v2 := sub_eq_zero.mp h0
    by_cases hv1 : v1 ≠ 0
    · refine ⟨w 5 / v1, ?_⟩
      funext j
      fin_cases j <;> simp [wBot, vZero0, hw4]
      · field_simp [hv1]
      · field_simp [hv1]
        exact hEq
    · have hv1z : v1 = 0 := by
        by_contra h; exact hv1 h
      have hv2 : v2 ≠ 0 := by
        rcases hv with h | h
        · exact absurd h hv1
        · exact h
      have hw5 : w 5 = 0 := by
        have h0' : -(w 5 * v2) = 0 := by
          rw [hv1z, mul_zero, zero_sub] at h0
          exact h0
        have hmul : w 5 * v2 = 0 := neg_eq_zero.mp h0'
        exact (mul_eq_zero.mp hmul).resolve_right hv2
      refine ⟨w 6 / v2, ?_⟩
      funext j
      fin_cases j <;> simp [wBot, vZero0, hw4, hv1z, hw5]
      field_simp [hv2]
  refine ⟨![0, 0, 0, 0, 0, -v2, v1], ?_, ?_⟩
  · rw [outer_mem_K4_iff]
    refine ⟨by simp [vZero0], by simp [vZero0], by simp [vZero0], by simp [vZero0], ?_⟩
    simp [vZero0]
    ring
  · have hdot : w ⬝ᵥ ![0, 0, 0, 0, 0, -v2, v1] = w 6 * v1 - w 5 * v2 := by
      simp [dotProduct, Fin.sum_univ_seven]
      ring
    rw [hdot]
    exact hdet

/-! ## The missing half: proof of `PairDichotomy 3 (paperK4)` -/

section PairDichotomyK4Proof

/-! ### Rank and dimension arithmetic -/

lemma rank_eq_two_of_le_two_of_not_le_one {A : M73 K}
    (hle : Matrix.rank A ≤ 2) (hnot : ¬ Matrix.rank A ≤ 1) :
    Matrix.rank A = 2 := by
  have h : 1 < Matrix.rank A := not_le.mp hnot
  have h2 : 2 ≤ Matrix.rank A := Nat.succ_le_of_lt h
  exact le_antisymm hle h2

lemma finrank_ker_add_finrank_of_surjective
    {V W : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    (f : V →ₗ[K] W) (hf : Function.Surjective f) :
    Module.finrank K W + Module.finrank K (LinearMap.ker f) = Module.finrank K V := by
  have hrn := LinearMap.finrank_range_add_finrank_ker f
  rw [LinearMap.range_eq_top_of_surjective f hf, finrank_top] at hrn
  exact hrn

lemma finrank_ker_pi_eq_fourteen
    (π : ZpdAffineRankA4.K4 (K := K) →ₗ[K] (Fin 2 → K))
    (hπ : Function.Surjective π) :
    Module.finrank K (LinearMap.ker π) = 14 := by
  have h := finrank_ker_add_finrank_of_surjective (K := K) π hπ
  have h2 : Module.finrank K (Fin 2 → K) = 2 := Module.finrank_fin_fun (R := K)
  rw [h2, ZpdAffineRankA4.finrank_K4] at h
  have h' : 2 + Module.finrank K (LinearMap.ker π) = 2 + 14 := by
    rw [h]
  exact Nat.add_left_cancel h'

/-! ### The rank-one locus of `K₄` -/

/-- Nonzero rank-one matrices of `K₄`. -/
def rankOneK4 : Set (M73 K) :=
  {A | A ∈ ZpdAffineRankA4.K4 (K := K) ∧ Matrix.rank A = 1}

lemma K4Basis_mem_rankOneK4 (k : Fin 16) :
    ZpdAffineRankA4.K4Basis (K := K) k ∈ rankOneK4 (K := K) :=
  ⟨ZpdAffineRankA4.K4Basis_mem_K4 (K := K) k,
    ZpdAffineRankA4.rank_K4Basis (K := K) k⟩

lemma span_rankOneK4_le :
    Submodule.span K (rankOneK4 (K := K)) ≤ ZpdAffineRankA4.K4 (K := K) := by
  rw [Submodule.span_le]
  rintro A ⟨hA, -⟩
  exact hA

lemma span_rankOneK4 :
    Submodule.span K (rankOneK4 (K := K)) = ZpdAffineRankA4.K4 (K := K) := by
  apply le_antisymm span_rankOneK4_le
  rw [← (ZpdAffineRankA4.rank_one_bases_K4 (K := K)).2]
  apply Submodule.span_mono
  rintro A ⟨k, rfl⟩
  exact K4Basis_mem_rankOneK4 k

/-- Subtype version of `rankOneK4`: the rank-one locus inside `K₄` itself. -/
def rankOneK4Sub : Set (ZpdAffineRankA4.K4 (K := K)) :=
  {x | x.1 ∈ rankOneK4 (K := K)}

/-- If `π` is onto `K²`, then `π` takes two elements of `rankOneK4` to
linearly independent vectors. -/
lemma exists_independent_images_of_surjective
    (π : ZpdAffineRankA4.K4 (K := K) →ₗ[K] (Fin 2 → K))
    (hπ : Function.Surjective π) :
    ∃ R ∈ rankOneK4Sub (K := K), ∃ S ∈ rankOneK4Sub (K := K),
      LinearIndependent K ![π R, π S] := by
  classical
  have hspan : Submodule.span K (π '' rankOneK4Sub (K := K)) = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro q
    obtain ⟨x, hxq⟩ := hπ q
    have hmem : (x : M73 K) ∈ Submodule.span K (rankOneK4 (K := K)) := by
      rw [span_rankOneK4]
      exact x.2
    have hx : π x ∈ Submodule.span K (π '' rankOneK4Sub (K := K)) := by
      refine Submodule.span_induction (p := fun M _ =>
        ∀ (hMK : M ∈ ZpdAffineRankA4.K4 (K := K)),
          π ⟨M, hMK⟩ ∈ Submodule.span K (π '' rankOneK4Sub (K := K)))
        ?_ ?_ ?_ ?_ hmem x.2
      · intro A hA hAK
        exact Submodule.subset_span ⟨⟨A, hAK⟩, hA, rfl⟩
      · intro h0
        have hzero : (⟨(0 : M73 K), h0⟩ : ZpdAffineRankA4.K4 (K := K)) = 0 := by
          apply Subtype.ext
          rfl
        rw [hzero, map_zero]
        exact Submodule.zero_mem _
      · intro A B hAs hBs ihA ihB hAB
        have hAK : A ∈ ZpdAffineRankA4.K4 (K := K) := span_rankOneK4_le hAs
        have hBK : B ∈ ZpdAffineRankA4.K4 (K := K) := span_rankOneK4_le hBs
        have hsum : (⟨A + B, hAB⟩ : ZpdAffineRankA4.K4 (K := K)) =
            ⟨A, hAK⟩ + ⟨B, hBK⟩ := by
          apply Subtype.ext
          rfl
        rw [hsum, map_add]
        exact Submodule.add_mem _ (ihA hAK) (ihB hBK)
      · intro c A hAs ih hcA
        have hAK : A ∈ ZpdAffineRankA4.K4 (K := K) := span_rankOneK4_le hAs
        have hsm : (⟨c • A, hcA⟩ : ZpdAffineRankA4.K4 (K := K)) =
            c • ⟨A, hAK⟩ := by
          apply Subtype.ext
          rfl
        rw [hsm, map_smul]
        exact Submodule.smul_mem _ c (ih hAK)
    have hxq' : π x = q := hxq
    rwa [hxq'] at hx
  have hfin : Module.finrank K (Fin 2 → K) = 2 := Module.finrank_fin_fun (R := K)
  obtain ⟨u, huT, v, hvT, hind⟩ :=
    exists_linearIndependent_pair_of_span_eq_top (K := K) (W := Fin 2 → K) hfin hspan
  rcases huT with ⟨R, hR, rfl⟩
  rcases hvT with ⟨S, hS, rfl⟩
  exact ⟨R, hR, S, hS, hind⟩

/-! ### Coordinate vectors and slices -/

lemma dprod_e7 (w : Fin 7 → K) (i : Fin 7) :
    w ⬝ᵥ ZpdAffineRankA4.e7 (K := K) i = w i := by
  rw [dotProduct, Finset.sum_eq_single i]
  · simp [ZpdAffineRankA4.e7]
  · intro j _ hj
    simp [ZpdAffineRankA4.e7, Pi.single_apply, hj]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

lemma vZero0_ne_zero_of (a b : K) (h : a ≠ 0 ∨ b ≠ 0) :
    vZero0 (K := K) a b ≠ 0 := by
  intro hv
  rcases h with ha | hb
  · apply ha
    have h1 := congrFun hv 1
    simpa [vZero0] using h1
  · apply hb
    have h2 := congrFun hv 2
    simpa [vZero0] using h2

lemma vZero0_10_ne_zero : vZero0 (K := K) 1 0 ≠ 0 :=
  vZero0_ne_zero_of 1 0 (Or.inl one_ne_zero)

lemma vZero0_01_ne_zero : vZero0 (K := K) 0 1 ≠ 0 :=
  vZero0_ne_zero_of 0 1 (Or.inr one_ne_zero)

lemma vZero0_11_ne_zero : vZero0 (K := K) 1 1 ≠ 0 :=
  vZero0_ne_zero_of 1 1 (Or.inl one_ne_zero)

lemma outer_vZero0_10_mem_K4 (u : Fin 7 → K) (h : u 5 = 0) :
    outer u (vZero0 (K := K) 1 0) ∈ ZpdAffineRankA4.K4 := by
  rw [outer_mem_K4_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [vZero0, h]

lemma outer_vZero0_01_mem_K4 (u : Fin 7 → K) (h : u 6 = 0) :
    outer u (vZero0 (K := K) 0 1) ∈ ZpdAffineRankA4.K4 := by
  rw [outer_mem_K4_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [vZero0, h]

lemma outer_vZero0_11_mem_K4 (u : Fin 7 → K) (h : u 5 + u 6 = 0) :
    outer u (vZero0 (K := K) 1 1) ∈ ZpdAffineRankA4.K4 := by
  rw [outer_mem_K4_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [vZero0, h]

lemma vOne_ne_zero (a b : K) : vOne (K := K) a b ≠ 0 := by
  intro hv
  have h := congrFun hv 0
  simp [vOne] at h

/-- If some `w_j` with `j < 5` is nonzero, then `V₀` is contained in the
bad span `S_w`. -/
lemma V0_le_badSpan_of_good_row (w : Fin 7 → K) (j0 : Fin 7)
    (hj0 : (j0 : ℕ) < 5) (hwj0 : w j0 ≠ 0) :
    V0 (K := K) ≤ badSpan w := by
  intro M hM
  rcases (mem_V0_iff M).mp hM with ⟨h00, h10, h20, h30, htr, h40, h50, h60⟩
  have htrace : M 5 1 + M 6 2 = 0 := by
    have h := htr
    rw [h40] at h
    simpa using h
  let e := ZpdAffineRankA4.e7 (K := K)
  let v10 : Fin 3 → K := vZero0 (K := K) 1 0
  let v01 : Fin 3 → K := vZero0 (K := K) 0 1
  let v11 : Fin 3 → K := vZero0 (K := K) 1 1
  let c1 : Fin 7 → K := fun i => M i 1
  let c2 : Fin 7 → K := fun i => M i 2
  let sc : K := M 5 1
  let dif : Fin 7 → K := fun i => (e 5 - e 6) i
  let a : Fin 7 → K := fun i => c1 i - sc * dif i
  let b : Fin 7 → K := fun i => c2 i - sc * dif i
  have ha5 : a 5 = 0 := by
    simp [a, c1, sc, dif, e, ZpdAffineRankA4.e7, Pi.single_apply]
  have hb6 : b 6 = 0 := by
    have hval : b 6 = c2 6 + sc := by
      simp [b, dif, e, ZpdAffineRankA4.e7, Pi.single_apply]
    have hc2 : c2 6 = M 6 2 := rfl
    have hsc : sc = M 5 1 := rfl
    rw [hval, hc2, hsc]
    simpa [add_comm] using htrace
  have hne5 : (5 : Fin 7) ≠ j0 := by
    intro h
    have hv : (5 : ℕ) = (j0 : ℕ) := congrArg Fin.val h
    rw [hv] at hj0
    exact lt_irrefl (j0 : ℕ) hj0
  have hne6 : (6 : Fin 7) ≠ j0 := by
    intro h
    have hv : (6 : ℕ) = (j0 : ℕ) := congrArg Fin.val h
    rw [← hv] at hj0
    exact absurd hj0 (by norm_num)
  have he5 : e j0 5 = 0 := by
    simp [e, ZpdAffineRankA4.e7, Pi.single_apply, hne5]
  have he6 : e j0 6 = 0 := by
    simp [e, ZpdAffineRankA4.e7, Pi.single_apply, hne6]
  have h0K10 : outer (e j0) v10 ∈ ZpdAffineRankA4.K4 :=
    outer_vZero0_10_mem_K4 (e j0) (by simpa [v10] using he5)
  have h0K01 : outer (e j0) v01 ∈ ZpdAffineRankA4.K4 :=
    outer_vZero0_01_mem_K4 (e j0) (by simpa [v01] using he6)
  have h0K11 : outer (e j0) v11 ∈ ZpdAffineRankA4.K4 := by
    apply outer_vZero0_11_mem_K4
    rw [he5, he6]
    norm_num
  have hw0 : w ⬝ᵥ e j0 ≠ 0 := by
    have h := dprod_e7 w j0
    exact h ▸ hwj0
  have hslice10 : ∀ u : Fin 7 → K,
      outer u v10 ∈ ZpdAffineRankA4.K4 → outer u v10 ∈ badSpan w :=
    fun u hu => outer_mem_badSpan_of_good w v10 vZero0_10_ne_zero
      (e j0) h0K10 hw0 u hu
  have hslice01 : ∀ u : Fin 7 → K,
      outer u v01 ∈ ZpdAffineRankA4.K4 → outer u v01 ∈ badSpan w :=
    fun u hu => outer_mem_badSpan_of_good w v01 vZero0_01_ne_zero
      (e j0) h0K01 hw0 u hu
  have hslice11 : ∀ u : Fin 7 → K,
      outer u v11 ∈ ZpdAffineRankA4.K4 → outer u v11 ∈ badSpan w :=
    fun u hu => outer_mem_badSpan_of_good w v11 vZero0_11_ne_zero
      (e j0) h0K11 hw0 u hu
  have hA1 : outer a v10 ∈ badSpan w :=
    hslice10 a (outer_vZero0_10_mem_K4 a (by simpa [v10] using ha5))
  have hA2 : outer b v01 ∈ badSpan w :=
    hslice01 b (outer_vZero0_01_mem_K4 b (by simpa [v01] using hb6))
  have hdifsum : (e 5 - e 6) 5 + (e 5 - e 6) 6 = 0 := by
    simp [e, ZpdAffineRankA4.e7, Pi.single_apply]
  have hA3 : outer (e 5 - e 6) v11 ∈ badSpan w :=
    hslice11 (e 5 - e 6) (outer_vZero0_11_mem_K4 (e 5 - e 6) (by simpa [v11] using hdifsum))
  have hdecomp : M = outer a v10 + outer b v01 + sc • outer (e 5 - e 6) v11 := by
    ext i j
    fin_cases j
    · fin_cases i <;>
        simp [h00, h10, h20, h30, h40, h50, h60, v10, v01, v11, vZero0, outer_apply]
    · fin_cases i <;>
        simp [a, c1, sc, dif, v10, v01, v11, vZero0, outer_apply, e,
          ZpdAffineRankA4.e7, Pi.single_apply] <;> ring
    · fin_cases i <;>
        simp [b, c2, sc, dif, v10, v01, v11, vZero0, outer_apply, e,
          ZpdAffineRankA4.e7, Pi.single_apply] <;> ring
  rw [hdecomp]
  exact Submodule.add_mem _ (Submodule.add_mem _ hA1 hA2) (Submodule.smul_mem _ sc hA3)

end PairDichotomyK4Proof


/-! ## Pairing relation for two rank-one matrices with independent `π`-images -/

lemma rank_smul_eq_one {A : M73 K} (hA : Matrix.rank A = 1) {c : K} (hc : c ≠ 0) :
    Matrix.rank (c • A) = 1 := by
  rw [Matrix.rank_smul_of_mem_nonZeroDivisors A (mem_nonZeroDivisors_of_ne_zero hc), hA]

lemma rank_smul_add_smul_le_two (A B : M73 K) (hA : Matrix.rank A = 1)
    (hB : Matrix.rank B = 1) (c d : K) :
    Matrix.rank (c • A + d • B) ≤ 2 := by
  have h := ZpdAffineRankA4.rank_add_le (c • A) (d • B)
  have hc : Matrix.rank (c • A) ≤ 1 := by
    by_cases hc0 : c = 0
    · rw [hc0, zero_smul, Matrix.rank_zero]
      norm_num
    · rw [rank_smul_eq_one hA hc0]
  have hd : Matrix.rank (d • B) ≤ 1 := by
    by_cases hd0 : d = 0
    · rw [hd0, zero_smul, Matrix.rank_zero]
      norm_num
    · rw [rank_smul_eq_one hB hd0]
  have hs : Matrix.rank (c • A) + Matrix.rank (d • B) ≤ 2 := by
    have h2 := Nat.add_le_add hc hd
    simpa using h2
  exact le_trans h hs

lemma exists_coords_of_linearIndependent_pair {x y : Fin 2 → K}
    (hli : LinearIndependent K ![x, y]) (b : Fin 2 → K) :
    ∃ a c : K, b = a • x + c • y := by
  let bas : Module.Basis (Fin 2) K (Fin 2 → K) :=
    basisOfLinearIndependentOfCardEqFinrank (K := K) hli
      (by rw [Fintype.card_fin, Module.finrank_fin_fun (R := K)])
  refine ⟨bas.repr b 0, bas.repr b 1, ?_⟩
  have h := bas.sum_repr b
  rw [Fin.sum_univ_two] at h
  have h0 : (bas 0 : Fin 2 → K) = x := by simp [bas]
  have h1 : (bas 1 : Fin 2 → K) = y := by simp [bas]
  rw [h0, h1] at h
  exact h.symm

lemma wRow_zero_of_mem_T_rank_le_two
    {τ : Submodule K (Fin 7 → K)}
    (T : AffineSubspace K (M73 K))
    (hNoLow : ∀ A ∈ T, ¬ Matrix.rank A ≤ 1)
    (hNoCol : ∀ A ∈ T, ¬ (Matrix.rank A = 2 ∧ ColPlaneNotInPerp A τ))
    {w : Fin 7 → K} (hw : w ∈ τ)
    {A : M73 K} (hAT : A ∈ T) (hA2 : Matrix.rank A ≤ 2) :
    wRow w A = 0 := by
  have hle1 : ¬ Matrix.rank A ≤ 1 := hNoLow A hAT
  have hge : 2 ≤ Matrix.rank A := by
    have h1 : 1 < Matrix.rank A := not_le.mp hle1
    exact Nat.succ_le_of_lt h1
  have hr2 : Matrix.rank A = 2 := le_antisymm hA2 hge
  have hnot : ¬ ColPlaneNotInPerp A τ := fun hc => hNoCol A hAT ⟨hr2, hc⟩
  exact wRow_eq_zero_of_not_colPlaneNotInPerp hnot hw

lemma pairing_relation
    {τ : Submodule K (Fin 7 → K)}
    (T : AffineSubspace K (M73 K))
    (hNoLow : ∀ A ∈ T, ¬ Matrix.rank A ≤ 1)
    (hNoCol : ∀ A ∈ T, ¬ (Matrix.rank A = 2 ∧ ColPlaneNotInPerp A τ))
    {w : Fin 7 → K} (hw : w ∈ τ)
    (π : ZpdAffineRankA4.K4 (K := K) →ₗ[K] (Fin 2 → K)) (b : Fin 2 → K)
    (hb : b ≠ 0)
    (hfibre : ∀ A (hA : A ∈ ZpdAffineRankA4.K4 (K := K)), π ⟨A, hA⟩ = b ↔ A ∈ T)
    {Q U : ZpdAffineRankA4.K4 (K := K)}
    (hQ : Matrix.rank Q.1 = 1) (hU : Matrix.rank U.1 = 1)
    (hind : LinearIndependent K ![π Q, π U]) :
    (wRow w Q.1 = 0 → wRow w U.1 = 0) ∧
      (wRow w Q.1 ≠ 0 → wRow w U.1 ≠ 0) ∧
      (wRow w Q.1 ≠ 0 → ∃ c : K, c ≠ 0 ∧ wRow w U.1 = c • wRow w Q.1) := by
  have hthis : ∀ A, A ∈ T → Matrix.rank A ≤ 2 → wRow w A = 0 :=
    fun A hAT hA2 => wRow_zero_of_mem_T_rank_le_two T hNoLow hNoCol hw hAT hA2
  have hnotT : ∀ X : ZpdAffineRankA4.K4 (K := K), Matrix.rank X.1 = 1 → X.1 ∉ T := by
    intro X hX hXT
    exact hNoLow X.1 hXT (le_of_eq hX)
  obtain ⟨lam, mu, hb_eq⟩ := exists_coords_of_linearIndependent_pair hind b
  have hlam : lam ≠ 0 := by
    intro hlam0
    have hb_eq' : b = mu • π U := by rw [hb_eq, hlam0, zero_smul, zero_add]
    have hmu : mu ≠ 0 := by
      intro hmu0
      rw [hmu0, zero_smul] at hb_eq'
      exact hb hb_eq'
    have hmem : (mu • U).1 ∈ T := by
      apply (hfibre (mu • U).1 (mu • U).2).mp
      change π (mu • U) = b
      rw [map_smul, hb_eq']
    have hrank : Matrix.rank (mu • U).1 = 1 := rank_smul_eq_one hU hmu
    exact hnotT (mu • U) hrank hmem
  have hmu : mu ≠ 0 := by
    intro hmu0
    have hb_eq' : b = lam • π Q := by rw [hb_eq, hmu0, zero_smul, add_zero]
    have hmem : (lam • Q).1 ∈ T := by
      apply (hfibre (lam • Q).1 (lam • Q).2).mp
      change π (lam • Q) = b
      rw [map_smul, hb_eq']
    have hrank : Matrix.rank (lam • Q).1 = 1 := rank_smul_eq_one hQ hlam
    exact hnotT (lam • Q) hrank hmem
  have hBmem : (lam • Q + mu • U).1 ∈ T := by
    apply (hfibre (lam • Q + mu • U).1 (lam • Q + mu • U).2).mp
    change π (lam • Q + mu • U) = b
    rw [map_add, map_smul, map_smul]
    exact hb_eq.symm
  have hBrankle : Matrix.rank (lam • Q + mu • U).1 ≤ 2 := by
    have h : (lam • Q + mu • U).1 = lam • Q.1 + mu • U.1 := rfl
    rw [h]
    exact rank_smul_add_smul_le_two Q.1 U.1 hQ hU lam mu
  have hBzero : wRow w (lam • Q + mu • U).1 = 0 := hthis _ hBmem hBrankle
  have hexp : wRow w (lam • Q + mu • U).1 =
      lam • wRow w Q.1 + mu • wRow w U.1 := by
    have h : (lam • Q + mu • U).1 = lam • Q.1 + mu • U.1 := rfl
    rw [h, wRow_add, wRow_smul, wRow_smul]
  rw [hexp] at hBzero
  refine ⟨?_, ?_, ?_⟩
  · intro hQ0
    have hz : mu • wRow w U.1 = 0 := by
      rw [← hBzero, hQ0, smul_zero, zero_add]
    exact (smul_eq_zero.mp hz).resolve_left hmu
  · intro hQne hU0
    apply hQne
    have hz : lam • wRow w Q.1 = 0 := by
      rw [← hBzero, hU0, smul_zero, add_zero]
    exact (smul_eq_zero.mp hz).resolve_left hlam
  · intro hQne
    refine ⟨-(lam * mu⁻¹), ?_, ?_⟩
    · intro hc
      have hz : lam * mu⁻¹ = 0 := neg_eq_zero.mp hc
      rcases mul_eq_zero.mp hz with h | h
      · exact hlam h
      · exact hmu (inv_eq_zero.mp h)
    · have hmul : mu • wRow w U.1 = (-lam) • wRow w Q.1 := by
        have h1 : mu • wRow w U.1 = -(lam • wRow w Q.1) := by
          rw [eq_neg_iff_add_eq_zero, add_comm]
          exact hBzero
        rw [h1, neg_smul]
      calc wRow w U.1 = mu⁻¹ • (mu • wRow w U.1) := by
              rw [smul_smul, inv_mul_cancel₀ hmu, one_smul]
        _ = mu⁻¹ • ((-lam) • wRow w Q.1) := by rw [hmul]
        _ = (-(lam * mu⁻¹)) • wRow w Q.1 := by
              rw [smul_smul]
              congr 1
              ring


/-! ## The perpendicular plane `v^⊥ ⊂ K³` -/

noncomputable def dotForm (v : Fin 3 → K) : (Fin 3 → K) →ₗ[K] K where
  toFun q := q ⬝ᵥ v
  map_add' x y := by
    simp only [Pi.add_apply, dotProduct]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  map_smul' c x := by
    simp only [Pi.smul_apply, smul_eq_mul, dotProduct, Finset.mul_sum, RingHom.id_apply]
    apply Finset.sum_congr rfl
    intro i _
    ring

noncomputable def perpPlane (v : Fin 3 → K) : Submodule K (Fin 3 → K) :=
  LinearMap.ker (dotForm v)

lemma mem_perpPlane_iff (v q : Fin 3 → K) : q ∈ perpPlane v ↔ q ⬝ᵥ v = 0 := by
  rw [perpPlane, LinearMap.mem_ker]
  rfl

lemma dotForm_surjective {v : Fin 3 → K} (hv : v ≠ 0) :
    Function.Surjective (dotForm v) := by
  intro y
  obtain ⟨j, hj⟩ : ∃ j, v j ≠ 0 := Function.ne_iff.mp hv
  refine ⟨Pi.single j (y * (v j)⁻¹), ?_⟩
  have hsum : (Pi.single j (y * (v j)⁻¹) ⬝ᵥ v) = y * (v j)⁻¹ * v j := by
    rw [dotProduct, Finset.sum_eq_single j]
    · simp only [Pi.single_eq_same]
    · intro i _ hi
      simp [Pi.single_eq_of_ne hi]
    · intro hj'
      exact absurd (Finset.mem_univ j) hj'
  show (Pi.single j (y * (v j)⁻¹) ⬝ᵥ v) = y
  rw [hsum, mul_assoc, inv_mul_cancel₀ hj, mul_one]

lemma finrank_perpPlane {v : Fin 3 → K} (hv : v ≠ 0) :
    Module.finrank K (perpPlane v) = 2 := by
  have hsurj := dotForm_surjective hv
  have hrn := LinearMap.finrank_range_add_finrank_ker (dotForm v)
  rw [LinearMap.range_eq_top_of_surjective _ hsurj] at hrn
  have h1 : Module.finrank K (⊤ : Submodule K K) = 1 := by
    rw [finrank_top]
    exact Module.finrank_self (R := K)
  have hdom : Module.finrank K (Fin 3 → K) = 3 := Module.finrank_fin_fun (R := K)
  rw [h1, hdom] at hrn
  have h3 : (1 : ℕ) + Module.finrank K (perpPlane v) = 1 + 2 := by
    show (1 : ℕ) + Module.finrank K (LinearMap.ker (dotForm v)) = 1 + 2
    rw [hrn]
  exact Nat.add_left_cancel h3

lemma propLine_of_perpPlane_eq {v v' : Fin 3 → K} (hv : v ≠ 0)
    (h : perpPlane v = perpPlane v') : PropLine v v' := by
  obtain ⟨j, hj⟩ : ∃ j, v j ≠ 0 := Function.ne_iff.mp hv
  have hkey : ∀ i : Fin 3, v' i * v j = v' j * v i := by
    intro i
    by_cases hij : i = j
    · subst hij
      ring
    · let q : Fin 3 → K := Pi.single i (v j) + Pi.single j (- v i)
      have hq : q ∈ perpPlane v := by
        rw [mem_perpPlane_iff]
        dsimp only [q]
        rw [add_dotProduct, single_dotProduct, single_dotProduct]
        ring
      rw [h] at hq
      rw [mem_perpPlane_iff] at hq
      have hq' : q ⬝ᵥ v' = v j * v' i - v i * v' j := by
        dsimp only [q]
        rw [add_dotProduct, single_dotProduct, single_dotProduct]
        ring
      rw [hq'] at hq
      have h0 : v j * v' i = v i * v' j := sub_eq_zero.mp hq
      calc v' i * v j = v j * v' i := by ring
        _ = v i * v' j := h0
        _ = v' j * v i := by ring
  by_cases hv'j : v' j = 0
  · exfalso
    have hv'zero : v' = 0 := by
      funext i
      have h := hkey i
      rw [hv'j, zero_mul] at h
      exact (mul_eq_zero.mp h).resolve_right hj
    have htop : perpPlane v' = ⊤ := by
      rw [eq_top_iff]
      intro q _
      rw [mem_perpPlane_iff, hv'zero, dotProduct_zero]
    rw [← h] at htop
    have hfr := finrank_perpPlane hv
    rw [htop, finrank_top, Module.finrank_fin_fun (R := K)] at hfr
    norm_num at hfr
  · refine ⟨v j / v' j, ?_⟩
    funext i
    have h := hkey i
    have h' : v i * v' j = v' i * v j := by
      rw [h]
      ring
    simp only [Pi.smul_apply, smul_eq_mul]
    calc v i = (v i * v' j) * (v' j)⁻¹ := by
          rw [mul_assoc, mul_inv_cancel₀ hv'j, mul_one]
      _ = (v' i * v j) * (v' j)⁻¹ := by rw [h']
      _ = (v j / v' j) * v' i := by
          rw [div_eq_mul_inv]
          ring

lemma perpPlane_ne_of_not_propLine {v v' : Fin 3 → K} (hv : v ≠ 0)
    (h : ¬ PropLine v v') : perpPlane v ≠ perpPlane v' :=
  fun heq => h (propLine_of_perpPlane_eq hv heq)

lemma finrank_sup_perpPlane_eq_three {v v' : Fin 3 → K} (hv : v ≠ 0) (hv' : v' ≠ 0)
    (h : ¬ PropLine v v') :
    Module.finrank K (perpPlane v ⊔ perpPlane v' : Submodule K (Fin 3 → K)) = 3 := by
  have hne : perpPlane v ≠ perpPlane v' := perpPlane_ne_of_not_propLine hv h
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq (perpPlane v) (perpPlane v')
  have hinf_lt : Module.finrank K (perpPlane v ⊓ perpPlane v' : Submodule K (Fin 3 → K)) < 2 := by
    have hle : perpPlane v ⊓ perpPlane v' ≤ perpPlane v := inf_le_left
    have hfinle : Module.finrank K (perpPlane v ⊓ perpPlane v' : Submodule K (Fin 3 → K)) ≤ 2 := by
      have := Submodule.finrank_mono hle
      rwa [finrank_perpPlane hv] at this
    by_contra hge
    have hge2 : 2 ≤ Module.finrank K (perpPlane v ⊓ perpPlane v' : Submodule K (Fin 3 → K)) := not_lt.mp hge
    have heq2 : Module.finrank K (perpPlane v ⊓ perpPlane v' : Submodule K (Fin 3 → K)) = 2 := le_antisymm hfinle hge2
    have heqsub : perpPlane v ⊓ perpPlane v' = perpPlane v := by
      apply Submodule.eq_of_le_of_finrank_eq hle
      rw [heq2, finrank_perpPlane hv]
    have hle' : perpPlane v ≤ perpPlane v' := by
      rw [← heqsub]
      exact inf_le_right
    have heq' : perpPlane v = perpPlane v' := by
      apply Submodule.eq_of_le_of_finrank_eq hle'
      rw [finrank_perpPlane hv, finrank_perpPlane hv']
    exact hne heq'
  have hinf_le1 : Module.finrank K (perpPlane v ⊓ perpPlane v' : Submodule K (Fin 3 → K)) ≤ 1 := by
    have := Nat.lt_succ_iff.mp hinf_lt
    simpa using this
  rw [finrank_perpPlane hv, finrank_perpPlane hv'] at hsup
  have h4 : Module.finrank K (perpPlane v ⊔ perpPlane v' : Submodule K (Fin 3 → K)) +
      Module.finrank K (perpPlane v ⊓ perpPlane v' : Submodule K (Fin 3 → K)) = 4 := by
    rw [hsup]
  have hle3 : Module.finrank K (perpPlane v ⊔ perpPlane v' : Submodule K (Fin 3 → K)) ≤ 3 := by
    have := Submodule.finrank_mono (le_top : perpPlane v ⊔ perpPlane v' ≤ ⊤)
    rw [finrank_top, Module.finrank_fin_fun (R := K)] at this
    exact this
  have hge3 : 3 ≤ Module.finrank K (perpPlane v ⊔ perpPlane v' : Submodule K (Fin 3 → K)) := by
    by_contra hlt
    have h2 : Module.finrank K (perpPlane v ⊔ perpPlane v' : Submodule K (Fin 3 → K)) ≤ 2 := by
      have := Nat.lt_succ_iff.mp (not_le.mp hlt)
      simpa using this
    have hle := Nat.add_le_add h2 hinf_le1
    rw [h4] at hle
    norm_num at hle
  exact le_antisymm hle3 hge3

/-! ## Slices `L_v` for right factors with `v₀ = 0` and `v₀ = 1` -/

noncomputable def paramZero (v1 v2 : K) : (Fin 6 → K) →ₗ[K] (Fin 7 → K) where
  toFun a := ![a 0, a 1, a 2, a 3, a 4, a 5 * v2, -(a 5 * v1)]
  map_add' a b := by
    funext i
    fin_cases i <;> simp <;> ring
  map_smul' c a := by
    funext i
    fin_cases i <;> simp <;> ring

noncomputable def paramOne (a b : K) : (Fin 2 → K) →ₗ[K] (Fin 7 → K) where
  toFun c := ![0, 0, 0, 0, -(a * c 0 + b * c 1), c 0, c 1]
  map_add' c d := by
    funext i
    fin_cases i <;> simp <;> ring
  map_smul' t c := by
    funext i
    fin_cases i <;> simp <;> ring

noncomputable def sliceZero (v1 v2 : K) : Submodule K (M73 K) :=
  LinearMap.range ((outerLM (vZero0 v1 v2)).comp (paramZero v1 v2))

noncomputable def sliceOne (a b : K) : Submodule K (M73 K) :=
  LinearMap.range ((outerLM (vOne a b)).comp (paramOne a b))

lemma mem_sliceZero_iff (v1 v2 : K) (M : M73 K) :
    M ∈ sliceZero v1 v2 ↔
      ∃ c : Fin 6 → K, M = outer (paramZero v1 v2 c) (vZero0 v1 v2) := by
  rw [sliceZero, LinearMap.mem_range]
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨c, hc.symm⟩
  · rintro ⟨c, hc⟩
    exact ⟨c, hc.symm⟩

lemma mem_sliceOne_iff (a b : K) (M : M73 K) :
    M ∈ sliceOne a b ↔
      ∃ c : Fin 2 → K, M = outer (paramOne a b c) (vOne a b) := by
  rw [sliceOne, LinearMap.mem_range]
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨c, hc.symm⟩
  · rintro ⟨c, hc⟩
    exact ⟨c, hc.symm⟩

lemma paramZero_injective (v1 v2 : K) (hv : v1 ≠ 0 ∨ v2 ≠ 0) :
    Function.Injective (paramZero v1 v2) := by
  intro a b h
  have h0 : a 0 = b 0 := by simpa [paramZero] using congrFun h 0
  have h1 : a 1 = b 1 := by simpa [paramZero] using congrFun h 1
  have h2 : a 2 = b 2 := by simpa [paramZero] using congrFun h 2
  have h3 : a 3 = b 3 := by simpa [paramZero] using congrFun h 3
  have h4 : a 4 = b 4 := by simpa [paramZero] using congrFun h 4
  have h5 : a 5 = b 5 := by
    rcases hv with hv1 | hv2
    · have h6 : -(a 5 * v1) = -(b 5 * v1) := by simpa [paramZero] using congrFun h 6
      have h6' : a 5 * v1 = b 5 * v1 := by
        have := congrArg Neg.neg h6
        simpa using this
      exact mul_right_cancel₀ hv1 h6'
    · have h5' : a 5 * v2 = b 5 * v2 := by simpa [paramZero] using congrFun h 5
      exact mul_right_cancel₀ hv2 h5'
  funext i
  fin_cases i <;> simp [h0, h1, h2, h3, h4, h5]

lemma paramOne_injective (a b : K) : Function.Injective (paramOne a b) := by
  intro c d h
  have h0 : c 0 = d 0 := by simpa [paramOne] using congrFun h 5
  have h1 : c 1 = d 1 := by simpa [paramOne] using congrFun h 6
  funext i
  fin_cases i <;> simp [h0, h1]

lemma finrank_sliceZero (v1 v2 : K) (hv : v1 ≠ 0 ∨ v2 ≠ 0) :
    Module.finrank K (sliceZero v1 v2) = 6 := by
  have hvne : vZero0 (K := K) v1 v2 ≠ 0 := (vZero0_ne_zero_iff v1 v2).mpr hv
  have hinj : Function.Injective ((outerLM (vZero0 v1 v2)).comp (paramZero v1 v2)) :=
    (outerLM_injective hvne).comp (paramZero_injective v1 v2 hv)
  rw [sliceZero, LinearMap.finrank_range_of_inj hinj, Module.finrank_fin_fun (R := K)]

lemma finrank_sliceOne (a b : K) :
    Module.finrank K (sliceOne a b) = 2 := by
  have hinj : Function.Injective ((outerLM (vOne a b)).comp (paramOne a b)) :=
    (outerLM_injective (vOne_ne_zero a b)).comp (paramOne_injective a b)
  rw [sliceOne, LinearMap.finrank_range_of_inj hinj, Module.finrank_fin_fun (R := K)]

lemma sliceZero_le_V0 (v1 v2 : K) : sliceZero v1 v2 ≤ V0 (K := K) := by
  intro M hM
  rcases (mem_sliceZero_iff v1 v2 M).mp hM with ⟨c, rfl⟩
  rw [mem_V0_iff]
  have h1 : ∀ i : Fin 7, outer (paramZero v1 v2 c) (vZero0 v1 v2) i 0 = 0 := by
    intro i
    simp [outer_apply, vZero0]
  have h2 : outer (paramZero v1 v2 c) (vZero0 v1 v2) 4 0 +
      outer (paramZero v1 v2 c) (vZero0 v1 v2) 5 1 +
      outer (paramZero v1 v2 c) (vZero0 v1 v2) 6 2 = 0 := by
    simp [outer_apply, vZero0, paramZero]
    ring
  exact ⟨h1 0, h1 1, h1 2, h1 3, h2, h1 4, h1 5, h1 6⟩

lemma sliceZero_le_badSpan (w : Fin 7 → K) (v1 v2 : K) (hv : v1 ≠ 0 ∨ v2 ≠ 0)
    (hw4 : w 4 = 0) (hnot : ¬ PropLine (wBot w) (vZero0 v1 v2)) :
    sliceZero v1 v2 ≤ badSpan w := by
  obtain ⟨u0, h0K, hw0⟩ := exists_good_u_zero w v1 v2 hv hw4 hnot
  have hvne : vZero0 (K := K) v1 v2 ≠ 0 := (vZero0_ne_zero_iff v1 v2).mpr hv
  intro M hM
  rcases (mem_sliceZero_iff v1 v2 M).mp hM with ⟨c, rfl⟩
  have hK : outer (paramZero v1 v2 c) (vZero0 v1 v2) ∈ ZpdAffineRankA4.K4 := by
    rw [outer_mem_K4_iff]
    have hzero : ∀ i : Fin 7, paramZero v1 v2 c i * vZero0 v1 v2 0 = 0 := by
      intro i
      simp [vZero0]
    have htr : paramZero v1 v2 c 4 * vZero0 v1 v2 0 +
        paramZero v1 v2 c 5 * vZero0 v1 v2 1 +
        paramZero v1 v2 c 6 * vZero0 v1 v2 2 = 0 := by
      simp [vZero0, paramZero]
      ring
    exact ⟨hzero 0, hzero 1, hzero 2, hzero 3, htr⟩
  exact outer_mem_badSpan_of_good w (vZero0 v1 v2) hvne u0 h0K hw0 (paramZero v1 v2 c) hK

lemma sliceOne_le_badSpan (w : Fin 7 → K) (a b : K)
    (hnot : ¬ PropLine (wBot w) (vOne a b)) :
    sliceOne a b ≤ badSpan w := by
  obtain ⟨u0, h0K, hw0⟩ := exists_good_u_one w a b hnot
  intro M hM
  rcases (mem_sliceOne_iff a b M).mp hM with ⟨c, rfl⟩
  have hK : outer (paramOne a b c) (vOne a b) ∈ ZpdAffineRankA4.K4 := by
    rw [outer_mem_K4_iff]
    have h0 : paramOne a b c 0 * vOne a b 0 = 0 := by simp [vOne, paramOne]
    have h1 : paramOne a b c 1 * vOne a b 0 = 0 := by simp [vOne, paramOne]
    have h2 : paramOne a b c 2 * vOne a b 0 = 0 := by simp [vOne, paramOne]
    have h3 : paramOne a b c 3 * vOne a b 0 = 0 := by simp [vOne, paramOne]
    have htr : paramOne a b c 4 * vOne a b 0 + paramOne a b c 5 * vOne a b 1 +
        paramOne a b c 6 * vOne a b 2 = 0 := by
      simp [vOne, paramOne]
      ring
    exact ⟨h0, h1, h2, h3, htr⟩
  exact outer_mem_badSpan_of_good w (vOne a b) (vOne_ne_zero a b) u0 h0K hw0
    (paramOne a b c) hK

lemma sliceZero_inf_eq_bot (v1 v2 v1' v2' : K)
    (hdet : v1 * v2' - v2 * v1' ≠ 0) :
    sliceZero v1 v2 ⊓ sliceZero v1' v2' = ⊥ := by
  have hv : v1 ≠ 0 ∨ v2 ≠ 0 := by
    by_cases h1 : v1 = 0
    · by_cases h2 : v2 = 0
      · exfalso; apply hdet; rw [h1, h2]; ring
      · exact Or.inr h2
    · exact Or.inl h1
  have hv' : v1' ≠ 0 ∨ v2' ≠ 0 := by
    by_cases h1 : v1' = 0
    · by_cases h2 : v2' = 0
      · exfalso; apply hdet; rw [h1, h2]; ring
      · exact Or.inr h2
    · exact Or.inl h1
  rw [Submodule.eq_bot_iff]
  intro M hM
  rcases (mem_sliceZero_iff v1 v2 M).mp hM.1 with ⟨c, hc⟩
  rcases (mem_sliceZero_iff v1' v2' M).mp hM.2 with ⟨c', hc'⟩
  by_contra hM0
  let u : Fin 7 → K := paramZero v1 v2 c
  let u' : Fin 7 → K := paramZero v1' v2' c'
  have hu : u ≠ 0 := by
    intro hu0
    apply hM0
    rw [hc]
    change outer u (vZero0 (K := K) v1 v2) = 0
    rw [hu0]
    ext i j
    simp [outer_apply]
  obtain ⟨i, hui⟩ : ∃ i, u i ≠ 0 := Function.ne_iff.mp hu
  have hMi1 : M i 1 = u i * v1 := by
    rw [hc]
    simp [outer_apply, u, vZero0]
  have hMi1' : M i 1 = u' i * v1' := by
    rw [hc']
    simp [outer_apply, u', vZero0]
  have hMi2 : M i 2 = u i * v2 := by
    rw [hc]
    simp [outer_apply, u, vZero0]
  have hMi2' : M i 2 = u' i * v2' := by
    rw [hc']
    simp [outer_apply, u', vZero0]
  have heq1 : u i * v1 = u' i * v1' := by rw [← hMi1, ← hMi1']
  have heq2 : u i * v2 = u' i * v2' := by rw [← hMi2, ← hMi2']
  have hfinal : u i * (v1 * v2' - v2 * v1') = 0 := by
    calc u i * (v1 * v2' - v2 * v1') = (u i * v1) * v2' - (u i * v2) * v1' := by ring
      _ = (u' i * v1') * v2' - (u' i * v2') * v1' := by rw [heq1, heq2]
      _ = 0 := by ring
  exact (mul_ne_zero hui hdet) hfinal

/-! ## Choosing two good right factors -/

lemma vOne_not_propLine {a b a' b' : K} (ha : a ≠ a' ∨ b ≠ b') :
    ¬ PropLine (vOne a b) (vOne a' b') := by
  rintro ⟨c, hc⟩
  have h0 : c = 1 := by
    have h := congrFun hc 0
    simp [vOne] at h
    exact h.symm
  subst h0
  rw [one_smul] at hc
  rcases ha with ha | hb
  · apply ha
    have h := congrFun hc 1
    simpa [vOne] using h
  · apply hb
    have h := congrFun hc 2
    simpa [vOne] using h

lemma eq_of_propLine_wbot_vOne {w : Fin 7 → K} (hwbot : wBot w ≠ 0)
    {a b a' b' : K} (h : PropLine (wBot w) (vOne a b))
    (h' : PropLine (wBot w) (vOne a' b')) :
    a = a' ∧ b = b' := by
  rcases h with ⟨c, hc⟩
  rcases h' with ⟨c', hc'⟩
  have hc0 : c ≠ 0 := by
    intro hc0
    apply hwbot
    rw [hc, hc0, zero_smul]
  have h4 : c = c' := by
    have h1 := congrFun hc 0
    have h2 := congrFun hc' 0
    simp [wBot, vOne] at h1 h2
    exact h1.symm.trans h2
  have ha' : c * a = c * a' := by
    have h1 := congrFun hc 1
    have h2 := congrFun hc' 1
    simp [wBot, vOne] at h1 h2
    calc c * a = w 5 := h1.symm
      _ = c' * a' := h2
      _ = c * a' := by rw [h4]
  have hb' : c * b = c * b' := by
    have h1 := congrFun hc 2
    have h2 := congrFun hc' 2
    simp [wBot, vOne] at h1 h2
    calc c * b = w 6 := h1.symm
      _ = c' * b' := h2
      _ = c * b' := by rw [h4]
  exact ⟨mul_left_cancel₀ hc0 ha', mul_left_cancel₀ hc0 hb'⟩

lemma exists_two_good_vOne (w : Fin 7 → K) (hwbot : wBot w ≠ 0) :
    ∃ a b a' b' : K, ¬ PropLine (wBot w) (vOne a b) ∧
      ¬ PropLine (wBot w) (vOne a' b') ∧ ¬ PropLine (vOne a b) (vOne a' b') := by
  by_cases h00 : PropLine (wBot w) (vOne 0 0)
  · have h10 : ¬ PropLine (wBot w) (vOne 1 0) := by
      intro h
      have he := eq_of_propLine_wbot_vOne hwbot h00 h
      norm_num at he
    have h01 : ¬ PropLine (wBot w) (vOne 0 1) := by
      intro h
      have he := eq_of_propLine_wbot_vOne hwbot h00 h
      norm_num at he
    exact ⟨1, 0, 0, 1, h10, h01, vOne_not_propLine (Or.inl (by norm_num))⟩
  · by_cases h10 : PropLine (wBot w) (vOne 1 0)
    · have h01 : ¬ PropLine (wBot w) (vOne 0 1) := by
        intro h
        have he := eq_of_propLine_wbot_vOne hwbot h10 h
        norm_num at he
      exact ⟨0, 0, 0, 1, h00, h01, vOne_not_propLine (Or.inr (by norm_num))⟩
    · exact ⟨0, 0, 1, 0, h00, h10, vOne_not_propLine (Or.inl (by norm_num))⟩

lemma not_both_propLine_vZero0 {w : Fin 7 → K} (hwbot : wBot w ≠ 0)
    {v1 v2 v1' v2' : K} (hdet : v1 * v2' - v2 * v1' ≠ 0) :
    ¬ (PropLine (wBot w) (vZero0 v1 v2) ∧ PropLine (wBot w) (vZero0 v1' v2')) := by
  rintro ⟨h1, h2⟩
  rcases h1 with ⟨c, hc⟩
  rcases h2 with ⟨c', hc'⟩
  have hc0 : c ≠ 0 := by
    intro hc0
    apply hwbot
    rw [hc, hc0, zero_smul]
  have h5 : c * v1 = c' * v1' := by
    have a := congrFun hc 1
    have b := congrFun hc' 1
    simp [wBot, vZero0] at a b
    exact a.symm.trans b
  have h6 : c * v2 = c' * v2' := by
    have a := congrFun hc 2
    have b := congrFun hc' 2
    simp [wBot, vZero0] at a b
    exact a.symm.trans b
  have hzero : c * (v1 * v2' - v2 * v1') = 0 := by
    calc c * (v1 * v2' - v2 * v1') = (c * v1) * v2' - (c * v2) * v1' := by ring
      _ = (c' * v1') * v2' - (c' * v2') * v1' := by rw [h5, h6]
      _ = 0 := by ring
  exact (mul_ne_zero hc0 hdet) hzero

lemma exists_two_good_vZero0 (w : Fin 7 → K) (hwbot : wBot w ≠ 0) :
    ∃ v1 v2 v1' v2' : K, (v1 ≠ 0 ∨ v2 ≠ 0) ∧ (v1' ≠ 0 ∨ v2' ≠ 0) ∧
      v1 * v2' - v2 * v1' ≠ 0 ∧
      ¬ PropLine (wBot w) (vZero0 v1 v2) ∧ ¬ PropLine (wBot w) (vZero0 v1' v2') := by
  have hdet10 : (1 : K) * 0 - 0 * 0 = 0 := by ring
  by_cases h10 : PropLine (wBot w) (vZero0 1 0)
  · have h01 : ¬ PropLine (wBot w) (vZero0 0 1) := by
      intro h01
      exact not_both_propLine_vZero0 hwbot (v1 := 1) (v2 := 0) (v1' := 0) (v2' := 1)
        (by norm_num) ⟨h10, h01⟩
    have h11 : ¬ PropLine (wBot w) (vZero0 1 1) := by
      intro h11
      exact not_both_propLine_vZero0 hwbot (v1 := 1) (v2 := 0) (v1' := 1) (v2' := 1)
        (by norm_num) ⟨h10, h11⟩
    exact ⟨0, 1, 1, 1, Or.inr one_ne_zero, Or.inl one_ne_zero, by norm_num, h01, h11⟩
  · by_cases h01 : PropLine (wBot w) (vZero0 0 1)
    · have h11 : ¬ PropLine (wBot w) (vZero0 1 1) := by
        intro h11
        exact not_both_propLine_vZero0 hwbot (v1 := 0) (v2 := 1) (v1' := 1) (v2' := 1)
          (by norm_num) ⟨h01, h11⟩
      exact ⟨1, 0, 1, 1, Or.inl one_ne_zero, Or.inl one_ne_zero, by norm_num, h10, h11⟩
    · exact ⟨1, 0, 0, 1, Or.inl one_ne_zero, Or.inr one_ne_zero, by norm_num, h10, h01⟩


/-! ## Slices in the column-plane map -/

lemma perpPlane_le_range_colMap_of_sliceOne
    (w : Fin 7 → K) (a b : K) (hgood : ¬ PropLine (wBot w) (vOne a b))
    (S : Submodule K (ZpdAffineRankA4.K4 (K := K)))
    (hS : ∀ X : ZpdAffineRankA4.K4 (K := K), X.1 ∈ sliceOne a b → X ∈ S) :
    perpPlane (vOne a b) ≤ LinearMap.range ((colMap (K := K)).comp S.subtype) := by
  intro q hq
  rw [mem_perpPlane_iff] at hq
  have hq' : q 0 + q 1 * a + q 2 * b = 0 := by
    have h := hq
    rw [dotProduct, Fin.sum_univ_three] at h
    simpa [vOne] using h
  have hq0 : q 0 = -(a * q 1 + b * q 2) := by
    have h2 : q 0 + (a * q 1 + b * q 2) = 0 := by
      rw [← hq']
      ring
    exact eq_neg_iff_add_eq_zero.mpr h2
  let c : Fin 2 → K := ![q 1, q 2]
  let M : M73 K := outer (paramOne a b c) (vOne a b)
  have hin : M ∈ sliceOne a b := by
    rw [mem_sliceOne_iff]
    exact ⟨c, rfl⟩
  have hMK : M ∈ ZpdAffineRankA4.K4 := by
    rw [outer_mem_K4_iff]
    have h0 : paramOne a b c 0 * vOne a b 0 = 0 := by simp [vOne, paramOne]
    have h1 : paramOne a b c 1 * vOne a b 0 = 0 := by simp [vOne, paramOne]
    have h2 : paramOne a b c 2 * vOne a b 0 = 0 := by simp [vOne, paramOne]
    have h3 : paramOne a b c 3 * vOne a b 0 = 0 := by simp [vOne, paramOne]
    have htr : paramOne a b c 4 * vOne a b 0 + paramOne a b c 5 * vOne a b 1 +
        paramOne a b c 6 * vOne a b 2 = 0 := by
      simp [vOne, paramOne, c]
      ring
    exact ⟨h0, h1, h2, h3, htr⟩
  have hcol : colMap (K := K) (⟨M, hMK⟩ : ZpdAffineRankA4.K4 (K := K)) = q := by
    funext j
    fin_cases j
    · simp [colMap, M, outer_apply, paramOne, vOne, c, hq0]
    · simp [colMap, M, outer_apply, paramOne, vOne, c]
    · simp [colMap, M, outer_apply, paramOne, vOne, c]
  refine ⟨⟨⟨M, hMK⟩, hS ⟨M, hMK⟩ hin⟩, ?_⟩
  exact hcol

/-! ## The dimension bound `15 ≤ dim S_w` when `w_bot ≠ 0` -/

lemma sliceOne_le_K4 (a b : K) : sliceOne a b ≤ ZpdAffineRankA4.K4 (K := K) := by
  intro M hM
  rcases (mem_sliceOne_iff a b M).mp hM with ⟨c, rfl⟩
  rw [outer_mem_K4_iff]
  have h0 : paramOne a b c 0 * vOne a b 0 = 0 := by simp [vOne, paramOne]
  have h1 : paramOne a b c 1 * vOne a b 0 = 0 := by simp [vOne, paramOne]
  have h2 : paramOne a b c 2 * vOne a b 0 = 0 := by simp [vOne, paramOne]
  have h3 : paramOne a b c 3 * vOne a b 0 = 0 := by simp [vOne, paramOne]
  have htr : paramOne a b c 4 * vOne a b 0 + paramOne a b c 5 * vOne a b 1 +
      paramOne a b c 6 * vOne a b 2 = 0 := by
    simp [vOne, paramOne]
    ring
  exact ⟨h0, h1, h2, h3, htr⟩

lemma exists_colMap_eq_of_mem_perpPlane_vOne (a b : K) (q : Fin 3 → K)
    (hq : q ∈ perpPlane (vOne a b)) :
    ∃ (M : M73 K) (hM : M ∈ ZpdAffineRankA4.K4 (K := K)),
      M ∈ sliceOne a b ∧ colMap (K := K) ⟨M, hM⟩ = q := by
  rw [mem_perpPlane_iff] at hq
  have hq' : q 0 + q 1 * a + q 2 * b = 0 := by
    have h := hq
    rw [dotProduct, Fin.sum_univ_three] at h
    simpa [vOne] using h
  have hq0 : q 0 = -(a * q 1 + b * q 2) := by
    have h2 : q 0 + (a * q 1 + b * q 2) = 0 := by
      rw [← hq']
      ring
    exact eq_neg_iff_add_eq_zero.mpr h2
  let c : Fin 2 → K := ![q 1, q 2]
  let M : M73 K := outer (paramOne a b c) (vOne a b)
  have hin : M ∈ sliceOne a b := by
    rw [mem_sliceOne_iff]
    exact ⟨c, rfl⟩
  have hMK : M ∈ ZpdAffineRankA4.K4 := sliceOne_le_K4 a b hin
  have hcol : colMap (K := K) ⟨M, hMK⟩ = q := by
    funext j
    fin_cases j
    · simp [colMap, M, outer_apply, paramOne, vOne, c, hq0]
    · simp [colMap, M, outer_apply, paramOne, vOne, c]
    · simp [colMap, M, outer_apply, paramOne, vOne, c]
  exact ⟨M, hMK, hin, hcol⟩

lemma finrank_badSpan_ge_fifteen (w : Fin 7 → K) (hwbot : wBot w ≠ 0) :
    15 ≤ Module.finrank K (badSpan w) := by
  classical
  let SW : Submodule K (M73 K) := badSpan w
  have hSWK : SW ≤ ZpdAffineRankA4.K4 (K := K) := badSpan_le_K4 w
  let g : SW →ₗ[K] ZpdAffineRankA4.K4 (K := K) :=
    LinearMap.codRestrict (ZpdAffineRankA4.K4 (K := K)) SW.subtype (fun x => hSWK x.2)
  let f : SW →ₗ[K] (Fin 3 → K) := (colMap (K := K)).comp g
  have hrn := LinearMap.finrank_range_add_finrank_ker f
  have hrange : 3 ≤ Module.finrank K (LinearMap.range f) := by
    obtain ⟨a, b, a', b', hgood, hgood', hnotprop⟩ := exists_two_good_vOne w hwbot
    have h1 : perpPlane (vOne a b) ≤ LinearMap.range f := by
      intro q hq
      obtain ⟨M, hMK, hMs, hcol⟩ := exists_colMap_eq_of_mem_perpPlane_vOne a b q hq
      have hMbad : M ∈ SW := sliceOne_le_badSpan w a b hgood hMs
      refine ⟨⟨M, hMbad⟩, ?_⟩
      change colMap (K := K) ⟨M, hSWK hMbad⟩ = q
      exact hcol
    have h2 : perpPlane (vOne a' b') ≤ LinearMap.range f := by
      intro q hq
      obtain ⟨M, hMK, hMs, hcol⟩ := exists_colMap_eq_of_mem_perpPlane_vOne a' b' q hq
      have hMbad : M ∈ SW := sliceOne_le_badSpan w a' b' hgood' hMs
      refine ⟨⟨M, hMbad⟩, ?_⟩
      change colMap (K := K) ⟨M, hSWK hMbad⟩ = q
      exact hcol
    have hsup : perpPlane (vOne a b) ⊔ perpPlane (vOne a' b') ≤ LinearMap.range f :=
      sup_le h1 h2
    have h3 := Submodule.finrank_mono hsup
    have hd := finrank_sup_perpPlane_eq_three (vOne_ne_zero a b) (vOne_ne_zero a' b') hnotprop
    rwa [hd] at h3
  have hker : 12 ≤ Module.finrank K (LinearMap.ker f) := by
    by_cases htop : ∃ j0 : Fin 7, (j0 : ℕ) < 5 ∧ w j0 ≠ 0
    · obtain ⟨j0, hj0, hwj0⟩ := htop
      have hV0le : V0 (K := K) ≤ badSpan w := V0_le_badSpan_of_good_row w j0 hj0 hwj0
      let incl : V0 (K := K) →ₗ[K] SW :=
        LinearMap.codRestrict SW (V0 (K := K)).subtype (fun x => hV0le x.2)
      let T : Submodule K SW := LinearMap.range incl
      have hinj : Function.Injective incl := by
        intro x y h
        have hval : x.1 = y.1 := congrArg (fun z : SW => z.1) h
        exact Subtype.ext hval
      have hfinT : Module.finrank K T = 13 := by
        rw [show Module.finrank K T = Module.finrank K (V0 (K := K)) from
          LinearMap.finrank_range_of_inj hinj, finrank_V0]
      have hTker : T ≤ LinearMap.ker f := by
        intro z hz
        rcases hz with ⟨x, rfl⟩
        rw [LinearMap.mem_ker]
        have hmemV0 : (incl x).1 ∈ V0 (K := K) := x.2
        have hker : (⟨(incl x).1, hSWK (incl x).2⟩ : ZpdAffineRankA4.K4 (K := K)) ∈
            LinearMap.ker (colMap (K := K)) := by
          rw [ker_colMap_eq]
          exact hmemV0
        exact LinearMap.mem_ker.mp hker
      have hmono := Submodule.finrank_mono hTker
      rw [hfinT] at hmono
      exact le_trans (by norm_num) hmono
    · have hw0_4 : ∀ i : Fin 7, (i : ℕ) < 5 → w i = 0 := by
        intro i hi
        by_contra hwi
        exact htop ⟨i, hi, hwi⟩
      have hw4 : w 4 = 0 := hw0_4 4 (by norm_num)
      obtain ⟨v1, v2, v1', v2', hv, hv', hdet, hgood, hgood'⟩ :=
        exists_two_good_vZero0 w hwbot
      have hle1 : sliceZero v1 v2 ≤ SW := sliceZero_le_badSpan w v1 v2 hv hw4 hgood
      have hle2 : sliceZero v1' v2' ≤ SW := sliceZero_le_badSpan w v1' v2' hv' hw4 hgood'
      let incl1 : sliceZero v1 v2 →ₗ[K] SW :=
        LinearMap.codRestrict SW (sliceZero v1 v2).subtype (fun x => hle1 x.2)
      let incl2 : sliceZero v1' v2' →ₗ[K] SW :=
        LinearMap.codRestrict SW (sliceZero v1' v2').subtype (fun x => hle2 x.2)
      let T1 : Submodule K SW := LinearMap.range incl1
      let T2 : Submodule K SW := LinearMap.range incl2
      have hinj1 : Function.Injective incl1 := by
        intro x y h
        have hval : x.1 = y.1 := congrArg (fun z : SW => z.1) h
        exact Subtype.ext hval
      have hinj2 : Function.Injective incl2 := by
        intro x y h
        have hval : x.1 = y.1 := congrArg (fun z : SW => z.1) h
        exact Subtype.ext hval
      have hfinT1 : Module.finrank K T1 = 6 := by
        rw [show Module.finrank K T1 = Module.finrank K (sliceZero v1 v2) from
          LinearMap.finrank_range_of_inj hinj1, finrank_sliceZero v1 v2 hv]
      have hfinT2 : Module.finrank K T2 = 6 := by
        rw [show Module.finrank K T2 = Module.finrank K (sliceZero v1' v2') from
          LinearMap.finrank_range_of_inj hinj2, finrank_sliceZero v1' v2' hv']
      have hT1ker : T1 ≤ LinearMap.ker f := by
        intro z hz
        rcases hz with ⟨x, rfl⟩
        rw [LinearMap.mem_ker]
        have hmemV0 : (incl1 x).1 ∈ V0 (K := K) := sliceZero_le_V0 v1 v2 x.2
        have hker : (⟨(incl1 x).1, hSWK (incl1 x).2⟩ : ZpdAffineRankA4.K4 (K := K)) ∈
            LinearMap.ker (colMap (K := K)) := by
          rw [ker_colMap_eq]
          exact hmemV0
        exact LinearMap.mem_ker.mp hker
      have hT2ker : T2 ≤ LinearMap.ker f := by
        intro z hz
        rcases hz with ⟨x, rfl⟩
        rw [LinearMap.mem_ker]
        have hmemV0 : (incl2 x).1 ∈ V0 (K := K) := sliceZero_le_V0 v1' v2' x.2
        have hker : (⟨(incl2 x).1, hSWK (incl2 x).2⟩ : ZpdAffineRankA4.K4 (K := K)) ∈
            LinearMap.ker (colMap (K := K)) := by
          rw [ker_colMap_eq]
          exact hmemV0
        exact LinearMap.mem_ker.mp hker
      have hsupker : T1 ⊔ T2 ≤ LinearMap.ker f := sup_le hT1ker hT2ker
      have hinfbot : T1 ⊓ T2 = ⊥ := by
        apply le_antisymm _ bot_le
        intro z hz
        rcases hz.1 with ⟨x1, hx1⟩
        rcases hz.2 with ⟨x2, hx2⟩
        have hz1 : z.1 ∈ sliceZero v1 v2 ⊓ sliceZero v1' v2' := by
          refine ⟨?_, ?_⟩
          · rw [← hx1]
            exact x1.2
          · rw [← hx2]
            exact x2.2
        rw [sliceZero_inf_eq_bot v1 v2 v1' v2' hdet, Submodule.mem_bot] at hz1
        have hz0 : z = 0 := Subtype.ext hz1
        rw [hz0]
        exact Submodule.zero_mem _
      have hsup := Submodule.finrank_sup_add_finrank_inf_eq T1 T2
      rw [hinfbot, finrank_bot, hfinT1, hfinT2] at hsup
      have hfin12 : Module.finrank K (T1 ⊔ T2 : Submodule K SW) = 12 := by
        have h1 := hsup
        rw [add_zero] at h1
        simpa using h1
      have hmono := Submodule.finrank_mono hsupker
      rw [hfin12] at hmono
      exact hmono
  have hge : 3 + 12 ≤ Module.finrank K SW := by
    rw [← hrn]
    exact Nat.add_le_add hrange hker
  exact le_trans (by norm_num) hge

/-! ## The case `w_bot = 0`: `S_w = V₀` -/

lemma badSpan_eq_V0_of_wBot_eq_zero (w : Fin 7 → K) (hwne : w ≠ 0)
    (hwbot : wBot w = 0) : badSpan w = V0 (K := K) := by
  have hw4 : w 4 = 0 := by
    have := congrFun hwbot 0
    simpa [wBot] using this
  have hw5 : w 5 = 0 := by
    have := congrFun hwbot 1
    simpa [wBot] using this
  have hw6 : w 6 = 0 := by
    have := congrFun hwbot 2
    simpa [wBot] using this
  apply le_antisymm
  · rw [badSpan, Submodule.span_le]
    rintro A ⟨hAK, hArank, hAw⟩
    obtain ⟨u, v, hAeq, hu, hv⟩ := exists_outer_of_rank_eq_one A hArank
    have hwdot : w ⬝ᵥ u ≠ 0 := by
      have h := wRow_outer_ne_zero_iff w u v hv
      rw [hAeq] at hAw
      exact h.mp hAw
    have hM := (outer_mem_K4_iff u v).mp (by rw [← hAeq]; exact hAK)
    rcases hM with ⟨h0, h1, h2, h3, htr⟩
    have hsum : ∑ i : Fin 7, w i * u i ≠ 0 := by
      simpa [dotProduct] using hwdot
    obtain ⟨r, -, hrne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum
    have hur : u r ≠ 0 := right_ne_zero_of_mul hrne
    have hwr : w r ≠ 0 := left_ne_zero_of_mul hrne
    have hrlt : (r : ℕ) < 4 := by
      by_contra hge
      have hge4 : 4 ≤ (r : ℕ) := not_lt.mp hge
      fin_cases r
      · exact absurd hge4 (by norm_num)
      · exact absurd hge4 (by norm_num)
      · exact absurd hge4 (by norm_num)
      · exact absurd hge4 (by norm_num)
      · exact hwr hw4
      · exact hwr hw5
      · exact hwr hw6
    have hcases : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by
      fin_cases r
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr rfl))
      all_goals exact absurd hrlt (by norm_num)
    have hv0 : v 0 = 0 := by
      rcases hcases with h | h | h | h
      · rw [h] at hur
        exact (mul_eq_zero.mp h0).resolve_left hur
      · rw [h] at hur
        exact (mul_eq_zero.mp h1).resolve_left hur
      · rw [h] at hur
        exact (mul_eq_zero.mp h2).resolve_left hur
      · rw [h] at hur
        exact (mul_eq_zero.mp h3).resolve_left hur
    rw [hAeq]
    change outer u v ∈ V0 (K := K)
    rw [mem_V0_iff]
    have hz : ∀ i : Fin 7, outer u v i 0 = 0 := by
      intro i
      simp [outer_apply, hv0]
    have htr' : u 5 * v 1 + u 6 * v 2 = 0 := by
      have h := htr
      rw [hv0, mul_zero, zero_add] at h
      exact h
    refine ⟨hz 0, hz 1, hz 2, hz 3, ?_, hz 4, hz 5, hz 6⟩
    simp only [outer_apply]
    rw [hv0, mul_zero, zero_add]
    exact htr'
  · obtain ⟨j0, hwj0⟩ := Function.ne_iff.mp hwne
    have hlt : (j0 : ℕ) < 5 := by
      by_contra hge
      have hge5 : 5 ≤ (j0 : ℕ) := not_lt.mp hge
      fin_cases j0
      · exact absurd hge5 (by norm_num)
      · exact absurd hge5 (by norm_num)
      · exact absurd hge5 (by norm_num)
      · exact absurd hge5 (by norm_num)
      · exact absurd hge5 (by norm_num)
      · exact hwj0 hw5
      · exact hwj0 hw6
    exact V0_le_badSpan_of_good_row w j0 hlt hwj0

/-! ## Factoring `π` through `colMap`, and the affine-line argument -/

lemma exists_factor_of_ker_le
    (π : ZpdAffineRankA4.K4 (K := K) →ₗ[K] (Fin 2 → K))
    (hle : LinearMap.ker (colMap (K := K)) ≤ LinearMap.ker π) :
    ∃ πQ : (Fin 3 → K) →ₗ[K] (Fin 2 → K), π = πQ.comp (colMap (K := K)) := by
  let e := (colMap (K := K)).quotKerEquivOfSurjective (colMap_surjective (K := K))
  let g : ZpdAffineRankA4.K4 (K := K) ⧸ LinearMap.ker (colMap (K := K)) →ₗ[K] (Fin 2 → K) :=
    (LinearMap.ker (colMap (K := K))).liftQ π hle
  refine ⟨g.comp e.symm.toLinearMap, ?_⟩
  apply LinearMap.ext
  intro x
  show π x = g (e.symm (colMap x))
  have hsymm : e.symm (colMap x) = Submodule.Quotient.mk x :=
    (colMap (K := K)).quotKerEquivOfSurjective_symm_apply (colMap_surjective (K := K)) x
  rw [hsymm]
  show π x = (LinearMap.ker (colMap (K := K))).liftQ π hle (Submodule.Quotient.mk x)
  rw [Submodule.liftQ_apply]

lemma exists_line_point_off_axis
    (πQ : (Fin 3 → K) →ₗ[K] (Fin 2 → K))
    (hπQ : Function.Surjective πQ) (b : Fin 2 → K) (hb : b ≠ 0) :
    ∃ q : Fin 3 → K, πQ q = b ∧ (q 1 ≠ 0 ∨ q 2 ≠ 0) := by
  obtain ⟨q0, hq0⟩ := hπQ b
  by_cases hoff : q0 1 ≠ 0 ∨ q0 2 ≠ 0
  · exact ⟨q0, hq0, hoff⟩
  · have h10 : q0 1 = 0 := by by_contra h; exact hoff (Or.inl h)
    have h20 : q0 2 = 0 := by by_contra h; exact hoff (Or.inr h)
    have hker1 : Module.finrank K (LinearMap.ker πQ) = 1 := by
      have hrn := LinearMap.finrank_range_add_finrank_ker πQ
      have hrange := LinearMap.range_eq_top_of_surjective πQ hπQ
      rw [hrange] at hrn
      have htop : Module.finrank K (⊤ : Submodule K (Fin 2 → K)) = 2 := by
        rw [finrank_top, Module.finrank_fin_fun (R := K)]
      rw [htop, Module.finrank_fin_fun (R := K)] at hrn
      have h3 : 2 + Module.finrank K (LinearMap.ker πQ) = 2 + 1 := by
        rw [hrn]
      exact Nat.add_left_cancel h3
    have hne : LinearMap.ker πQ ≠ ⊥ := by
      intro hbot
      rw [hbot, finrank_bot] at hker1
      norm_num at hker1
    obtain ⟨k, hk_mem, hk_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    have hkoff : k 1 ≠ 0 ∨ k 2 ≠ 0 := by
      by_contra h
      have hk1 : k 1 = 0 := by by_contra h1; exact h (Or.inl h1)
      have hk2 : k 2 = 0 := by by_contra h2; exact h (Or.inr h2)
      have hk0 : k 0 ≠ 0 := by
        intro h0
        apply hk_ne
        funext j
        fin_cases j <;> simp [h0, hk1, hk2]
      let t : K := -(q0 0) / (k 0)
      have hcalc : (-(q0 0) / (k 0)) * k 0 = -(q0 0) := by
        rw [div_eq_mul_inv, mul_assoc, inv_mul_cancel₀ hk0, mul_one]
      have hzero : q0 + t • k = 0 := by
        funext j
        have hcases : j = 0 ∨ j = 1 ∨ j = 2 := by
          fin_cases j
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr rfl)
        rcases hcases with h | h | h
        · rw [h]
          show q0 0 + t * k 0 = 0
          dsimp only [t]
          rw [hcalc]
          ring
        · rw [h]
          show q0 1 + t * k 1 = 0
          rw [hk1, h10]
          ring
        · rw [h]
          show q0 2 + t * k 2 = 0
          rw [hk2, h20]
          ring
      have hkimage : πQ k = 0 := LinearMap.mem_ker.mp hk_mem
      have hbzero : b = 0 := by
        have h := congrArg πQ hzero
        rw [map_zero, map_add, map_smul, hq0, hkimage, smul_zero, add_zero] at h
        exact h
      exact hb hbzero
    refine ⟨q0 + k, ?_, ?_⟩
    · rw [map_add, hq0, LinearMap.mem_ker.mp hk_mem, add_zero]
    · simpa [h10, h20] using hkoff

lemma exists_rankOne_colMap_of_off_axis (q : Fin 3 → K) (hq : q 1 ≠ 0 ∨ q 2 ≠ 0) :
    ∃ R : ZpdAffineRankA4.K4 (K := K),
      R.1 ∈ rankOneK4 (K := K) ∧ colMap R = q := by
  classical
  have hsolve : ∃ v1 v2 : K, q 0 + q 1 * v1 + q 2 * v2 = 0 := by
    by_cases h1 : q 1 ≠ 0
    · refine ⟨-(q 0) / q 1, 0, ?_⟩
      have hc : q 1 * (-(q 0) / q 1) = -(q 0) := by
        rw [div_eq_mul_inv]
        calc q 1 * (-(q 0) * (q 1)⁻¹) = -(q 0) * (q 1 * (q 1)⁻¹) := by ring
          _ = -(q 0) := by rw [mul_inv_cancel₀ h1, mul_one]
      rw [hc]
      ring
    · have h1z : q 1 = 0 := not_not.mp h1
      have h2 : q 2 ≠ 0 := by
        rcases hq with h | h
        · exact absurd h h1
        · exact h
      refine ⟨0, -(q 0) / q 2, ?_⟩
      have hc : q 2 * (-(q 0) / q 2) = -(q 0) := by
        rw [div_eq_mul_inv]
        calc q 2 * (-(q 0) * (q 2)⁻¹) = -(q 0) * (q 2 * (q 2)⁻¹) := by ring
          _ = -(q 0) := by rw [mul_inv_cancel₀ h2, mul_one]
      rw [h1z, hc]
      ring
  obtain ⟨v1, v2, hvsum⟩ := hsolve
  let u : Fin 7 → K := ![0, 0, 0, 0, q 0, q 1, q 2]
  let v : Fin 3 → K := vOne v1 v2
  let M : M73 K := outer u v
  have hu : u ≠ 0 := by
    intro hu0
    rcases hq with h | h
    · apply h
      have hh := congrFun hu0 5
      simpa [u] using hh
    · apply h
      have hh := congrFun hu0 6
      simpa [u] using hh
  have hv : v ≠ 0 := vOne_ne_zero v1 v2
  have hMK : M ∈ ZpdAffineRankA4.K4 := by
    rw [outer_mem_K4_iff]
    have h0 : u 0 * v 0 = 0 := by simp [u, v, vOne]
    have h1 : u 1 * v 0 = 0 := by simp [u, v, vOne]
    have h2 : u 2 * v 0 = 0 := by simp [u, v, vOne]
    have h3 : u 3 * v 0 = 0 := by simp [u, v, vOne]
    have htr : u 4 * v 0 + u 5 * v 1 + u 6 * v 2 = 0 := by
      have h : u 4 * v 0 + u 5 * v 1 + u 6 * v 2 = q 0 + q 1 * v1 + q 2 * v2 := by
        simp [u, v, vOne]
      rw [h, hvsum]
    exact ⟨h0, h1, h2, h3, htr⟩
  have hrank : M.rank = 1 := rank_outer_eq_one u v hu hv
  refine ⟨⟨M, hMK⟩, ⟨hMK, hrank⟩, ?_⟩
  funext j
  fin_cases j <;> simp [colMap, M, outer_apply, u, v, vOne]


/-! ## The pair dichotomy for `K₄` -/

theorem pairDichotomy_K4 : ZpdPaperAudit.PairDichotomy 3 (paperK4 (K := K)) := by
  intro T hTcont hcodim h0 τ hτ
  classical
  change AffContained T (ZpdAffineRankA4.K4 (K := K)) at hTcont
  change AffCodim (ZpdAffineRankA4.K4 (K := K)) T = 2 at hcodim
  by_cases hlow : ∃ A ∈ T, Matrix.rank A ≤ 1
  · exact Or.inl hlow
  by_cases hcol : ∃ A ∈ T, Matrix.rank A = 2 ∧ ColPlaneNotInPerp A τ
  · exact Or.inr hcol
  exfalso
  have hNoLow : ∀ A ∈ T, ¬ Matrix.rank A ≤ 1 := fun A hA h => hlow ⟨A, hA, h⟩
  have hNoCol : ∀ A ∈ T, ¬ (Matrix.rank A = 2 ∧ ColPlaneNotInPerp A τ) :=
    fun A hA h => hcol ⟨A, hA, h⟩
  obtain ⟨w, hwτ, hwne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hτ
  obtain ⟨π, b, hπsurj, hπker, hfibre, hb0⟩ := exists_fibre_codim2 T hTcont hcodim h0
  obtain ⟨R, hRmem, S, hSmem, hind⟩ := exists_independent_images_of_surjective π hπsurj
  have hRrank : Matrix.rank R.1 = 1 := hRmem.2
  have hSrank : Matrix.rank S.1 = 1 := hSmem.2
  have hpairR := pairing_relation T hNoLow hNoCol hwτ π b hb0 hfibre hRrank hSrank hind
  have hR0_imp_S0 := hpairR.1
  have hRne_imp_Sne := hpairR.2.1
  have hRne_imp_Sprop := hpairR.2.2
  by_cases hR0 : wRow w R.1 = 0
  · -- Case A
    have hS0 : wRow w S.1 = 0 := hR0_imp_S0 hR0
    have hbad_zero : ∀ U (hU : U ∈ ZpdAffineRankA4.K4 (K := K)),
        U ∈ badSet w → π ⟨U, hU⟩ = 0 := by
      intro U hU hUbad
      rcases hUbad with ⟨hUK, hUrank, hUw⟩
      by_contra hπU
      have hU'rank : Matrix.rank (⟨U, hU⟩ : ZpdAffineRankA4.K4 (K := K)).1 = 1 := hUrank
      rcases pair_indep_left_or_right hind hπU with hli | hli
      · have hp := pairing_relation T hNoLow hNoCol hwτ π b hb0 hfibre hRrank hU'rank hli
        exact hUw (hp.1 hR0)
      · have hp := pairing_relation T hNoLow hNoCol hwτ π b hb0 hfibre hSrank hU'rank hli
        exact hUw (hp.1 hS0)
    have hker_le : Submodule.comap (ZpdAffineRankA4.K4 (K := K)).subtype (badSpan w) ≤
        LinearMap.ker π := by
      intro y hy
      rw [LinearMap.mem_ker]
      have hy' : y.1 ∈ badSpan w := hy
      refine Submodule.span_induction (p := fun M _ =>
        ∀ (hMK : M ∈ ZpdAffineRankA4.K4 (K := K)), π ⟨M, hMK⟩ = 0)
        ?_ ?_ ?_ ?_ hy' y.2
      · intro A hA hAK
        exact hbad_zero A hAK hA
      · intro hzero
        have h0' : (⟨(0 : M73 K), hzero⟩ : ZpdAffineRankA4.K4 (K := K)) = 0 := Subtype.ext rfl
        rw [h0', map_zero]
      · intro A B hA hB ihA ihB hAB
        have hAK : A ∈ ZpdAffineRankA4.K4 (K := K) := badSpan_le_K4 w hA
        have hBK : B ∈ ZpdAffineRankA4.K4 (K := K) := badSpan_le_K4 w hB
        have hsum : (⟨A + B, hAB⟩ : ZpdAffineRankA4.K4 (K := K)) =
            ⟨A, hAK⟩ + ⟨B, hBK⟩ := Subtype.ext rfl
        rw [hsum, map_add, ihA hAK, ihB hBK, add_zero]
      · intro c A hA ih hcA
        have hAK : A ∈ ZpdAffineRankA4.K4 (K := K) := badSpan_le_K4 w hA
        have hsm : (⟨c • A, hcA⟩ : ZpdAffineRankA4.K4 (K := K)) = c • ⟨A, hAK⟩ :=
          Subtype.ext rfl
        rw [hsm, map_smul, ih hAK, smul_zero]
    have hfr_le : Module.finrank K (badSpan w) ≤ 14 := by
      have hmono := Submodule.finrank_mono hker_le
      have heq : Module.finrank K
          (Submodule.comap (ZpdAffineRankA4.K4 (K := K)).subtype (badSpan w)) =
          Module.finrank K (badSpan w) :=
        (Submodule.comapSubtypeEquivOfLe (badSpan_le_K4 w)).finrank_eq
      rw [heq, finrank_ker_pi_eq_fourteen π hπsurj] at hmono
      exact hmono
    by_cases hwbot0 : wBot w = 0
    · -- `w_bot = 0`: `S_w = V₀`; factor `π` through `colMap`
      have hbadV0 : badSpan w = V0 (K := K) := badSpan_eq_V0_of_wBot_eq_zero w hwne hwbot0
      have hkerV0 : Submodule.comap (ZpdAffineRankA4.K4 (K := K)).subtype (V0 (K := K)) ≤
          LinearMap.ker π := by
        rw [← hbadV0]
        exact hker_le
      have hkerV0' : LinearMap.ker (colMap (K := K)) ≤ LinearMap.ker π := by
        rw [ker_colMap_eq]
        exact hkerV0
      obtain ⟨πQ, hπQfac⟩ := exists_factor_of_ker_le π hkerV0'
      have hπQsurj : Function.Surjective πQ := by
        intro q
        obtain ⟨x, hx⟩ := hπsurj q
        refine ⟨colMap x, ?_⟩
        change (πQ.comp (colMap (K := K))) x = q
        rw [← hπQfac]
        exact hx
      obtain ⟨q, hq_line, hq_off⟩ := exists_line_point_off_axis πQ hπQsurj b hb0
      obtain ⟨R0, hR0mem, hR0col⟩ := exists_rankOne_colMap_of_off_axis q hq_off
      have hR0K : R0.1 ∈ ZpdAffineRankA4.K4 (K := K) := hR0mem.1
      have hR0T : R0.1 ∈ T := by
        apply (hfibre R0.1 hR0K).mp
        rw [hπQfac]
        change πQ (colMap R0) = b
        rw [hR0col]
        exact hq_line
      exact hNoLow R0.1 hR0T (le_of_eq hR0mem.2)
    · -- `w_bot ≠ 0`: dimension `S_w ≥ 15`
      have hge15 : 15 ≤ Module.finrank K (badSpan w) := finrank_badSpan_ge_fifteen w hwbot0
      exact absurd (le_trans hge15 hfr_le) (by norm_num)
  · -- Case B
    have hRw : wRow w R.1 ≠ 0 := hR0
    have hSne : wRow w S.1 ≠ 0 := hRne_imp_Sne hRw
    obtain ⟨u0, v0, hReq, hu0ne, hv0ne⟩ := exists_outer_of_rank_eq_one R.1 hRrank
    have hwRdot : w ⬝ᵥ u0 ≠ 0 := by
      intro hd
      apply hRw
      rw [hReq, wRow_outer, hd, zero_smul]
    have hdR : wRow w R.1 = (w ⬝ᵥ u0) • v0 := by
      rw [hReq, wRow_outer]
    rcases hRne_imp_Sprop hRw with ⟨cs, hcsne, hcs⟩
    have hdS : ∃ d : K, wRow w S.1 = d • v0 :=
      ⟨cs * (w ⬝ᵥ u0), by rw [hcs, hdR, smul_smul]⟩
    have hout_zero : ∀ U (hU : U ∈ ZpdAffineRankA4.K4 (K := K)),
        U ∈ ZpdAffineRankA4.rankOneOutsideK4 (K := K) v0 → π ⟨U, hU⟩ = 0 := by
      intro U hU hUout
      rcases hUout with ⟨hUK, u, v, hUeq, hu, hv, hnotprop⟩
      have hUrank : Matrix.rank U = 1 := by
        rw [hUeq]
        exact rank_outer_eq_one u v hu hv
      have hU'rank : Matrix.rank (⟨U, hU⟩ : ZpdAffineRankA4.K4 (K := K)).1 = 1 := hUrank
      by_contra hπU
      have hwU' : wRow w U = (w ⬝ᵥ u) • v := by
        rw [hUeq, wRow_outer]
      rcases pair_indep_left_or_right hind hπU with hli | hli
      · have hp := pairing_relation T hNoLow hNoCol hwτ π b hb0 hfibre hRrank hU'rank hli
        obtain ⟨c, hcne, hceq⟩ := hp.2.2 hRw
        have hwUne : wRow w U ≠ 0 := hp.2.1 hRw
        have hwU : wRow w U = (c * (w ⬝ᵥ u0)) • v0 := by
          rw [hceq, hdR, smul_smul]
        rw [hwU'] at hwUne hwU
        have hwu : w ⬝ᵥ u ≠ 0 := by
          intro hd
          rw [hd, zero_smul] at hwUne
          exact hwUne rfl
        apply hnotprop
        refine ⟨(w ⬝ᵥ u)⁻¹ * (c * (w ⬝ᵥ u0)), ?_⟩
        calc v = (w ⬝ᵥ u)⁻¹ • ((w ⬝ᵥ u) • v) := by
              rw [smul_smul, inv_mul_cancel₀ hwu, one_smul]
          _ = (w ⬝ᵥ u)⁻¹ • ((c * (w ⬝ᵥ u0)) • v0) := by rw [hwU]
          _ = ((w ⬝ᵥ u)⁻¹ * (c * (w ⬝ᵥ u0))) • v0 := by rw [smul_smul]
      · have hp := pairing_relation T hNoLow hNoCol hwτ π b hb0 hfibre hSrank hU'rank hli
        obtain ⟨c, hcne, hceq⟩ := hp.2.2 hSne
        have hwUne : wRow w U ≠ 0 := hp.2.1 hSne
        rcases hdS with ⟨dS, hdS⟩
        have hwU : wRow w U = (c * dS) • v0 := by
          rw [hceq, hdS, smul_smul]
        rw [hwU'] at hwUne hwU
        have hwu : w ⬝ᵥ u ≠ 0 := by
          intro hd
          rw [hd, zero_smul] at hwUne
          exact hwUne rfl
        apply hnotprop
        refine ⟨(w ⬝ᵥ u)⁻¹ * (c * dS), ?_⟩
        calc v = (w ⬝ᵥ u)⁻¹ • ((w ⬝ᵥ u) • v) := by
              rw [smul_smul, inv_mul_cancel₀ hwu, one_smul]
          _ = (w ⬝ᵥ u)⁻¹ • ((c * dS) • v0) := by rw [hwU]
          _ = ((w ⬝ᵥ u)⁻¹ * (c * dS)) • v0 := by rw [smul_smul]
    have hle_K4 : ZpdAffineRankA4.outsideSpanK4 (K := K) v0 ≤ ZpdAffineRankA4.K4 (K := K) := by
      rw [ZpdAffineRankA4.outsideSpanK4, Submodule.span_le]
      rintro A ⟨hA, -⟩
      exact hA
    have hker_le : Submodule.comap (ZpdAffineRankA4.K4 (K := K)).subtype
        (ZpdAffineRankA4.outsideSpanK4 (K := K) v0) ≤ LinearMap.ker π := by
      intro y hy
      rw [LinearMap.mem_ker]
      have hy' : y.1 ∈ ZpdAffineRankA4.outsideSpanK4 (K := K) v0 := hy
      refine Submodule.span_induction (p := fun M _ =>
        ∀ (hMK : M ∈ ZpdAffineRankA4.K4 (K := K)), π ⟨M, hMK⟩ = 0)
        ?_ ?_ ?_ ?_ hy' y.2
      · intro A hA hAK
        exact hout_zero A hAK hA
      · intro hzero
        have h0' : (⟨(0 : M73 K), hzero⟩ : ZpdAffineRankA4.K4 (K := K)) = 0 := Subtype.ext rfl
        rw [h0', map_zero]
      · intro A B hA hB ihA ihB hAB
        have hAK : A ∈ ZpdAffineRankA4.K4 (K := K) := hle_K4 hA
        have hBK : B ∈ ZpdAffineRankA4.K4 (K := K) := hle_K4 hB
        have hsum : (⟨A + B, hAB⟩ : ZpdAffineRankA4.K4 (K := K)) =
            ⟨A, hAK⟩ + ⟨B, hBK⟩ := Subtype.ext rfl
        rw [hsum, map_add, ihA hAK, ihB hBK, add_zero]
      · intro c A hA ih hcA
        have hAK : A ∈ ZpdAffineRankA4.K4 (K := K) := hle_K4 hA
        have hsm : (⟨c • A, hcA⟩ : ZpdAffineRankA4.K4 (K := K)) = c • ⟨A, hAK⟩ :=
          Subtype.ext rfl
        rw [hsm, map_smul, ih hAK, smul_zero]
    have hfr_le : Module.finrank K (ZpdAffineRankA4.outsideSpanK4 (K := K) v0) ≤ 14 := by
      have hmono := Submodule.finrank_mono hker_le
      have heq : Module.finrank K (Submodule.comap (ZpdAffineRankA4.K4 (K := K)).subtype
          (ZpdAffineRankA4.outsideSpanK4 (K := K) v0)) =
          Module.finrank K (ZpdAffineRankA4.outsideSpanK4 (K := K) v0) :=
        (Submodule.comapSubtypeEquivOfLe hle_K4).finrank_eq
      rw [heq, finrank_ker_pi_eq_fourteen π hπsurj] at hmono
      exact hmono
    have hge15 := ZpdAffineRankA4.outside_line_K4 (K := K) v0 hv0ne
    exact absurd (le_trans hge15 hfr_le) (by norm_num)

end ZpdPairK4

/-! ## Wrapper in the exact form of the statement ledger -/

theorem pairDichotomy_3_paperK4 {K : Type*} [Field K] :
    ZpdPaperAudit.PairDichotomy 3 (ZpdPaperAudit.paperK4 (K := K)) :=
  ZpdPairK4.pairDichotomy_K4
