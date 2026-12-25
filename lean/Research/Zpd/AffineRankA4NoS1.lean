import Research.Zpd.AffineRankA4Slice
import Research.Zpd.AffineRankA4Bound

/-!
# Theorem `thm:no-s1` for `zpd-affine-rank-a4.tex`

This module formalizes the implication
`thm:pair-dichotomy → thm:no-s1` of `papers/zpd-affine-rank-a4.tex`
(Section 5).  The slice reduction `lem:slice-reduction` is proved in
`AffineRankA4Slice.lean`; the border rank-one fibre lemma and the rank-one
decomposition of border matrices are used to complete a rank-at-most-one or
rank-two matrix in the slice to a rank-at-most-two point of the original
affine fibre.

The pair dichotomy is stated in the ledger for the two blocks `K_3 ⊂ M_{7×4}`
and `K_4 ⊂ M_{7×3}`.  We transport it to the embedded blocks `block3` and
`block4` inside `M_7(K)` (zeros in the border columns), where the slice
reduction produces its affine subspace.
-/

open Matrix ZpdAffineRank
open scoped BigOperators Matrix

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace ZpdPaperAudit

variable {K : Type*} [Field K]

/-! ## Pair dichotomy for an embedded kernel block -/

/-- Pair dichotomy for a block `Ki ≤ M_7(K)` embedded in the ambient
`7 × 7` matrix space. -/
def PairDichotomyEmbedded (Ki : Submodule K (Mat77 K)) : Prop :=
  ∀ T : AffineSubspace K (Mat77 K),
    AffContained T Ki → AffCodim Ki T = 2 →
      (0 : Mat77 K) ∉ (T : Set (Mat77 K)) →
      ∀ τ : Submodule K (Fin 7 → K), τ ≠ ⊥ →
        (∃ A ∈ T, Matrix.rank A ≤ 1) ∨
          (∃ A ∈ T, Matrix.rank A = 2 ∧ ColPlaneNotInPerp A τ)

/-- The column span of a matrix is unchanged by embedding it into the first
`q` columns of a `7 × 7` matrix. -/
lemma span_cols_firstColsEmbed (q : ℕ) (hq : q ≤ 7)
    (M : Matrix (Fin 7) (Fin q) K) :
    Submodule.span K (Set.range (Zpd.A4Paper.firstColsEmbed (K := K) q hq M).col) =
      Submodule.span K (Set.range M.col) := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    by_cases hj : (j : ℕ) < q
    · refine Submodule.subset_span ⟨⟨j, hj⟩, ?_⟩
      funext i
      simp only [Matrix.col_apply, Matrix.vecMulVec_apply,
        Zpd.A4Paper.firstColsEmbed_apply, hj]
      rfl
    · have hzero : (Zpd.A4Paper.firstColsEmbed (K := K) q hq M).col j = 0 := by
        funext i
        rw [Matrix.col_apply, Zpd.A4Paper.firstColsEmbed_apply, dite_eq_right hj]
        rfl
      rw [hzero]
      exact Submodule.zero_mem _
  · rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    let j7 : Fin 7 := ⟨(j : ℕ), by exact lt_of_lt_of_le j.isLt hq⟩
    refine Submodule.subset_span ⟨j7, ?_⟩
    funext i
    simp only [Matrix.col_apply, Zpd.A4Paper.firstColsEmbed_apply]
    rw [dite_eq_left j.isLt]

/-- The range of `mulVecLin` of an embedded matrix is unchanged by the
embedding. -/
lemma range_mulVecLin_firstColsEmbed (q : ℕ) (hq : q ≤ 7)
    (M : Matrix (Fin 7) (Fin q) K) :
    LinearMap.range (Zpd.A4Paper.firstColsEmbed (K := K) q hq M).mulVecLin =
      LinearMap.range M.mulVecLin := by
  rw [Matrix.range_mulVecLin, Matrix.range_mulVecLin]
  exact span_cols_firstColsEmbed q hq M

/-- The column-plane non-orthogonality predicate is invariant under the
first-columns embedding. -/
lemma colPlaneNotInPerp_firstColsEmbed_iff (q : ℕ) (hq : q ≤ 7)
    (M : Matrix (Fin 7) (Fin q) K) (τ : Submodule K (Fin 7 → K)) :
    ColPlaneNotInPerp (Zpd.A4Paper.firstColsEmbed (K := K) q hq M) τ ↔
      ColPlaneNotInPerp M τ := by
  unfold ColPlaneNotInPerp
  rw [range_mulVecLin_firstColsEmbed q hq M]

/-- The first-columns trim is a left inverse of the embedding. -/
lemma firstColsTrim_firstColsEmbed (q : ℕ) (hq : q ≤ 7)
    (M : Matrix (Fin 7) (Fin q) K) :
    Zpd.A4Paper.firstColsTrim (K := K) q hq
      (Zpd.A4Paper.firstColsEmbed (K := K) q hq M) = M := by
  ext i j
  simp only [Zpd.A4Paper.firstColsTrim_apply, Zpd.A4Paper.firstColsEmbed_apply]
  rw [dite_eq_left j.isLt]

/-- Pull back the pair dichotomy from a `7 × q` block to its embedding in
`M_7(K)`.  The affine subspace `T` is assumed nonempty (in the application it
is the slice `SliceTset`, which is nonempty because `π` is onto). -/
lemma pairDichotomy_pullback
    {q : ℕ} (hq : q ≤ 7)
    {paperK : Submodule K (Matrix (Fin 7) (Fin q) K)}
    {blockK : Submodule K (Mat77 K)}
    (hpair : PairDichotomy q paperK)
    (hemb : ∀ N ∈ paperK,
      Zpd.A4Paper.firstColsEmbed (K := K) q hq N ∈ blockK)
    (htrim : ∀ M ∈ blockK,
      Zpd.A4Paper.firstColsTrim (K := K) q hq M ∈ paperK)
    (hemb_trim : ∀ M ∈ blockK,
      Zpd.A4Paper.firstColsEmbed (K := K) q hq
        (Zpd.A4Paper.firstColsTrim (K := K) q hq M) = M)
    (hblock_eq_paper : Module.finrank K blockK = Module.finrank K paperK)
    (T : AffineSubspace K (Mat77 K)) (hTcont : AffContained T blockK)
    (hcodim : AffCodim blockK T = 2)
    (hTne : (↑T : Set (Mat77 K)).Nonempty)
    (h0notT : (0 : Mat77 K) ∉ (T : Set (Mat77 K)))
    (τ : Submodule K (Fin 7 → K)) (hτ : τ ≠ ⊥) :
    (∃ A ∈ T, Matrix.rank A ≤ 1) ∨
      (∃ A ∈ T, Matrix.rank A = 2 ∧ ColPlaneNotInPerp A τ) := by
  classical
  let trimLM := Zpd.A4Paper.firstColsTrim (K := K) q hq
  obtain ⟨pT, hpT⟩ := hTne
  -- The image of `T` under the first-columns trim, with base point `trim pT`.
  let T' : AffineSubspace K (Matrix (Fin 7) (Fin q) K) :=
    AffineSubspace.mk' (trimLM pT) (T.direction.map trimLM)
  have hT'mem : ∀ A' : Matrix (Fin 7) (Fin q) K,
      A' ∈ T' ↔ Zpd.A4Paper.firstColsEmbed (K := K) q hq A' ∈ T := by
    intro A'
    constructor
    · intro hA'
      rw [AffineSubspace.mem_mk'] at hA'
      have hdiff : A' - trimLM pT ∈ T.direction.map trimLM := by
        rwa [vsub_eq_sub] at hA'
      obtain ⟨D, hD, hDtrim⟩ := Submodule.mem_map.mp hdiff
      let pSum : Mat77 K := pT + D
      have hpSumT : pSum ∈ T := by
        have hv := AffineSubspace.vadd_mem_of_mem_direction hD hpT
        have hveq : D +ᵥ pT = pSum := by
          change D + pT = pT + D
          exact add_comm D pT
        rwa [hveq] at hv
      have hpSumBlock : pSum ∈ blockK := hTcont pSum hpSumT
      have htrim_sum : trimLM pSum = A' := by
        change trimLM (pT + D) = A'
        rw [map_add]
        rw [hDtrim]
        abel
      have hemb_eq : Zpd.A4Paper.firstColsEmbed (K := K) q hq A' = pSum := by
        rw [← htrim_sum]
        exact hemb_trim pSum hpSumBlock
      rw [hemb_eq]
      exact hpSumT
    · intro hA
      have hdiff_dir : Zpd.A4Paper.firstColsEmbed (K := K) q hq A' - pT ∈ T.direction :=
        AffineSubspace.vsub_mem_direction hA hpT
      have htrim_diff : trimLM (Zpd.A4Paper.firstColsEmbed (K := K) q hq A' - pT) =
          A' - trimLM pT := by
        rw [map_sub, firstColsTrim_firstColsEmbed q hq A']
      rw [AffineSubspace.mem_mk', vsub_eq_sub]
      refine Submodule.mem_map.mpr ⟨Zpd.A4Paper.firstColsEmbed (K := K) q hq A' - pT,
        hdiff_dir, htrim_diff⟩
  -- Containment in `paperK`.
  have hT'cont : AffContained T' paperK := by
    intro A' hA'
    have hAT : Zpd.A4Paper.firstColsEmbed (K := K) q hq A' ∈ T := (hT'mem A').mp hA'
    have hblock : Zpd.A4Paper.firstColsEmbed (K := K) q hq A' ∈ blockK := hTcont _ hAT
    have htrimA' : trimLM (Zpd.A4Paper.firstColsEmbed (K := K) q hq A') = A' :=
      firstColsTrim_firstColsEmbed q hq A'
    rw [← htrimA']
    exact htrim _ hblock
  -- Dimension of the direction of `T'` equals that of `T`.
  have hdirfin : Module.finrank K T'.direction = Module.finrank K T.direction := by
    let trimRestr : T.direction →ₗ[K] Matrix (Fin 7) (Fin q) K :=
      trimLM.comp T.direction.subtype
    have hker : LinearMap.ker trimRestr = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro D hDker
      have htrim0 : trimLM (D : Mat77 K) = 0 := LinearMap.mem_ker.mp hDker
      have hDblock : (D : Mat77 K) ∈ blockK := by
        have hmemT : (D : Mat77 K) +ᵥ pT ∈ T :=
          AffineSubspace.vadd_mem_of_mem_direction D.2 hpT
        have hsum_block : (D : Mat77 K) + pT ∈ blockK := hTcont _ hmemT
        have hpTblock : pT ∈ blockK := hTcont pT hpT
        have hsub : (D : Mat77 K) + pT - pT = (D : Mat77 K) := by abel
        rw [← hsub]
        exact Submodule.sub_mem blockK hsum_block hpTblock
      have hemb_eq := hemb_trim (D : Mat77 K) hDblock
      rw [htrim0, map_zero] at hemb_eq
      apply Subtype.ext
      exact hemb_eq.symm
    have hrange : LinearMap.range trimRestr = T.direction.map trimLM := by
      ext A'
      constructor
      · rintro ⟨D, rfl⟩
        exact ⟨(D : Mat77 K), D.2, rfl⟩
      · rintro ⟨D, hD, rfl⟩
        exact ⟨⟨D, hD⟩, rfl⟩
    have hrn := LinearMap.finrank_range_add_finrank_ker trimRestr
    rw [hker, finrank_bot, add_zero, hrange] at hrn
    rw [AffineSubspace.direction_mk']
    exact hrn
  -- Codimension of `T'` in `paperK`.
  have hT'codim : AffCodim paperK T' = 2 := by
    unfold AffCodim at hcodim ⊢
    rw [hblock_eq_paper] at hcodim
    rw [hdirfin]
    exact hcodim
  -- `0 ∉ T'`.
  have h0notT' : (0 : Matrix (Fin 7) (Fin q) K) ∉ (T' : Set (Matrix (Fin 7) (Fin q) K)) := by
    intro h0T'
    have h0T : Zpd.A4Paper.firstColsEmbed (K := K) q hq 0 ∈ T := (hT'mem 0).mp h0T'
    rw [map_zero] at h0T
    exact h0notT h0T
  -- Apply the pair dichotomy on `T'` and pull the witness back.
  obtain hres := hpair T' hT'cont hT'codim h0notT' τ hτ
  rcases hres with ⟨A', hA'T', hrank⟩ | ⟨A', hA'T', hrank, hcol⟩
  · refine Or.inl ⟨Zpd.A4Paper.firstColsEmbed (K := K) q hq A', (hT'mem A').mp hA'T', ?_⟩
    rw [Zpd.A4Paper.rank_firstColsEmbed]
    exact hrank
  · refine Or.inr ⟨Zpd.A4Paper.firstColsEmbed (K := K) q hq A', (hT'mem A').mp hA'T', ?_, ?_⟩
    · rw [Zpd.A4Paper.rank_firstColsEmbed]
      exact hrank
    · exact (colPlaneNotInPerp_firstColsEmbed_iff q hq A' τ).mpr hcol


/-! ## Independent second linear form -/

/-- Any nonzero linear form on a finite-dimensional space of dimension
greater than one has an independent companion linear form. -/
lemma exists_independent_companion {M : Type*} [AddCommGroup M] [Module K M]
    [Module.Finite K M] (μ : M →ₗ[K] K) (hμ : μ ≠ 0)
    (hdim : 1 < Module.finrank K M) :
    ∃ ν : M →ₗ[K] K,
      ∀ a b : K, a • μ + b • ν = 0 → a = 0 ∧ b = 0 := by
  classical
  have hxex : ∃ x : M, μ x ≠ 0 := by
    by_contra hno
    apply hμ
    apply LinearMap.ext
    intro x
    by_contra hx
    exact hno ⟨x, hx⟩
  obtain ⟨x, hx⟩ := hxex
  -- The span of `x` has dimension at most one, so there is `y` outside it.
  have hspan_le : Module.finrank K (Submodule.span K ({x} : Set M)) ≤ 1 := by
    have h := finrank_span_le_ncard (R := K) ({x} : Set M)
      (Set.finite_singleton x)
    rwa [Set.ncard_singleton] at h
  have hspan_lt : Module.finrank K (Submodule.span K ({x} : Set M)) <
      Module.finrank K M := lt_of_le_of_lt hspan_le hdim
  obtain ⟨y, hy⟩ := Submodule.exists_of_finrank_lt (Submodule.span K ({x} : Set M)) hspan_lt
  have hyN : y ∉ Submodule.span K ({x} : Set M) := by
    simpa only [one_smul] using hy 1 one_ne_zero
  -- Extend the zero functional on `span{x}` to a functional taking value 1 at `y`.
  obtain ⟨ν, hνker, hνy⟩ :=
    LinearMap.exists_extend_of_notMem (K := K) (V := M) (V' := K)
      (p := Submodule.span K ({x} : Set M)) (0 : Submodule.span K ({x} : Set M) →ₗ[K] K)
      hyN (1 : K)
  have hνx : ν x = 0 := by
    have h := LinearMap.congr_fun hνker ⟨x, Submodule.subset_span (Set.mem_singleton x)⟩
    simpa using h
  refine ⟨ν, ?_⟩
  intro a b hab
  have hvalx := LinearMap.congr_fun hab x
  simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hνx, mul_zero,
    add_zero] at hvalx
  have ha : a = 0 := by
    rcases mul_eq_zero.mp hvalx with h | h
    · exact h
    · exact absurd h hx
  have hvaly := LinearMap.congr_fun hab y
  simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, ha, zero_mul,
    zero_add, hνy, mul_one] at hvaly
  exact ⟨ha, hvaly⟩

/-! ## A spanning family detects non-orthogonality -/

/-- If a vector is not orthogonal to the span of a family, it is not
orthogonal to some member of the family. -/
lemma exists_dot_ne_zero_of_not_mem_vecPerp {ι : Type*} (v : ι → Fin 7 → K)
    (p : Fin 7 → K)
    (hp : p ∉ vecPerp (K := K) (Submodule.span K (Set.range v))) :
    ∃ j : ι, v j ⬝ᵥ p ≠ 0 := by
  by_contra hno
  apply hp
  intro t ht
  refine Submodule.span_induction
    (p := fun t _ => t ⬝ᵥ p = 0) ?mem ?zero ?add ?smul ht
  · intro x hx
    rw [Set.mem_range] at hx
    obtain ⟨j, rfl⟩ := hx
    by_contra hne
    exact hno ⟨j, hne⟩
  · simp only [zero_dotProduct]
  · intro x y _ _ ihx ihy
    rw [add_dotProduct, ihx, ihy, add_zero]
  · intro a x _ ih
    rw [smul_dotProduct, ih, smul_zero]

/-! ## `thm:no-s1` conditional on the pair dichotomy -/

/-- Theorem `thm:no-s1` for a kernel space `V = K_i ⊔ U` with border
`U = borderSpaceK q ≃ M_{7×m}(K)` (`q + m = 7`, `m ≥ 3`), assuming the
pair dichotomy for the embedded block `K_i` and the slice reduction. -/
lemma noAvoidingCodimThreeS_one_of
    {q m : ℕ} (hqm : q + m = 7) (hm3 : 3 ≤ m)
    {V Ki : Submodule K (Mat77 K)}
    (hU : Zpd.A4Paper.borderSpaceK (K := K) q ≤ V) (hKi : Ki ≤ V)
    (hsup : V = Ki ⊔ Zpd.A4Paper.borderSpaceK (K := K) q)
    (hslice : SliceReductionStatement V (Zpd.A4Paper.borderSpaceK (K := K) q)
      Ki hU hKi)
    (hpair : ∀ T : AffineSubspace K (Mat77 K),
      AffContained T Ki → AffCodim Ki T = 2 →
      (↑T : Set (Mat77 K)).Nonempty →
      (0 : Mat77 K) ∉ (T : Set (Mat77 K)) →
      ∀ τ : Submodule K (Fin 7 → K), τ ≠ ⊥ →
        (∃ A ∈ T, Matrix.rank A ≤ 1) ∨
          (∃ A ∈ T, Matrix.rank A = 2 ∧ ColPlaneNotInPerp A τ)) :
    NoAvoidingCodimThreeS V (Zpd.A4Paper.borderSpaceK (K := K) q) hU 1 := by
  classical
  intro hfibre
  obtain ⟨π, b, hπsurj, havoid, hs⟩ := hfibre
  -- The image `W` of the border space and its dimension one.
  let W : Submodule K (Fin 3 → K) :=
    LinearMap.range (π.comp (subIncl hU))
  have hsW : Module.finrank K W = 1 := by
    change Module.finrank K (LinearMap.range (π.comp (subIncl hU))) = 1 at hs
    exact hs
  -- Slice reduction.
  have hslice' := hslice π b hπsurj havoid
  obtain ⟨hs2, hbW, T, hTmem, hTcont, hcodim, h0notT⟩ := hslice'
  change AffCodim Ki T = 3 - Module.finrank K W at hcodim
  rw [hsW] at hcodim
  norm_num at hcodim
  have hcodim2 : AffCodim Ki T = 2 := hcodim
  -- The slice `T` is nonempty: decompose a preimage of `b` in `V = K_i ⊔ U`.
  have hTne : (↑T : Set (Mat77 K)).Nonempty := by
    obtain ⟨x, hx⟩ := hπsurj b
    have hxV : (x : Mat77 K) ∈ Ki ⊔ Zpd.A4Paper.borderSpaceK (K := K) q := by
      rw [← hsup]
      exact x.2
    obtain ⟨k, hkKi, u, hkU, hku⟩ := Submodule.mem_sup.mp hxV
    refine ⟨k, (hTmem k).mpr ?_⟩
    -- Show `k ∈ SliceTset`.
    rw [SliceTset]
    refine ⟨hkKi, ?_⟩
    let πU : Zpd.A4Paper.borderSpaceK (K := K) q →ₗ[K] (Fin 3 → K) :=
      π.comp (subIncl hU)
    have hx_eq : x = (⟨k, hKi hkKi⟩ : V) + (⟨u, hU hkU⟩ : V) := by
      apply Subtype.ext
      exact hku.symm
    have hπx : π x = b := hx
    have hπk : π ⟨k, hKi hkKi⟩ + π ⟨u, hU hkU⟩ = b := by
      rw [← map_add, ← hx_eq]
      exact hπx
    have hsub_eq : b - π ⟨k, hKi hkKi⟩ = π ⟨u, hU hkU⟩ := by
      calc b - π ⟨k, hKi hkKi⟩ = (π ⟨k, hKi hkKi⟩ + π ⟨u, hU hkU⟩) -
            π ⟨k, hKi hkKi⟩ := by rw [hπk]
        _ = π ⟨u, hU hkU⟩ := add_sub_cancel_left _ _
    rw [hsub_eq]
    change πU ⟨u, hkU⟩ ∈ W
    exact LinearMap.mem_range_self πU ⟨u, hkU⟩

  -- A linear functional on `K³` extending a nonzero functional on `W`.
  let eW : W ≃ₗ[K] K :=
    LinearEquiv.ofFinrankEq (R := K) (M := W) (M' := K) (by
      rw [hsW, Module.finrank_self])
  obtain ⟨ℓ, hℓ⟩ := LinearMap.exists_extend (K := K) (p := W) eW.toLinearMap
  let πU : Zpd.A4Paper.borderSpaceK (K := K) q →ₗ[K] (Fin 3 → K) :=
    π.comp (subIncl hU)
  let μU : Zpd.A4Paper.borderSpaceK (K := K) q →ₗ[K] K := ℓ.comp πU
  let e := Zpd.A4Paper.borderEquiv (K := K) q m hqm
  let μ' : Matrix (Fin 7) (Fin m) K →ₗ[K] K := μU.comp e.toLinearMap
  have hμU_ne : μU ≠ 0 := by
    intro hμ0
    have hWbot : W = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro w hw
      let wW : W := ⟨w, hw⟩
      have hℓw : ℓ w = eW wW := by
        have h := LinearMap.congr_fun hℓ wW
        exact h
      -- `μU = 0` makes `ℓ` vanish on `range πU = W`.
      have hℓ0 : ℓ w = 0 := by
        obtain ⟨u, hu⟩ := LinearMap.mem_range.mp hw
        have hval := LinearMap.congr_fun hμ0 u
        change ℓ (πU u) = 0 at hval
        rw [hu] at hval
        exact hval
      have heW0 : eW wW = 0 := by rw [← hℓw, hℓ0]
      have hw0 : wW = 0 := eW.injective (by simpa using heW0)
      exact congrArg Subtype.val hw0
    rw [hWbot, finrank_bot] at hsW
    norm_num at hsW
  have hμ'_ne : μ' ≠ 0 := by
    intro h0
    apply hμU_ne
    apply LinearMap.ext
    intro u
    obtain ⟨M, hM⟩ := e.surjective u
    have hval := LinearMap.congr_fun h0 M
    change μU (e M) = 0 at hval
    rwa [hM] at hval

  -- Coefficients of `μ'` and the corresponding column space `τ`.
  let Lmat : Matrix (Fin 7) (Fin m) K := fun i j => μ' (Matrix.single i j (1 : K))
  let colVec : Fin m → Fin 7 → K := fun j i => Lmat i j
  let τ : Submodule K (Fin 7 → K) := Submodule.span K (Set.range colVec)
  have hτne : τ ≠ ⊥ := by
    intro hbot
    apply hμ'_ne
    apply LinearMap.ext
    intro M
    change μ' M = 0
    rw [Matrix.matrix_eq_sum_single M]
    simp only [map_sum]
    apply Finset.sum_eq_zero
    intro i _
    apply Finset.sum_eq_zero
    intro j _
    have hcol0 : colVec j = 0 := by
      have hmem : colVec j ∈ τ := Submodule.subset_span ⟨j, rfl⟩
      rw [hbot, Submodule.mem_bot] at hmem
      exact hmem
    have hsingle : Matrix.single i j (M i j) =
        (M i j) • Matrix.single i j (1 : K) := by
      rw [Matrix.smul_single, smul_eq_mul, mul_one]
    rw [hsingle, map_smul, smul_eq_mul]
    have hcoef : μ' (Matrix.single i j (1 : K)) = 0 := by
      have := congrFun hcol0 i
      exact this
    rw [hcoef, mul_zero]
  -- For every matrix `inner p v`, `μ'` is a linear combination of the
  -- coordinate forms `p ↦ colVec j ⬝ᵥ p`.
  have hmu_outer : ∀ (p : Fin 7 → K) (v : Fin m → K),
      μ' (ZpdAffineRankA4.outer p v) =
        ∑ j : Fin m, v j * (colVec j ⬝ᵥ p) := by
    intro p v
    have houter_sum : ZpdAffineRankA4.outer p v =
        ∑ i : Fin 7, ∑ j : Fin m,
          (p i * v j) • Matrix.single i j (1 : K) := by
      rw [Matrix.matrix_eq_sum_single (ZpdAffineRankA4.outer p v)]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      rw [ZpdAffineRankA4.outer_apply, Matrix.smul_single, smul_eq_mul, mul_one]
    rw [houter_sum]
    simp only [map_sum, map_smul, smul_eq_mul]
    have hrearr : (∑ i : Fin 7, ∑ j : Fin m,
        (p i * v j) * μ' (Matrix.single i j (1 : K))) =
        ∑ j : Fin m, ∑ i : Fin 7, (p i * v j) * Lmat i j := by
      rw [Finset.sum_comm]
    rw [hrearr]
    apply Finset.sum_congr rfl
    intro j _
    change (∑ i : Fin 7, (p i * v j) * Lmat i j) =
      v j * (∑ i : Fin 7, Lmat i j * p i)
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring

  -- The point `ℓ(x) = eW(x)` on `W` is injective.
  have hℓinj : ∀ w₁ w₂ : Fin 3 → K, w₁ ∈ W → w₂ ∈ W →
      ℓ w₁ = ℓ w₂ → w₁ = w₂ := by
    intro w₁ w₂ h₁ h₂ heq
    have h1' : ℓ w₁ = eW ⟨w₁, h₁⟩ := LinearMap.congr_fun hℓ ⟨w₁, h₁⟩
    have h2' : ℓ w₂ = eW ⟨w₂, h₂⟩ := LinearMap.congr_fun hℓ ⟨w₂, h₂⟩
    have heqW : eW ⟨w₁, h₁⟩ = eW ⟨w₂, h₂⟩ := by rw [← h1', ← h2']; exact heq
    have hsub := eW.injective heqW
    exact congrArg Subtype.val hsub

  -- Matrix space dimension is greater than one (`m ≥ 3`).
  have hdimMat : 1 < Module.finrank K (Matrix (Fin 7) (Fin m) K) := by
    rw [Module.finrank_matrix]
    simp only [Fintype.card_fin, Module.finrank_self, mul_one]
    exact lt_of_lt_of_le (by norm_num : (1 : ℕ) < 7 * 3) (Nat.mul_le_mul_left 7 hm3)
  have hm1 : 1 ≤ m := le_trans (by norm_num : (1 : ℕ) ≤ 3) hm3
  -- An independent companion of `μ'`.
  obtain ⟨ν', hindν'⟩ := exists_independent_companion (K := K) μ' hμ'_ne hdimMat

  -- Apply the pair dichotomy to the slice.
  obtain hdich := hpair T hTcont hcodim2 hTne h0notT τ hτne
  rcases hdich with ⟨A, hAT, hArank⟩ | ⟨A, hAT, hArank, hAcol⟩
  · -- Case rank ≤ 1: complete `A` by a rank-one border matrix.
    have hA_Ki : A ∈ Ki := hTcont A hAT
    obtain ⟨hA_Ki', hwW⟩ := (hTmem A).mp hAT
    let wB : Fin 3 → K := b - π ⟨A, hKi hA_Ki⟩
    have hwB_W : wB ∈ W := hwW
    let c : K := eW ⟨wB, hwB_W⟩
    have hℓwB : ℓ wB = c := by
      have h := LinearMap.congr_fun hℓ ⟨wB, hwB_W⟩
      exact h
    obtain ⟨u, v, hu, hv, hμuv, hνuv⟩ :=
      Zpd.A4Paper.rank_one_fibre_outer (K := K) (m := m) hm1 μ' ν' hindν' c 0
    let B : Zpd.A4Paper.borderSpaceK (K := K) q :=
      e (ZpdAffineRankA4.outer u v)
    have hBrank : Matrix.rank (B : Mat77 K) = 1 := by
      change Matrix.rank (Zpd.A4Paper.borderExtend (K := K) q m hqm
        (ZpdAffineRankA4.outer u v)) = 1
      exact Zpd.A4Paper.rank_borderExtend_outer q m hqm u v hu hv
    have hμB : μU B = c := by
      change μ' (ZpdAffineRankA4.outer u v) = c
      exact hμuv
    have hπUB : πU B = wB := by
      have hmem1 : πU B ∈ W := LinearMap.mem_range_self πU B
      have heq : ℓ (πU B) = ℓ wB := by
        calc ℓ (πU B) = μU B := rfl
          _ = c := hμB
          _ = ℓ wB := hℓwB.symm
      exact hℓinj (πU B) wB hmem1 hwB_W heq
    have hMfibre : (A + (B : Mat77 K)) ∈ FiberSet V 3 π b := by
      refine ⟨V.add_mem (hKi hA_Ki) (hU B.2), ?_⟩
      have hsumV : (⟨A + (B : Mat77 K), V.add_mem (hKi hA_Ki) (hU B.2)⟩ : V) =
          ⟨A, hKi hA_Ki⟩ + ⟨(B : Mat77 K), hU B.2⟩ := by
        apply Subtype.ext
        rfl
      change π ⟨A + (B : Mat77 K), V.add_mem (hKi hA_Ki) (hU B.2)⟩ = b
      rw [hsumV, map_add]
      have hπB : π ⟨(B : Mat77 K), hU B.2⟩ = wB := hπUB
      rw [hπB]
      change π ⟨A, hKi hA_Ki⟩ + (b - π ⟨A, hKi hA_Ki⟩) = b
      abel
    have hrankM : Matrix.rank (A + (B : Mat77 K)) ≤ 2 := by
      have h := ZpdAffineRankA4.rank_add_le A (B : Mat77 K)
      have hsumle : Matrix.rank A + Matrix.rank (B : Mat77 K) ≤ 1 + 1 :=
        Nat.add_le_add hArank (le_of_eq hBrank)
      calc Matrix.rank (A + (B : Mat77 K)) ≤ Matrix.rank A + Matrix.rank (B : Mat77 K) := h
        _ ≤ 1 + 1 := hsumle
        _ = 2 := by norm_num
    exact (by norm_num : ¬ (3 : ℕ) ≤ 2) (le_trans (havoid _ hMfibre) hrankM)
  · -- Case rank 2 with column plane not in `τ^⊥`.
    have hA_Ki : A ∈ Ki := hTcont A hAT
    obtain ⟨hA_Ki', hwW⟩ := (hTmem A).mp hAT
    let wB : Fin 3 → K := b - π ⟨A, hKi hA_Ki⟩
    have hwB_W : wB ∈ W := hwW
    let c : K := eW ⟨wB, hwB_W⟩
    have hℓwB : ℓ wB = c := by
      have h := LinearMap.congr_fun hℓ ⟨wB, hwB_W⟩
      exact h
    -- `P` is the column plane of `A`.
    let P : Submodule K (Fin 7 → K) := LinearMap.range A.mulVecLin
    have hPnot : ¬ P ≤ vecPerp τ := hAcol
    have hexcol : ∃ p : Fin 7 → K, p ∈ P ∧
        ∃ j : Fin m, colVec j ⬝ᵥ p ≠ 0 := by
      by_contra hno
      apply hPnot
      intro p hp
      by_contra hpnot
      apply hno
      refine ⟨p, hp, ?_⟩
      exact exists_dot_ne_zero_of_not_mem_vecPerp colVec p hpnot
    obtain ⟨p, hpP, j, hjdot⟩ := hexcol
    -- If the prescribed scalar is zero, `A` itself is a fibre point.
    by_cases hc : c = 0
    · have hwB0 : wB = 0 := by
        apply hℓinj wB 0 hwB_W (Submodule.zero_mem _)
        rw [hℓwB, hc, map_zero]
      have hπAeq : π ⟨A, hKi hA_Ki⟩ = b := by
        have hsub : b - π ⟨A, hKi hA_Ki⟩ = 0 := hwB0
        exact (sub_eq_zero.mp hsub).symm
      have hMfibre : A ∈ FiberSet V 3 π b :=
        ⟨hKi hA_Ki, hπAeq⟩
      exact (by norm_num : ¬ (3 : ℕ) ≤ 2)
        (le_trans (havoid A hMfibre) (le_of_eq hArank))
    · -- The scalar is nonzero: build a column-rank-one border matrix in `P`.
      have hp0 : p ≠ 0 := by
        intro hp
        apply hjdot
        rw [hp]
        exact dotProduct_zero _
      let ak : K := colVec j ⬝ᵥ p
      let v : Fin m → K := (c / ak) • Pi.single j (1 : K)
      have hvj : v j = c / ak := by
        change ((c / ak) • Pi.single j (1 : K)) j = c / ak
        rw [Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
      have hv0 : v ≠ 0 := by
        intro hv
        have hjval := congrFun hv j
        rw [hvj] at hjval
        exact div_ne_zero hc hjdot hjval
      have hμv : μ' (ZpdAffineRankA4.outer p v) = c := by
        rw [hmu_outer]
        have hsum : (∑ k : Fin m, v k * (colVec k ⬝ᵥ p)) =
            v j * (colVec j ⬝ᵥ p) := by
          apply Finset.sum_eq_single j
          · intro k _ hkj
            have hvk : v k = 0 := by
              change ((c / ak) • Pi.single j (1 : K)) k = 0
              rw [Pi.smul_apply, Pi.single_eq_of_ne hkj, smul_eq_mul, mul_zero]
            rw [hvk, zero_mul]
          · intro hnot
            exact absurd (Finset.mem_univ j) hnot
        rw [hsum, hvj]
        change c / ak * ak = c
        exact div_mul_cancel₀ c hjdot
      let B : Zpd.A4Paper.borderSpaceK (K := K) q :=
        e (ZpdAffineRankA4.outer p v)
      have hBrank : Matrix.rank (B : Mat77 K) = 1 := by
        change Matrix.rank (Zpd.A4Paper.borderExtend (K := K) q m hqm
          (ZpdAffineRankA4.outer p v)) = 1
        exact Zpd.A4Paper.rank_borderExtend_outer q m hqm p v hp0 hv0
      have hμB : μU B = c := by
        change μ' (ZpdAffineRankA4.outer p v) = c
        exact hμv
      have hπUB : πU B = wB := by
        have hmem1 : πU B ∈ W := LinearMap.mem_range_self πU B
        have heq : ℓ (πU B) = ℓ wB := by
          calc ℓ (πU B) = μU B := rfl
            _ = c := hμB
            _ = ℓ wB := hℓwB.symm
        exact hℓinj (πU B) wB hmem1 hwB_W heq
      -- Every column of `B` is a scalar multiple of `p ∈ P`.
      have hBcols : ∀ jj : Fin 7, (B : Mat77 K).col jj ∈ P := by
        intro jj
        by_cases hjq : (jj : ℕ) < q
        · have hzero : (B : Mat77 K).col jj = 0 := by
            funext i
            change Zpd.A4Paper.borderExtend (K := K) q m hqm
              (ZpdAffineRankA4.outer p v) i jj = 0
            rw [Zpd.A4Paper.borderExtend_apply]
            rw [dite_eq_right (not_le.mpr hjq)]
          rw [hzero]
          exact Submodule.zero_mem P
        · have hle : q ≤ (jj : ℕ) := le_of_not_gt hjq
          have hlt : (jj : ℕ) - q < m := by
            rw [Nat.sub_lt_iff_lt_add hle]
            calc (jj : ℕ) < 7 := jj.isLt
              _ = q + m := hqm.symm
              _ = m + q := Nat.add_comm q m
          let k : Fin m := ⟨(jj : ℕ) - q, hlt⟩
          have hcol_eq : (B : Mat77 K).col jj = v k • p := by
            funext i
            change Zpd.A4Paper.borderExtend (K := K) q m hqm
              (ZpdAffineRankA4.outer p v) i jj = (v k • p) i
            rw [Zpd.A4Paper.borderExtend_apply]
            rw [dite_eq_left hle]
            change p i * v k = v k * p i
            ring
          rw [hcol_eq]
          exact Submodule.smul_mem P (v k) hpP
      -- Hence `A + B` has all columns in `P`, so rank at most two.
      have hMcols : ∀ x : Fin 7 → K, (A + (B : Mat77 K)).mulVec x ∈ P := by
        intro x
        have hsum : (A + (B : Mat77 K)).mulVec x =
            A.mulVec x + (B : Mat77 K).mulVec x := by
          rw [Matrix.add_mulVec]
        rw [hsum]
        refine Submodule.add_mem P ?_ ?_
        · exact LinearMap.mem_range.mpr ⟨x, rfl⟩
        · have hBsum : (B : Mat77 K).mulVec x =
              ∑ jj : Fin 7, x jj • (B : Mat77 K).col jj := by
            ext i
            simp only [Matrix.mulVec, dotProduct, Finset.sum_apply,
              Matrix.smul_apply, Matrix.col_apply, smul_eq_mul]
            apply Finset.sum_congr rfl
            intro jj _
            rw [Pi.smul_apply, Matrix.col_apply, smul_eq_mul]
            ring
          rw [hBsum]
          exact Submodule.sum_mem P fun jj _ => Submodule.smul_mem P (x jj) (hBcols jj)
      have hrangeAB : LinearMap.range (A + (B : Mat77 K)).mulVecLin ≤ P := by
        rintro y ⟨x, rfl⟩
        exact hMcols x
      have hrankAB : Matrix.rank (A + (B : Mat77 K)) ≤ 2 := by
        rw [← Matrix.finrank_range_mulVecLin (A + (B : Mat77 K))]
        calc Module.finrank K (LinearMap.range (A + (B : Mat77 K)).mulVecLin)
            ≤ Module.finrank K P := Submodule.finrank_mono hrangeAB
          _ = Matrix.rank A := Matrix.finrank_range_mulVecLin A
          _ = 2 := hArank
      have hMfibre : (A + (B : Mat77 K)) ∈ FiberSet V 3 π b := by
        refine ⟨V.add_mem (hKi hA_Ki) (hU B.2), ?_⟩
        have hsumV : (⟨A + (B : Mat77 K), V.add_mem (hKi hA_Ki) (hU B.2)⟩ : V) =
            ⟨A, hKi hA_Ki⟩ + ⟨(B : Mat77 K), hU B.2⟩ := by
          apply Subtype.ext
          rfl
        change π ⟨A + (B : Mat77 K), V.add_mem (hKi hA_Ki) (hU B.2)⟩ = b
        rw [hsumV, map_add]
        have hπB : π ⟨(B : Mat77 K), hU B.2⟩ = wB := hπUB
        rw [hπB]
        change π ⟨A, hKi hA_Ki⟩ + (b - π ⟨A, hKi hA_Ki⟩) = b
        abel
      exact (by norm_num : ¬ (3 : ℕ) ≤ 2) (le_trans (havoid _ hMfibre) hrankAB)


/-! ## The faithful conditional theorem `thm:no-s1` -/

/-- Theorem `thm:no-s1` for both kernel blocks, conditional on the pair
dichotomy `thm:pair-dichotomy`. -/
theorem paper_thm_no_s1_of_pair_dichotomy
    (hpair : Statement_pair_dichotomy (K := K)) :
    Statement_thm_no_s1 (K := K) := by
  have hslice := paper_lem_slice_reduction (K := K)
  -- `K_3` case: `q = 4`, `m = 3`.
  have hblock_eq_paper3 : Module.finrank K (block3 (K := K)) =
      Module.finrank K (paperK3 (K := K)) := by
    rw [block3, paperK3]
    change Module.finrank K (Zpd.A4Lower.K3Block K) =
      Module.finrank K (ZpdAffineA3.kerK3 (K := K))
    rw [Zpd.A4Lower.finrank_K3Block K, ZpdAffineA3.finrank_kerK3]
  have hpair3 : ∀ T : AffineSubspace K (Mat77 K),
      AffContained T (block3 (K := K)) → AffCodim (block3 (K := K)) T = 2 →
      (↑T : Set (Mat77 K)).Nonempty →
      (0 : Mat77 K) ∉ (T : Set (Mat77 K)) →
      ∀ τ : Submodule K (Fin 7 → K), τ ≠ ⊥ →
        (∃ A ∈ T, Matrix.rank A ≤ 1) ∨
          (∃ A ∈ T, Matrix.rank A = 2 ∧ ColPlaneNotInPerp A τ) := by
    intro T h1 h2 h3 h4 τ hτ
    exact pairDichotomy_pullback (K := K) (q := 4) (by norm_num)
      (paperK := paperK3 (K := K)) (blockK := block3 (K := K))
      hpair.1
      (fun N hN => Zpd.A4Paper.embed4_mem_block3 (K := K) hN)
      (fun M hM => Zpd.A4Paper.trim4_mem_K3 (K := K) hM)
      (fun M hM => Zpd.A4Paper.firstColsEmbed_trim4 (K := K) hM)
      hblock_eq_paper3 T h1 h2 h3 h4 τ hτ
  have hU3 : Zpd.A4Paper.borderSpaceK (K := K) 4 ≤ paperVK3 (K := K) :=
    border3_le_VK3
  have hsup3 : paperVK3 (K := K) =
      block3 (K := K) ⊔ Zpd.A4Paper.borderSpaceK (K := K) 4 :=
    VK3_eq_block3_sup_border3
  have hslice3 : SliceReductionStatement (paperVK3 (K := K))
      (Zpd.A4Paper.borderSpaceK (K := K) 4) (block3 (K := K)) hU3 block3_le_VK3 :=
    hslice.1
  have hno3 := noAvoidingCodimThreeS_one_of (K := K) (q := 4) (m := 3)
    (by norm_num) (by norm_num) hU3 block3_le_VK3 hsup3 hslice3 hpair3
  -- `K_4` case: `q = 3`, `m = 4`.
  have hblock_eq_paper4 : Module.finrank K (block4 (K := K)) =
      Module.finrank K (paperK4 (K := K)) := by
    rw [block4, paperK4]
    change Module.finrank K (Zpd.A4Lower.K4Block K) =
      Module.finrank K (ZpdAffineRankA4.K4 (K := K))
    rw [Zpd.A4Lower.finrank_K4Block K, ZpdAffineRankA4.finrank_K4]
  have hpair4 : ∀ T : AffineSubspace K (Mat77 K),
      AffContained T (block4 (K := K)) → AffCodim (block4 (K := K)) T = 2 →
      (↑T : Set (Mat77 K)).Nonempty →
      (0 : Mat77 K) ∉ (T : Set (Mat77 K)) →
      ∀ τ : Submodule K (Fin 7 → K), τ ≠ ⊥ →
        (∃ A ∈ T, Matrix.rank A ≤ 1) ∨
          (∃ A ∈ T, Matrix.rank A = 2 ∧ ColPlaneNotInPerp A τ) := by
    intro T h1 h2 h3 h4 τ hτ
    exact pairDichotomy_pullback (K := K) (q := 3) (by norm_num)
      (paperK := paperK4 (K := K)) (blockK := block4 (K := K))
      hpair.2
      (fun N hN => Zpd.A4Paper.embed3_mem_block4 (K := K) hN)
      (fun M hM => Zpd.A4Paper.trim3_mem_K4 (K := K) hM)
      (fun M hM => Zpd.A4Paper.firstColsEmbed_trim3 (K := K) hM)
      hblock_eq_paper4 T h1 h2 h3 h4 τ hτ
  have hU4 : Zpd.A4Paper.borderSpaceK (K := K) 3 ≤ paperVK4 (K := K) :=
    border4_le_VK4
  have hsup4 : paperVK4 (K := K) =
      block4 (K := K) ⊔ Zpd.A4Paper.borderSpaceK (K := K) 3 :=
    VK4_eq_block4_sup_border4
  have hslice4 : SliceReductionStatement (paperVK4 (K := K))
      (Zpd.A4Paper.borderSpaceK (K := K) 3) (block4 (K := K)) hU4 block4_le_VK4 :=
    hslice.2
  have hno4 := noAvoidingCodimThreeS_one_of (K := K) (q := 3) (m := 4)
    (by norm_num) (by norm_num) hU4 block4_le_VK4 hsup4 hslice4 hpair4
  exact ⟨hno3, hno4⟩

end ZpdPaperAudit

