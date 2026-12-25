import Research.Zpd.AffineRankA4Integrate
import Research.Zpd.AffineRankA4Statements

/-!
# Proposition `prop:no-s2` for the A4 paper

This module formalizes Proposition `prop:no-s2` of
`papers/zpd-affine-rank-a4.tex`: for each of the two kernel blocks `K_3` and
`K_4`, there is no codimension-three affine subspace of the full kernel
`V_{K_i}` avoiding rank at most two for which the projection on the border
space has image of dimension `s = 2`.

The proof has two conceptual steps, both made explicit below:

1. **Border rank-one fibre.**  A border space `U` is linearly isomorphic to a
   matrix space `M_{7×m}` and the isomorphism sends an outer product to an
   outer product.  Hence the rank-one fibre lemma for `M_{7×m}` gives, for
   any two independent linear forms on `U`, a rank-one matrix in `U` with any
   prescribed pair of values.
2. **Block rank-one span.**  Every element of the block `K_i` is embedded in
   `M_7(K)` with zeros in the border columns; the embedded rank-one bases
   from `lem:rank-one-bases` therefore span the block inside `M_7(K)`.  A
   nonzero linear functional on the block is nonzero on some rank-one
   element, which supplies the affine hyperplane point needed to contradict
   avoidance.

All arguments are characteristic-free and over an arbitrary field.
-/

open Matrix ZpdAffineRank
open scoped BigOperators Matrix

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Zpd.A4Paper

universe u

variable {K : Type u} [Field K]

/-- Convenient local notation for the ambient `7 × 7` matrix algebra. -/
abbrev Mat77K (K : Type*) := Matrix (Fin 7) (Fin 7) K

/-! ## Step 1: rank-one fibre with an explicit outer-product witness -/

/-- Strengthening of `lem:rank-one-fibre`: two independent linear forms on
`M_{7×m}(K)` (`m ≥ 1`) attain any prescribed pair `(c₁,c₂)` on an explicit
rank-one outer product `u vᵀ` with both factors nonzero.

This is the form needed for the border-space argument, because extending a
matrix by zero border columns preserves the outer-product presentation and
therefore makes rank one immediate. -/
theorem rank_one_fibre_outer {m : ℕ} (hm : 1 ≤ m)
    (l1 l2 : Matrix (Fin 7) (Fin m) K →ₗ[K] K)
    (hind : ∀ a b : K, a • l1 + b • l2 = 0 → a = 0 ∧ b = 0)
    (c1 c2 : K) :
    ∃ (u : Fin 7 → K) (v : Fin m → K),
      u ≠ 0 ∧ v ≠ 0 ∧
        l1 (ZpdAffineRankA4.outer u v) = c1 ∧
        l2 (ZpdAffineRankA4.outer u v) = c2 := by
  -- Package `l₁` and `l₂` as linear maps on the coefficient space `K^m`.
  let T1 := precomp m l1
  let T2 := precomp m l2
  -- Independence of the forms is exactly independence of these two maps.
  have hindT : ∀ a b : K, a • T1 + b • T2 = 0 → a = 0 ∧ b = 0 :=
    precomp_indep l1 l2 hind
  -- The pairing lemma produces a nonzero vector `v` and a nonzero dual vector
  -- `u` whose pairings with `T₁ v` and `T₂ v` are the requested constants.
  obtain ⟨v, u, hv, hu, h1, h2⟩ := pairing_surj hm T1 T2 hindT c1 c2
  refine ⟨u, v, hu, hv, ?_, ?_⟩
  -- Evaluating `lᵢ` on `u vᵀ` is exactly the corresponding dot product.
  · rw [l_outer_eq_dot l1 u v]
    exact h1
  · rw [l_outer_eq_dot l2 u v]
    exact h2


/-! ## Step 2: the border subspace as `M_{7×m}` with rank-one preservation -/

/-- The generic border subspace with the first `q` columns zero. -/
def borderSpaceK (q : ℕ) : Submodule K (Matrix (Fin 7) (Fin 7) K) where
  carrier := {M | ∀ (i j : Fin 7), (j : ℕ) < q → M i j = 0}
  add_mem' := by
    intro A B hA hB i j hj
    simp [hA i j hj, hB i j hj]
  zero_mem' := by
    intro i j hj
    simp
  smul_mem' := by
    intro c A hA i j hj
    simp [hA i j hj]

@[simp] lemma mem_borderSpaceK {q : ℕ} {M : Matrix (Fin 7) (Fin 7) K} :
    M ∈ borderSpaceK (K := K) q ↔ ∀ (i j : Fin 7), (j : ℕ) < q → M i j = 0 := Iff.rfl

/-- The border subspace of `K₄` is the generic border with `q = 3`. -/
lemma borderSpaceK_three : borderSpaceK (K := K) 3 = ZpdPaperAudit.border4 (K := K) := by
  ext M
  rfl

/-- The border subspace of `K₃` is the generic border with `q = 4`. -/
lemma borderSpaceK_four : borderSpaceK (K := K) 4 = ZpdPaperAudit.border3 (K := K) := by
  ext M
  rfl

/-- Extend a `7 × m` matrix by `q` zero columns on the left, assuming
`q + m = 7`. -/
noncomputable def borderExtend (q m : ℕ) (hqm : q + m = 7) :
    Matrix (Fin 7) (Fin m) K →ₗ[K] Matrix (Fin 7) (Fin 7) K where
  toFun M := Matrix.of fun i j =>
    if h : q ≤ (j : ℕ) then M i ⟨(j : ℕ) - q, by omega⟩ else 0
  map_add' M N := by
    funext i j
    simp only [Matrix.of_apply, Matrix.add_apply]
    split_ifs <;> simp
  map_smul' c M := by
    funext i j
    simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
    split_ifs <;> simp

@[simp] lemma borderExtend_apply (q m : ℕ) (hqm : q + m = 7)
    (M : Matrix (Fin 7) (Fin m) K) (i j : Fin 7) :
    borderExtend (K := K) q m hqm M i j =
      if h : q ≤ (j : ℕ) then M i ⟨(j : ℕ) - q, by omega⟩ else 0 := rfl

/-- Read a `7 × m` matrix from the last `m` columns of a `7 × 7` matrix. -/
noncomputable def borderTrim (q m : ℕ) (hqm : q + m = 7) :
    Matrix (Fin 7) (Fin 7) K →ₗ[K] Matrix (Fin 7) (Fin m) K where
  toFun M := Matrix.of fun i j => M i ⟨q + (j : ℕ), by omega⟩
  map_add' M N := by
    funext i j
    simp [Matrix.add_apply]
  map_smul' c M := by
    funext i j
    simp [Matrix.smul_apply, smul_eq_mul]

@[simp] lemma borderTrim_apply (q m : ℕ) (hqm : q + m = 7)
    (M : Matrix (Fin 7) (Fin 7) K) (i : Fin 7) (j : Fin m) :
    borderTrim (K := K) q m hqm M i j = M i ⟨q + (j : ℕ), by omega⟩ := rfl

lemma borderExtend_mem_borderSpaceK (q m : ℕ) (hqm : q + m = 7)
    (M : Matrix (Fin 7) (Fin m) K) :
    borderExtend (K := K) q m hqm M ∈ borderSpaceK (K := K) q := by
  intro i j hj
  rw [borderExtend_apply]
  rw [dif_neg (not_le.mpr hj)]

lemma borderExtend_trim (q m : ℕ) (hqm : q + m = 7) (M : Matrix (Fin 7) (Fin 7) K)
    (hM : M ∈ borderSpaceK (K := K) q) :
    borderExtend (K := K) q m hqm (borderTrim (K := K) q m hqm M) = M := by
  funext i j
  simp only [borderExtend_apply, borderTrim_apply, Matrix.of_apply]
  by_cases hj : q ≤ (j : ℕ)
  · rw [dif_pos hj]
    congr 1
    apply Fin.ext
    simp
    omega
  · have hlt : (j : ℕ) < q := lt_of_not_ge hj
    rw [dif_neg hj]
    exact (hM i j hlt).symm

lemma borderTrim_extend (q m : ℕ) (hqm : q + m = 7)
    (M : Matrix (Fin 7) (Fin m) K) :
    borderTrim (K := K) q m hqm (borderExtend (K := K) q m hqm M) = M := by
  funext i j
  have hqj : q ≤ q + (j : ℕ) := by omega
  simp only [borderTrim_apply, borderExtend_apply, Matrix.of_apply]
  rw [dif_pos hqj]
  congr 1
  apply Fin.ext
  simp

/-- The last `m` columns give a linear equivalence between the border space
`borderSpaceK q` and `M_{7×m}(K)`. -/
noncomputable def borderEquiv (q m : ℕ) (hqm : q + m = 7) :
    Matrix (Fin 7) (Fin m) K ≃ₗ[K] borderSpaceK (K := K) q where
  toFun M := ⟨borderExtend (K := K) q m hqm M,
    borderExtend_mem_borderSpaceK q m hqm M⟩
  invFun M := borderTrim (K := K) q m hqm M
  map_add' M N := by
    apply Subtype.ext
    funext i j
    simp only [borderExtend_apply, Matrix.of_apply, Matrix.add_apply]
    by_cases h : q ≤ (j : ℕ) <;> simp [h]
  map_smul' c M := by
    apply Subtype.ext
    funext i j
    simp only [borderExtend_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
    by_cases h : q ≤ (j : ℕ) <;> simp [h]
  left_inv M := by
    apply borderTrim_extend
  right_inv M := by
    ext i j
    exact congr_fun (congr_fun (borderExtend_trim q m hqm (M : Matrix (Fin 7) (Fin 7) K) M.2) i) j

/-- Extending an outer product by zero columns gives the outer product with
zero-padded right factor. -/
lemma borderExtend_outer (q m : ℕ) (hqm : q + m = 7)
    (u : Fin 7 → K) (v : Fin m → K) :
    borderExtend (K := K) q m hqm (ZpdAffineRankA4.outer u v) =
      ZpdAffineRankA4.outer u
        (fun j : Fin 7 => if h : q ≤ (j : ℕ) then v ⟨(j : ℕ) - q, by omega⟩ else 0) := by
  funext i j
  simp only [borderExtend_apply, ZpdAffineRankA4.outer_apply, Matrix.of_apply]
  by_cases h : q ≤ (j : ℕ) <;> simp [h, ZpdAffineRankA4.outer_apply]

/-- Extending a nonzero outer product by zero columns preserves rank one. -/
lemma rank_borderExtend_outer (q m : ℕ) (hqm : q + m = 7)
    (u : Fin 7 → K) (v : Fin m → K) (hu : u ≠ 0) (hv : v ≠ 0) :
    Matrix.rank (borderExtend (K := K) q m hqm (ZpdAffineRankA4.outer u v)) = 1 := by
  rw [borderExtend_outer]
  apply ZpdAffineRankA4.rank_outer_eq_one u _ hu
  -- The zero-padded right factor is nonzero because `m ≥ 1` follows from
  -- `q + m = 7` and `q ≤ 7`.
  intro hp
  obtain ⟨j, hj⟩ : ∃ j : Fin m, v j ≠ 0 := Function.ne_iff.mp hv
  have hqj : q ≤ q + (j : ℕ) := by omega
  have hval := congrFun hp ⟨q + (j : ℕ), by omega⟩
  simp [hqj] at hval
  exact hj hval

/-- A submodule `U ≤ M_7(K)` has the *rank-one fibre property* if every pair
of independent linear forms on `U` is jointly surjective on rank-one elements
of `U`. -/
def HasRankOneFibre (U : Submodule K (Matrix (Fin 7) (Fin 7) K)) : Prop :=
  ∀ (l1 l2 : U →ₗ[K] K),
    (∀ a b : K, a • l1 + b • l2 = 0 → a = 0 ∧ b = 0) →
    ∀ c1 c2 : K, ∃ B : U,
      Matrix.rank (B : Matrix (Fin 7) (Fin 7) K) = 1 ∧ l1 B = c1 ∧ l2 B = c2

/-- The border space has the rank-one fibre property. -/
lemma border_hasRankOneFibre (q m : ℕ) (hqm : q + m = 7) (hm : 1 ≤ m) :
    HasRankOneFibre (K := K) (borderSpaceK (K := K) q) := by
  intro l1 l2 hind c1 c2
  -- Pull the two linear forms back along `borderEquiv`.
  let e := borderEquiv (K := K) q m hqm
  let l1' : Matrix (Fin 7) (Fin m) K →ₗ[K] K := l1.comp e.toLinearMap
  let l2' : Matrix (Fin 7) (Fin m) K →ₗ[K] K := l2.comp e.toLinearMap
  -- Independence is preserved because `e` is surjective.
  have hind' : ∀ a b : K, a • l1' + b • l2' = 0 → a = 0 ∧ b = 0 := by
    intro a b hab
    apply hind a b
    apply LinearMap.ext
    intro B
    obtain ⟨M, rfl⟩ := e.surjective B
    have hval := LinearMap.congr_fun hab M
    simpa [l1', l2'] using hval
  -- Apply the rank-one fibre lemma on `M_{7×m}` in outer-product form.
  obtain ⟨u, v, hu, hv, h1, h2⟩ :=
    rank_one_fibre_outer hm l1' l2' hind' c1 c2
  let B : borderSpaceK (K := K) q := e (ZpdAffineRankA4.outer u v)
  refine ⟨B, ?_, ?_, ?_⟩
  · -- `e` sends an outer product to the zero-padded outer product, so rank is 1.
    change Matrix.rank (borderExtend (K := K) q m hqm
      (ZpdAffineRankA4.outer u v)) = 1
    exact rank_borderExtend_outer q m hqm u v hu hv
  · change l1 (e (ZpdAffineRankA4.outer u v)) = c1
    exact h1
  · change l2 (e (ZpdAffineRankA4.outer u v)) = c2
    exact h2


/-! ## Step 3: an abstract codimension-three `s = 2` elimination lemma -/

/-- A linear functional on `K³` vanishing exactly on a codimension-one
subspace `W`, and not vanishing on a point `b ∉ W`. -/
lemma exists_functional_ker_eq {W : Submodule K (Fin 3 → K)}
    (hW : Module.finrank K W = 2) {b : Fin 3 → K} (hb : b ∉ W) :
    ∃ f : (Fin 3 → K) →ₗ[K] K, f b ≠ 0 ∧ f.ker = W := by
  -- Mathlib supplies a functional vanishing on `W` and nonzero on `b`.
  obtain ⟨f, hfb, hWle⟩ := Submodule.exists_le_ker_of_notMem (K := K) hb
  refine ⟨f, hfb, ?_⟩
  -- The functional is surjective because it takes a nonzero value.
  have hsurj : Function.Surjective f := by
    intro c
    by_cases hc : c = 0
    · exact ⟨0, by simp [hc]⟩
    · refine ⟨(c * (f b)⁻¹) • b, ?_⟩
      simp [map_smul, hc, hfb]
  -- Rank-nullity: `f.range = ⊤` has dimension 1, the source has dimension 3.
  have hker : Module.finrank K f.ker = 2 := by
    have h := LinearMap.finrank_range_add_finrank_ker (K := K) f
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self,
      Module.finrank_fin_fun] at h
    omega
  -- `W ≤ ker f` and both spaces have dimension 2, hence `W = ker f`.
  exact (Submodule.eq_of_le_of_finrank_eq hWle (by rw [hW, hker])).symm

/-- Abstract `s = 2` elimination.  If `V = B ⊔ U`, if `B` is spanned by its
rank-one elements, and if `U` has the rank-one fibre property, then no
codimension-three avoiding fibre of `V` has `dim π(U) = 2`.

The proof is written out step by step because it is the engine behind both
concrete cases `K_3` and `K_4` of Proposition `prop:no-s2`. -/
theorem noAvoidingCodimThreeS_of_rankOne
    {V U B : Submodule K (Matrix (Fin 7) (Fin 7) K)}
    (hUle : U ≤ V) (hBle : B ≤ V)
    (hsup : V = B ⊔ U)
    (hBspan : B = Submodule.span K {M | M ∈ B ∧ Matrix.rank M = 1})
    (hUfibre : HasRankOneFibre (K := K) U) :
    ZpdPaperAudit.NoAvoidingCodimThreeS (K := K) V U hUle 2 := by
  classical
  intro hfibre
  obtain ⟨π, b, hπsurj, havoid, hs⟩ := hfibre
  -- Notation: `W` is the image of the border space `U` under `π`.
  let πU : U →ₗ[K] (Fin 3 → K) := π.comp (ZpdPaperAudit.subIncl hUle)
  let W : Submodule K (Fin 3 → K) := LinearMap.range πU
  let s : ℕ := Module.finrank K W
  have hWs : s = 2 := by simpa [s, W, πU] using hs
  have hWdim : Module.finrank K W = 2 := hWs

  -- A chosen basis of the two-dimensional image `W` of the border space.
  let basW := Module.finBasisOfFinrankEq K W hWdim
  -- The codomain-restricted border map `U → W`.
  let πW : U →ₗ[K] W :=
    LinearMap.codRestrict W πU (fun u => LinearMap.mem_range_self πU u)

  -- The two coordinate forms of `πW` with respect to `basW`.
  let l0 : U →ₗ[K] K := (basW.coord (0 : Fin 2)).comp πW
  let l1 : U →ₗ[K] K := (basW.coord (1 : Fin 2)).comp πW

  -- The two coordinate forms are independent: evaluate them on preimages of
  -- the two basis vectors of `W`.
  have hl_ind : ∀ a c : K, a • l0 + c • l1 = 0 → a = 0 ∧ c = 0 := by
    intro a c hac
    have hmem0 : (basW 0 : Fin 3 → K) ∈ LinearMap.range πU := by
      change (basW 0 : Fin 3 → K) ∈ W
      exact (basW 0).2
    have hmem1 : (basW 1 : Fin 3 → K) ∈ LinearMap.range πU := by
      change (basW 1 : Fin 3 → K) ∈ W
      exact (basW 1).2
    obtain ⟨u0, hu0⟩ := LinearMap.mem_range.mp hmem0
    obtain ⟨u1, hu1⟩ := LinearMap.mem_range.mp hmem1
    have hu0W : πW u0 = basW 0 := by apply Subtype.ext; simpa [πW] using hu0
    have hu1W : πW u1 = basW 1 := by apply Subtype.ext; simpa [πW] using hu1
    constructor
    · have hval := LinearMap.congr_fun hac u0
      simp [l0, l1, hu0W, basW.repr_self] at hval
      exact hval
    · have hval := LinearMap.congr_fun hac u1
      simp [l0, l1, hu1W, basW.repr_self] at hval
      exact hval

  -- First contradiction: show `b ∉ W`.  If `b ∈ W`, the rank-one fibre
  -- property of `U` produces a rank-one point of the fibre, contradicting
  -- avoidance.
  have hbW : b ∉ W := by
    intro hbWmem
    -- Coordinates of `b` in the basis `basW`.
    let bw : W := ⟨b, hbWmem⟩
    let c0 : K := (basW.repr bw) 0
    let c1 : K := (basW.repr bw) 1
    obtain ⟨B, hBrank, hB0, hB1⟩ := hUfibre l0 l1 hl_ind c0 c1
    -- Show `πU B = b` by comparing basis coordinates in `W`.
    have hπWB : πW B = bw := by
      apply basW.ext_elem
      intro j
      fin_cases j
      · simpa [l0, c0] using hB0
      · simpa [l1, c1] using hB1
    have hπUB : πU B = b := by
      have := congrArg (fun x : W => (x : Fin 3 → K)) hπWB
      simpa [πW, bw] using this
    -- `B` is a rank-one member of the fibre `FiberSet V 3 π b`.
    have hBfibre : (B : Matrix (Fin 7) (Fin 7) K) ∈
        ZpdPaperAudit.FiberSet V 3 π b := by
      refine ⟨hUle B.2, ?_⟩
      simpa [πU, ZpdPaperAudit.subIncl] using hπUB
    have hle := havoid _ hBfibre
    omega

  -- Choose a linear functional `f` with kernel `W` and `f b ≠ 0`.
  obtain ⟨f, hfb, hfker⟩ := exists_functional_ker_eq hWdim hbW

  -- Define the quotient coordinate functional on the block `B`.
  let φB : B →ₗ[K] K :=
    (f.comp π).comp (ZpdPaperAudit.subIncl hBle)

  -- `φB` cannot be zero: otherwise `f` would vanish on all of `V`, hence on
  -- all of `K³` (as `π` is onto), contradicting `f b ≠ 0`.
  have hφB_ne : φB ≠ 0 := by
    intro hzero
    -- First show `f (π x) = 0` for every `x ∈ V`.
    have hfV : ∀ x : V, f (π x) = 0 := by
      intro x
      -- Decompose `x ∈ V` using `V = B ⊔ U`.
      have hxsup : (x : Mat77K K) ∈ B ⊔ U := by
        rw [← hsup]
        exact x.2
      obtain ⟨bB, hbB, uU, huU, hbu⟩ := Submodule.mem_sup.mp hxsup
      let bV : V := ⟨bB, hBle hbB⟩
      let uV : V := ⟨uU, hUle huU⟩
      have hx_eq : bV + uV = x := by
        apply Subtype.ext
        exact hbu
      have hb_zero : f (π bV) = 0 := by
        have h : φB (⟨bB, hbB⟩ : B) = 0 := by
          rw [hzero]
          rfl
        simpa [bV, φB, ZpdPaperAudit.subIncl] using h
      have hu_zero : f (π uV) = 0 := by
        have hmem : π uV ∈ f.ker := by
          rw [hfker]
          change πU ⟨uU, huU⟩ ∈ LinearMap.range πU
          exact LinearMap.mem_range_self πU _
        exact LinearMap.mem_ker.mp hmem
      calc
        f (π x) = f (π (bV + uV)) := by rw [hx_eq]
        _ = f (π bV + π uV) := by rw [map_add]
        _ = f (π bV) + f (π uV) := by rw [map_add]
        _ = 0 := by rw [hb_zero, hu_zero, add_zero]
    -- Since `π` is onto `K³`, `f` would vanish on every vector of `K³`.
    apply hfb
    obtain ⟨x, hx⟩ := hπsurj b
    rw [← hx]
    exact hfV x

  -- Since `B` is spanned by its rank-one elements, a nonzero functional `φB`
  -- must be nonzero on at least one rank-one element of `B`.
  have hex_rank_one : ∃ D : B, Matrix.rank (D : Mat77K K) = 1 ∧ φB D ≠ 0 := by
    by_contra hno
    push_neg at hno
    -- Prove by span induction that `φB` vanishes on `B`, contradicting `φB ≠ 0`.
    let S : Set (Mat77K K) := {M | M ∈ B ∧ Matrix.rank M = 1}
    have hspan_le : Submodule.span K S ≤ B := Submodule.span_le.mpr (fun M hM => hM.1)
    have hvan : ∀ M (hM : M ∈ Submodule.span K S),
        φB ⟨M, hspan_le hM⟩ = 0 := by
      intro M hM
      refine Submodule.span_induction
        (p := fun M hM => φB ⟨M, hspan_le hM⟩ = 0) ?mem ?zero ?add ?smul hM
      · -- Generator: a rank-one element of `B`.
        intro s hs
        have hmem : s ∈ B := hspan_le (Submodule.subset_span hs)
        exact hno ⟨s, hmem⟩ hs.2
      · -- Zero vector.
        have hzeroB : (⟨0, hspan_le (Submodule.zero_mem _)⟩ : B) = 0 := rfl
        rw [hzeroB, map_zero]
      · -- Sum of two vectors.
        intro x y hx hy ihx ihy
        have hsum : (⟨x + y, hspan_le (Submodule.add_mem _ hx hy)⟩ : B) =
            ⟨x, hspan_le hx⟩ + ⟨y, hspan_le hy⟩ := by
          apply Subtype.ext
          rfl
        rw [hsum, map_add, ihx, ihy, add_zero]
      · -- Scalar multiple.
        intro a x hx ihx
        have hsmul : (⟨a • x, hspan_le (Submodule.smul_mem _ a hx)⟩ : B) =
            a • ⟨x, hspan_le hx⟩ := by
          apply Subtype.ext
          rfl
        rw [hsmul, map_smul, ihx, smul_zero]
    apply hφB_ne
    apply LinearMap.ext
    intro D
    have hmem := hvan (D : Mat77K K) (by
      have hBD : (D : Mat77K K) ∈ B := D.2
      have hBS : B ≤ Submodule.span K S := by rw [hBspan]
      exact hBS hBD)
    simpa using hmem

  -- Pick a rank-one element `D ∈ B` on which `φB` is nonzero.
  obtain ⟨D, hDrank, hDφ⟩ := hex_rank_one
  -- Scale it so that `f (π A) = f b`.
  let α : K := f b / φB D
  have hα_ne : α ≠ 0 := div_ne_zero hfb hDφ
  have hα_nz : α ∈ nonZeroDivisors K := mem_nonZeroDivisors_of_ne_zero hα_ne
  let A : B := α • D
  have hArank : Matrix.rank (A : Mat77K K) = 1 := by
    change Matrix.rank (α • (D : Mat77K K)) = 1
    rw [Matrix.rank_smul_of_mem_nonZeroDivisors _ hα_nz, hDrank]
  have hAφ : φB A = f b := by
    change φB (α • D) = f b
    rw [map_smul]
    simp only [smul_eq_mul]
    change α * φB D = f b
    simp only [α]
    field_simp [hDφ]
  -- In particular, `b - π(A)` lies in `W = ker f`.
  let AV : V := ⟨(A : Mat77K K), hBle A.2⟩
  have hAφ' : f (π AV) = f b := by
    change φB A = f b
    exact hAφ
  have hsubW : b - π AV ∈ W := by
    rw [← hfker]
    exact LinearMap.mem_ker.mpr (by rw [map_sub, hAφ', sub_self])

  -- Use the rank-one fibre property of `U` to complete `A` to a rank ≤ 2
  -- point of the fibre.
  let bw2 : W := ⟨b - π AV, hsubW⟩
  let c0' : K := basW.coord (0 : Fin 2) bw2
  let c1' : K := basW.coord (1 : Fin 2) bw2
  obtain ⟨B2, hB2rank, hB20, hB21⟩ := hUfibre l0 l1 hl_ind c0' c1'
  have hπWB2 : πW B2 = bw2 := by
    apply basW.ext_elem
    intro j
    fin_cases j
    · simpa [l0, c0'] using hB20
    · simpa [l1, c1'] using hB21
  have hπUB2 : πU B2 = b - π AV := by
    have := congrArg (fun x : W => (x : Fin 3 → K)) hπWB2
    simpa [πW, bw2] using this

  -- Form the sum `M = A + B₂` in `V`.
  let B2V : V := ⟨(B2 : Mat77K K), hUle B2.2⟩
  let M : V := ⟨(A : Mat77K K) + (B2 : Mat77K K), V.add_mem (hBle A.2) (hUle B2.2)⟩
  have hMfibre : (M : Mat77K K) ∈ ZpdPaperAudit.FiberSet V 3 π b := by
    refine ⟨M.2, ?_⟩
    have hsum : M = AV + B2V := by
      apply Subtype.ext
      rfl
    rw [hsum, map_add]
    have hB2eq : π B2V = b - π AV := by
      change πU B2 = b - π AV
      exact hπUB2
    rw [hB2eq]
    abel
  have hMrank : Matrix.rank (M : Mat77K K) ≤ 2 := by
    have h := ZpdAffineRankA4.rank_add_le (A : Mat77K K) (B2 : Mat77K K)
    have hA : Matrix.rank (A : Mat77K K) = 1 := hArank
    have hB : Matrix.rank (B2 : Mat77K K) = 1 := hB2rank
    change Matrix.rank ((A : Mat77K K) + (B2 : Mat77K K)) ≤ 2
    omega
  have := havoid _ hMfibre
  omega



/-! ## Step 4: block spaces are spanned by rank-one matrices -/

/-- Embed a `7 × q` matrix as the first `q` columns of a `7 × 7` matrix,
with all remaining columns zero. -/
noncomputable def firstColsEmbed (q : ℕ) (hq : q ≤ 7) :
    Matrix (Fin 7) (Fin q) K →ₗ[K] Mat77K K where
  toFun M := Matrix.of fun i j => if h : (j : ℕ) < q then M i ⟨j, h⟩ else 0
  map_add' M N := by
    apply Matrix.ext
    intro i j
    simp only [Matrix.of_apply, Matrix.add_apply]
    by_cases h : (j : ℕ) < q <;> simp [h]
  map_smul' c M := by
    apply Matrix.ext
    intro i j
    simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
    by_cases h : (j : ℕ) < q <;> simp [h]

@[simp] lemma firstColsEmbed_apply (q : ℕ) (hq : q ≤ 7)
    (M : Matrix (Fin 7) (Fin q) K) (i j : Fin 7) :
    firstColsEmbed (K := K) q hq M i j =
      if h : (j : ℕ) < q then M i ⟨j, h⟩ else 0 := rfl

/-- Read the first `q` columns of a `7 × 7` matrix as a `7 × q` matrix. -/
noncomputable def firstColsTrim (q : ℕ) (hq : q ≤ 7) :
    Mat77K K →ₗ[K] Matrix (Fin 7) (Fin q) K where
  toFun M := Matrix.of fun i j => M i ⟨j, by omega⟩
  map_add' M N := by
    apply Matrix.ext
    intro i j
    simp only [Matrix.of_apply, Matrix.add_apply]
  map_smul' c M := by
    apply Matrix.ext
    intro i j
    simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
    -- `RingHom.id K` is the identity scalar action.
    change c * M i ⟨j, by omega⟩ = c * M i ⟨j, by omega⟩
    rfl

@[simp] lemma firstColsTrim_apply (q : ℕ) (hq : q ≤ 7)
    (M : Mat77K K) (i : Fin 7) (j : Fin q) :
    firstColsTrim (K := K) q hq M i j = M i ⟨j, by omega⟩ := rfl

/-- Extending a matrix by zero columns preserves its rank: both matrices have
the same column span inside `K^7`. -/
lemma rank_firstColsEmbed (q : ℕ) (hq : q ≤ 7)
    (M : Matrix (Fin 7) (Fin q) K) :
    Matrix.rank (firstColsEmbed (K := K) q hq M) = Matrix.rank M := by
  -- Rank is the dimension of the column span.
  rw [← Matrix.rank_eq_finrank_span_cols (R := K),
    ← Matrix.rank_eq_finrank_span_cols (R := K)]
  -- It therefore suffices to prove that the two matrices have the same column
  -- span as submodules of `K^7`.
  have hspan : Submodule.span K (Set.range (firstColsEmbed (K := K) q hq M).col) =
      Submodule.span K (Set.range M.col) := by
    apply le_antisymm
    · -- Every column of the extended matrix is a column of `M` or zero.
      rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      by_cases hj : (j : ℕ) < q
      · -- The column is the column of `M` at index `⟨j, hj⟩`.
        refine Submodule.subset_span ⟨⟨j, hj⟩, ?_⟩
        funext i
        simp [Matrix.col, firstColsEmbed_apply, hj]
      · -- The column is zero.
        have hzero : (firstColsEmbed (K := K) q hq M).col j = 0 := by
          funext i
          simp [Matrix.col, firstColsEmbed_apply, hj]
        rw [hzero]
        exact Submodule.zero_mem _
    · -- Conversely, every column of `M` is a column of its extension.
      rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      let j7 : Fin 7 := ⟨j, by omega⟩
      refine Submodule.subset_span ⟨j7, ?_⟩
      funext i
      simp [Matrix.col, firstColsEmbed_apply, j7, j.isLt]
  rw [hspan]


/-! ## Step 5: the concrete `K₄` block -/

/-- The first-three-column trim of a member of the embedded `K₄` block lies
in the `7 × 3` kernel block `K₄`. -/
lemma trim3_mem_K4 {M : Mat77K K} (hM : M ∈ ZpdPaperAudit.block4 (K := K)) :
    firstColsTrim (K := K) 3 (by norm_num) M ∈ ZpdPaperAudit.paperK4 (K := K) := by
  -- Unpack `block4 = K4Block = VK4 ∩ ker border4LM`.
  have hblock := hM
  simp only [ZpdPaperAudit.block4, Zpd.A4Lower.K4Block, Submodule.mem_inf] at hblock
  obtain ⟨hVK4, hker⟩ := hblock
  -- Read the five equations of `VK4` on the first three columns.
  have hVK := (Zpd.A4Lower.mem_VK4_iff (K := K) M).mp hVK4
  rw [ZpdPaperAudit.paperK4, ZpdAffineRankA4.mem_K4_iff]
  rcases hVK with ⟨h00, h10, h20, h30, hsum⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [firstColsTrim_apply, h00]
  · simp [firstColsTrim_apply, h10]
  · simp [firstColsTrim_apply, h20]
  · simp [firstColsTrim_apply, h30]
  · -- The sum constraint is literally the same three entries.
    simpa [firstColsTrim_apply, add_assoc] using hsum

/-- Embedding a member of `K₄` into the first three columns gives a member of
the embedded block `block4`. -/
lemma embed3_mem_block4 {N : Matrix (Fin 7) (Fin 3) K}
    (hN : N ∈ ZpdPaperAudit.paperK4 (K := K)) :
    firstColsEmbed (K := K) 3 (by norm_num) N ∈ ZpdPaperAudit.block4 (K := K) := by
  -- Read the five equations of `K₄`.
  have hK4 := (ZpdAffineRankA4.mem_K4_iff (K := K) N).mp hN
  rw [ZpdPaperAudit.block4, Zpd.A4Lower.K4Block, Submodule.mem_inf]
  constructor
  · -- Check the five equations of `VK4`; all of them use only columns `< 3`.
    rw [Zpd.A4Lower.mem_VK4_iff]
    rcases hK4 with ⟨h00, h10, h20, h30, hsum⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simpa [firstColsEmbed_apply] using h00
    · simpa [firstColsEmbed_apply] using h10
    · simpa [firstColsEmbed_apply] using h20
    · simpa [firstColsEmbed_apply] using h30
    · -- The four entries in the sum are the same three entries of `N`.
      have hval : firstColsEmbed (K := K) 3 (by norm_num) N 4 0 + 
          firstColsEmbed (K := K) 3 (by norm_num) N 5 1 +
          firstColsEmbed (K := K) 3 (by norm_num) N 6 2 = 
          N 4 0 + N 5 1 + N 6 2 := by
        simp [firstColsEmbed_apply]
      rw [hval, hsum]
  · -- All border columns (indices `≥ 3`) vanish by construction.
    rw [LinearMap.mem_ker]
    funext q
    have hq : ¬ ((q.2.1 + 3 : ℕ) < 3) := by omega
    simp [Zpd.A4Lower.border4LM, firstColsEmbed_apply, hq]

/-- Embedding the first three columns of a member of `block4` recovers the
matrix, because its border columns vanish. -/
lemma firstColsEmbed_trim3 {M : Mat77K K} (hM : M ∈ ZpdPaperAudit.block4 (K := K)) :
    firstColsEmbed (K := K) 3 (by norm_num) (firstColsTrim (K := K) 3 (by norm_num) M) = M := by
  have hblock := hM
  simp only [ZpdPaperAudit.block4, Zpd.A4Lower.K4Block, Submodule.mem_inf] at hblock
  obtain ⟨-, hker⟩ := hblock
  funext i j
  by_cases hj : (j : ℕ) < 3
  · -- Inside the first three columns both maps are inverse to each other.
    simp only [firstColsEmbed_apply, firstColsTrim_apply]
    rw [dif_pos hj]
  · -- Outside the first three columns, the border condition says `M i j = 0`.
    have hval := congrFun hker (i, ⟨(j : ℕ) - 3, by omega⟩)
    change M i ⟨(((j : ℕ) - 3) + 3), by omega⟩ = 0 at hval
    have hidx : (⟨(((j : ℕ) - 3) + 3), by omega⟩ : Fin 7) = j := by
      apply Fin.ext
      simp
      omega
    rw [hidx] at hval
    simp [firstColsEmbed_apply, hj, hval]

/-- The embedded `K₄` block is spanned by its rank-one elements. -/
lemma block4_eq_span_rankOne :
    ZpdPaperAudit.block4 (K := K) =
      Submodule.span K {M | M ∈ ZpdPaperAudit.block4 (K := K) ∧ Matrix.rank M = 1} := by
  apply le_antisymm
  · -- Every element of `block4` embeds from its first three columns.
    intro M hM
    have hMtrim : firstColsTrim (K := K) 3 (by norm_num) M ∈
        ZpdPaperAudit.paperK4 (K := K) := trim3_mem_K4 hM
    obtain ⟨hK4rank, hK4span⟩ := ZpdAffineRankA4.rank_one_bases_K4 (K := K)
    have hNspan : firstColsTrim (K := K) 3 (by norm_num) M ∈
        Submodule.span K (Set.range (ZpdAffineRankA4.K4Basis (K := K))) := by
      rw [hK4span]
      exact hMtrim
    have hEmbedSpan : firstColsEmbed (K := K) 3 (by norm_num)
        (firstColsTrim (K := K) 3 (by norm_num) M) ∈
        Submodule.span K {X | X ∈ ZpdPaperAudit.block4 (K := K) ∧ Matrix.rank X = 1} := by
      refine Submodule.span_induction
        (p := fun X _ => firstColsEmbed (K := K) 3 (by norm_num) X ∈
          Submodule.span K {X | X ∈ ZpdPaperAudit.block4 (K := K) ∧ Matrix.rank X = 1})
        ?mem ?zero ?add ?smul hNspan
      · intro X hX
        rw [Set.mem_range] at hX
        obtain ⟨k, rfl⟩ := hX
        have hmem : firstColsEmbed (K := K) 3 (by norm_num)
            (ZpdAffineRankA4.K4Basis (K := K) k) ∈ ZpdPaperAudit.block4 (K := K) :=
          embed3_mem_block4 (hK4rank k).1
        have hrank : Matrix.rank (firstColsEmbed (K := K) 3 (by norm_num)
            (ZpdAffineRankA4.K4Basis (K := K) k)) = 1 := by
          rw [rank_firstColsEmbed]
          exact (hK4rank k).2
        exact Submodule.subset_span ⟨hmem, hrank⟩
      · simp
      · intro X Y hX hY ihX ihY
        rw [map_add]
        exact Submodule.add_mem _ ihX ihY
      · intro a X hX ihX
        rw [map_smul]
        exact Submodule.smul_mem _ a ihX
    -- Replace the embedded trim by `M`.
    rw [← firstColsEmbed_trim3 hM]
    exact hEmbedSpan
  · -- Conversely every rank-one element of `block4` lies in the subspace.
    rw [Submodule.span_le]
    rintro X ⟨hX, -⟩
    exact hX

/-! ## Step 6: the concrete `K₃` block -/

/-- The first-four-column trim of a member of the embedded `K₃` block lies
in the `7 × 4` kernel block `K₃`. -/
lemma trim4_mem_K3 {M : Mat77K K} (hM : M ∈ ZpdPaperAudit.block3 (K := K)) :
    firstColsTrim (K := K) 4 (by norm_num) M ∈ ZpdPaperAudit.paperK3 (K := K) := by
  have hblock := hM
  simp only [ZpdPaperAudit.block3, Zpd.A4Lower.K3Block, Submodule.mem_inf] at hblock
  obtain ⟨hVK3, hker⟩ := hblock
  have hVK := (Zpd.A4Lower.mem_VK3_iff (K := K) M).mp hVK3
  rw [ZpdPaperAudit.paperK3, ZpdAffineA3.K3Data.mem_kerK3_iff]
  -- The `VK3` equations and the `K₃` equations are the same five equations,
  -- only listed in a different order.
  rcases hVK with ⟨h00, h10, h43, h20, h30⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [firstColsTrim_apply, h00]
  · simp [firstColsTrim_apply, h10]
  · simpa [firstColsTrim_apply] using h20
  · simpa [firstColsTrim_apply] using h30
  · simpa [firstColsTrim_apply] using h43

/-- Embedding a member of `K₃` into the first four columns gives a member of
the embedded block `block3`. -/
lemma embed4_mem_block3 {N : Matrix (Fin 7) (Fin 4) K}
    (hN : N ∈ ZpdPaperAudit.paperK3 (K := K)) :
    firstColsEmbed (K := K) 4 (by norm_num) N ∈ ZpdPaperAudit.block3 (K := K) := by
  have hK3 := (ZpdAffineA3.K3Data.mem_kerK3_iff (K := K) N).mp hN
  rw [ZpdPaperAudit.block3, Zpd.A4Lower.K3Block, Submodule.mem_inf]
  constructor
  · rw [Zpd.A4Lower.mem_VK3_iff]
    rcases hK3 with ⟨h00, h10, h20, h30, h43⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simpa [firstColsEmbed_apply] using h00
    · simpa [firstColsEmbed_apply] using h10
    · simpa [firstColsEmbed_apply] using h43
    · -- `M 2 0 + M 5 1` in `N` is `N 2 0 + N 5 1`.
      have hval : firstColsEmbed (K := K) 4 (by norm_num) N 2 0 +
          firstColsEmbed (K := K) 4 (by norm_num) N 5 1 = N 2 0 + N 5 1 := by
        simp [firstColsEmbed_apply]
      rw [hval, h20]
    · -- `M 3 0 + M 4 2 + M 6 1` in `N` is `N 3 0 + N 4 2 + N 6 1`.
      have hval : firstColsEmbed (K := K) 4 (by norm_num) N 3 0 +
          firstColsEmbed (K := K) 4 (by norm_num) N 4 2 +
          firstColsEmbed (K := K) 4 (by norm_num) N 6 1 =
          N 3 0 + N 4 2 + N 6 1 := by
        simp [firstColsEmbed_apply]
      rw [hval, h30]
  · rw [LinearMap.mem_ker]
    funext q
    have hq : ¬ ((q.2.1 + 4 : ℕ) < 4) := by omega
    simp [Zpd.A4Lower.border3LM, firstColsEmbed_apply, hq]

/-- Embedding the first four columns of a member of `block3` recovers the
matrix, because its border columns vanish. -/
lemma firstColsEmbed_trim4 {M : Mat77K K} (hM : M ∈ ZpdPaperAudit.block3 (K := K)) :
    firstColsEmbed (K := K) 4 (by norm_num) (firstColsTrim (K := K) 4 (by norm_num) M) = M := by
  have hblock := hM
  simp only [ZpdPaperAudit.block3, Zpd.A4Lower.K3Block, Submodule.mem_inf] at hblock
  obtain ⟨-, hker⟩ := hblock
  funext i j
  by_cases hj : (j : ℕ) < 4
  · simp only [firstColsEmbed_apply, firstColsTrim_apply]
    rw [dif_pos hj]
  · have hval := congrFun hker (i, ⟨(j : ℕ) - 4, by omega⟩)
    change M i ⟨(((j : ℕ) - 4) + 4), by omega⟩ = 0 at hval
    have hidx : (⟨(((j : ℕ) - 4) + 4), by omega⟩ : Fin 7) = j := by
      apply Fin.ext
      simp
      omega
    rw [hidx] at hval
    simp [firstColsEmbed_apply, hj, hval]

/-- The embedded `K₃` block is spanned by its rank-one elements. -/
lemma block3_eq_span_rankOne :
    ZpdPaperAudit.block3 (K := K) =
      Submodule.span K {M | M ∈ ZpdPaperAudit.block3 (K := K) ∧ Matrix.rank M = 1} := by
  apply le_antisymm
  · intro M hM
    have hMtrim : firstColsTrim (K := K) 4 (by norm_num) M ∈
        ZpdPaperAudit.paperK3 (K := K) := trim4_mem_K3 hM
    obtain ⟨hK3rank, hK3span⟩ := ZpdAffineA3.K3Data.rank_one_bases_K3 (K := K)
    have hNspan : firstColsTrim (K := K) 4 (by norm_num) M ∈
        Submodule.span K (Set.range (ZpdAffineA3.K3Data.K3Basis (K := K))) := by
      rw [hK3span]
      exact hMtrim
    have hEmbedSpan : firstColsEmbed (K := K) 4 (by norm_num)
        (firstColsTrim (K := K) 4 (by norm_num) M) ∈
        Submodule.span K {X | X ∈ ZpdPaperAudit.block3 (K := K) ∧ Matrix.rank X = 1} := by
      refine Submodule.span_induction
        (p := fun X _ => firstColsEmbed (K := K) 4 (by norm_num) X ∈
          Submodule.span K {X | X ∈ ZpdPaperAudit.block3 (K := K) ∧ Matrix.rank X = 1})
        ?mem ?zero ?add ?smul hNspan
      · intro X hX
        rw [Set.mem_range] at hX
        obtain ⟨k, rfl⟩ := hX
        have hmem : firstColsEmbed (K := K) 4 (by norm_num)
            (ZpdAffineA3.K3Data.K3Basis (K := K) k) ∈ ZpdPaperAudit.block3 (K := K) :=
          embed4_mem_block3 (hK3rank k).1
        have hrank : Matrix.rank (firstColsEmbed (K := K) 4 (by norm_num)
            (ZpdAffineA3.K3Data.K3Basis (K := K) k)) = 1 := by
          rw [rank_firstColsEmbed]
          exact (hK3rank k).2
        exact Submodule.subset_span ⟨hmem, hrank⟩
      · simp
      · intro X Y hX hY ihX ihY
        rw [map_add]
        exact Submodule.add_mem _ ihX ihY
      · intro a X hX ihX
        rw [map_smul]
        exact Submodule.smul_mem _ a ihX
    rw [← firstColsEmbed_trim4 hM]
    exact hEmbedSpan
  · rw [Submodule.span_le]
    rintro X ⟨hX, -⟩
    exact hX


/-! ## Step 7: Proposition `prop:no-s2` -/

/-- Proposition `prop:no-s2` of the paper: no codimension-three affine
subspace of either full kernel `V_{K_3}` or `V_{K_4}` avoids rank at most two
while the projection on the border space has image of dimension `s = 2`.

Both concrete cases are instances of the abstract elimination lemma above:
`V_{K_i} = K_i + U_i` (`AffineRankA4Integrate`), the block `K_i` is spanned
by its embedded rank-one basis (`block4_eq_span_rankOne` and
`block3_eq_span_rankOne`), and the border space `U_i` has the rank-one fibre
property (`border_hasRankOneFibre`). -/
theorem paper_prop_no_s2 :
    ZpdPaperAudit.Statement_prop_no_s2 (K := K) := by
  constructor
  · -- Case `i = 3`: `V_{K_3}`, border `border3`, block `block3`.
    exact noAvoidingCodimThreeS_of_rankOne
      (V := ZpdPaperAudit.paperVK3 (K := K))
      (U := ZpdPaperAudit.border3 (K := K))
      (B := ZpdPaperAudit.block3 (K := K))
      (ZpdPaperAudit.border3_le_VK3 (K := K))
      (ZpdPaperAudit.block3_le_VK3 (K := K))
      (ZpdPaperAudit.VK3_eq_block3_sup_border3 (K := K))
      block3_eq_span_rankOne
      (by
        -- Transfer the border fibre property from the generic `q = 4` space.
        simpa [borderSpaceK_four] using
          (border_hasRankOneFibre (K := K) 4 3 (by norm_num) (by norm_num)))
  · -- Case `i = 4`: `V_{K_4}`, border `border4`, block `block4`.
    exact noAvoidingCodimThreeS_of_rankOne
      (V := ZpdPaperAudit.paperVK4 (K := K))
      (U := ZpdPaperAudit.border4 (K := K))
      (B := ZpdPaperAudit.block4 (K := K))
      (ZpdPaperAudit.border4_le_VK4 (K := K))
      (ZpdPaperAudit.block4_le_VK4 (K := K))
      (ZpdPaperAudit.VK4_eq_block4_sup_border4 (K := K))
      block4_eq_span_rankOne
      (by
        -- Transfer the border fibre property from the generic `q = 3` space.
        simpa [borderSpaceK_three] using
          (border_hasRankOneFibre (K := K) 3 4 (by norm_num) (by norm_num)))

end Zpd.A4Paper
