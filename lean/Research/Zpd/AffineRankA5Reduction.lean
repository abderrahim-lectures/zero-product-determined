import Research.Zpd.AffineRankA5Etau
import Research.Zpd.AffineRankMatrixBound

/-!
# Proposition `prop:reduction` for `zpd-affine-rank-a5.tex`

We set up the linear map `π : V_{K₅} → K³`, its restrictions `π_K` and `π_U`
to the kernel block and the border space, and the quotient slice map
`φ : K₅ → K³ / π(U)`.  Then we prove:

* `prop:reduction`: if the affine fibre `π⁻¹(b)` avoids rank `≤ 2`, then
  `b ∉ π(U)`, `dim π(U) ≤ 2`, the quotient has dimension `3 - dim π(U)`,
  `φ` is surjective, and the slice `T = {A ∈ K₅ : φ(A) = b_Z}` is a nonempty
  affine subspace of `K₅` of codimension `3 - dim π(U)` not containing `0`;
* `lem:no-rank-one-slice`: the slice `T` contains no matrix of rank `≤ 1`.
-/

open Matrix
open scoped BigOperators

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000

namespace ZpdAffine.A5

variable {K : Type*} [Field K]

/-! ## The maps `π_K`, `π_U`, and the quotient slice -/

/-- Restriction of `π` to the embedded kernel block `K₅`. -/
noncomputable def piK (π : VK5 K →ₗ[K] (Fin 3 → K)) :
    K5 K →ₗ[K] (Fin 3 → K) :=
  π.comp (embedK5 K)

/-- Restriction of `π` to the border space `U`. -/
noncomputable def piU (π : VK5 K →ₗ[K] (Fin 3 → K)) :
    U K →ₗ[K] (Fin 3 → K) :=
  π.comp (embedU K)

/-- The image `W = π(U) ⊆ K³`. -/
noncomputable def imageU (π : VK5 K →ₗ[K] (Fin 3 → K)) :
    Submodule K (Fin 3 → K) :=
  LinearMap.range (piU π)

/-- The quotient slice map `φ : K₅ → K³ / W`. -/
noncomputable def slicePhi (π : VK5 K →ₗ[K] (Fin 3 → K)) :
    K5 K →ₗ[K] ((Fin 3 → K) ⧸ imageU π) :=
  (Submodule.mkQ (imageU π)).comp (piK π)

lemma mkQ_eq_zero_iff_mem {V : Type*} [AddCommGroup V] [Module K V]
    (W : Submodule K V) (x : V) :
    Submodule.mkQ W x = 0 ↔ x ∈ W := by
  constructor
  · intro h
    have hx : x ∈ LinearMap.ker (Submodule.mkQ W) := by
      simpa [LinearMap.mem_ker] using h
    rwa [Submodule.ker_mkQ] at hx
  · intro h
    have hx : x ∈ LinearMap.ker (Submodule.mkQ W) := by
      rwa [Submodule.ker_mkQ]
    simpa [LinearMap.mem_ker] using hx

lemma finrank_fin3 : Module.finrank K (Fin 3 → K) = 3 := by
  simp only [Module.finrank_fin_fun]

lemma finrank_imageU_le_three (π : VK5 K →ₗ[K] (Fin 3 → K)) :
    Module.finrank K (imageU π) ≤ 3 := by
  have h := Submodule.finrank_le (imageU π)
  rw [finrank_fin3] at h
  exact h

lemma piK_apply (π : VK5 K →ₗ[K] (Fin 3 → K)) (A : K5 K) :
    piK π A = π (embedK5 K A) := rfl

lemma piU_apply (π : VK5 K →ₗ[K] (Fin 3 → K)) (B : U K) :
    piU π B = π (embedU K B) := rfl

lemma lift72_rank_le (A : Mat72 K) :
    Matrix.rank (lift72 K A) ≤ Matrix.rank A := by
  have h : lift72 K A = concat A 0 := by
    rw [concat_eq_lift72_add_embed75]
    simp only [map_zero, add_zero]
  rw [h]
  have hle := rank_concat_le (K := K) A 0
  simpa using hle

/-! ## Proposition `prop:reduction` -/

/-- Theorem `prop:reduction`: every codimension-three avoiding fibre reduces
to a slice in `K₅` over the quotient `K³ / π(U)`. -/
theorem prop_reduction
    (π : VK5 K →ₗ[K] (Fin 3 → K)) (hπ : Function.Surjective π)
    (b : Fin 3 → K)
    (havoid : ∀ M : VK5 K, π M = b → 3 ≤ Matrix.rank M.1) :
    let W := imageU π
    let Z := (Fin 3 → K) ⧸ W
    let φ := slicePhi π
    let bZ := Submodule.mkQ W b
    b ∉ W ∧
      Module.finrank K W ≤ 2 ∧
      Module.finrank K Z = 3 - Module.finrank K W ∧
      bZ ≠ 0 ∧
      Function.Surjective φ ∧
      (∃ T : AffSub K (K5 K),
        T.carrier = {A : K5 K | φ A = bZ} ∧
        T.carrier.Nonempty ∧
        T.dim = 9 - Module.finrank K Z ∧
        (0 : K5 K) ∉ T.carrier) := by
  intro W Z φ bZ
  classical
  -- Step 1: `b ∉ W`, by the affine rank bound on the border space
  -- `U ≅ M_{7×5}(K)`.
  have hbW : b ∉ W := by
    intro hbWmem
    let πU0 : U K →ₗ[K] (Fin 3 → K) := piU π
    let D : Submodule K (U K) := LinearMap.ker πU0
    obtain ⟨B0, hB0⟩ := hbWmem
    let e : U K ≃ₗ[K] Mat75 K := borderEquiv K
    let S75 : AffSub K (Mat75 K) := ⟨e B0, D.map e.toLinearMap⟩
    have hdim75 : S75.dim = 35 - Module.finrank K W := by
      change Module.finrank K (D.map e.toLinearMap) = 35 - Module.finrank K (imageU π)
      rw [LinearEquiv.finrank_map_eq]
      have h := LinearMap.finrank_range_add_finrank_ker πU0
      have hU : Module.finrank K (U K) = 35 := finrank_U K
      rw [hU] at h
      change Module.finrank K (LinearMap.ker πU0) =
        35 - Module.finrank K (LinearMap.range πU0)
      lia
    have hrank75 : ∀ C ∈ S75.carrier, 3 ≤ Matrix.rank C := by
      intro C hC
      obtain ⟨d, hdD, hde⟩ := Submodule.mem_map.mp hC
      -- `C = e (B0 + d)`.
      have hCeq : C = e (B0 + d) := by
        have hde' : e d = C - e B0 := hde
        rw [map_add]
        rw [hde']
        abel
      have hpi : πU0 (B0 + d) = b := by
        rw [map_add, hB0]
        have hd0 : πU0 d = 0 := hdD
        rw [hd0, add_zero]
      have hMpi : π (embedU K (B0 + d)) = b := by
        simpa [πU0, piU] using hpi
      have h3 := havoid (embedU K (B0 + d)) hMpi
      -- Compare ranks: `rank C = rank (B0+d)₁`.
      have hrankEq : Matrix.rank C = Matrix.rank (B0 + d).1 := by
        rw [hCeq]
        change Matrix.rank (borderLin K (B0 + d).1) = Matrix.rank (B0 + d).1
        have hUeq : (B0 + d).1 = embed75 K (borderLin K (B0 + d).1) :=
          U_eq_embed75_borderLin (K := K) (B0 + d)
        conv_rhs => rw [hUeq]
        rw [rank_embed75]
      rw [hrankEq]
      exact h3
    have hbound := affSub_dim_le_affineRankBound (K := K) (m := 7) (n := 5) (s := 3)
      (by norm_num) S75 ⟨S75.pt, AffSub.pt_mem S75⟩ hrank75
    have hs3 : Module.finrank K W ≤ 3 := finrank_imageU_le_three (K := K) π
    have hnum : 7 * 5 - Nat.choose (3 + 1) 2 = 29 := by
      change 7 * 5 - Nat.choose 4 2 = 29
      have h42 : Nat.choose 4 2 = 6 := rfl
      rw [h42]
    rw [hnum] at hbound
    rw [hdim75] at hbound
    lia
  -- Step 2: `dim W ≤ 2`, since `dim W = 3` would force `W = ⊤` and `b ∈ W`.
  have hs2 : Module.finrank K W ≤ 2 := by
    by_contra hgt
    have hs3 : Module.finrank K W ≤ 3 := finrank_imageU_le_three (K := K) π
    have hs_eq : Module.finrank K W = 3 := by lia
    have hWtop : W = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      rw [hs_eq]
      exact (finrank_fin3 (K := K)).symm
    apply hbW
    rw [hWtop]
    exact Submodule.mem_top
  -- Step 3: dimension of the quotient.
  have hZdim : Module.finrank K Z = 3 - Module.finrank K W := by
    have h := Submodule.finrank_quotient_add_finrank (R := K) (M := Fin 3 → K) W
    have h3 : Module.finrank K (Fin 3 → K) = 3 := finrank_fin3 (K := K)
    have hZ' : Module.finrank K Z + Module.finrank K W = 3 := by
      change Module.finrank K ((Fin 3 → K) ⧸ W) + Module.finrank K W = 3
      exact h.trans h3
    lia
  -- Step 4: `b_Z ≠ 0`.
  have hbZ : Submodule.mkQ W b ≠ 0 := by
    intro h
    exact hbW ((mkQ_eq_zero_iff_mem (K := K) W b).mp h)
  -- Step 5: `φ` is surjective.
  have hφsurj : Function.Surjective φ := by
    intro z
    obtain ⟨v, hv⟩ := (Submodule.mkQ_surjective (p := W)) z
    obtain ⟨M, hM⟩ := hπ v
    obtain ⟨A, B, hAB⟩ := exists_decompose_VK5 (K := K) M
    refine ⟨A, ?_⟩
    symm
    have hπAB : π M = piK π A + piU π B := by
      have h := congrArg π hAB
      simpa [piK, piU, map_add] using h.symm
    have hzero : Submodule.mkQ W (piU π B) = 0 :=
      (mkQ_eq_zero_iff_mem (K := K) W (piU π B)).mpr
        (LinearMap.mem_range_self (piU π) B)
    calc
      z = Submodule.mkQ W v := hv.symm
      _ = Submodule.mkQ W (π M) := by rw [hM]
      _ = Submodule.mkQ W (piK π A + piU π B) := by rw [hπAB]
      _ = φ A + Submodule.mkQ W (piU π B) := by
        rw [map_add]
        rfl
      _ = φ A := by rw [hzero, add_zero]
  -- Step 6: the slice `T` is nonempty affine of codimension `dim Z`, avoiding `0`.
  have hslice : ∃ T : AffSub K (K5 K),
      T.carrier = {A : K5 K | φ A = bZ} ∧
      T.carrier.Nonempty ∧
      T.dim = 9 - Module.finrank K Z ∧
      (0 : K5 K) ∉ T.carrier := by
    obtain ⟨A0, hA0⟩ := hφsurj bZ
    let T : AffSub K (K5 K) := ⟨A0, LinearMap.ker φ⟩
    have hcarrier : T.carrier = {A : K5 K | φ A = bZ} := by
      ext A
      constructor
      · intro hA
        change A - A0 ∈ LinearMap.ker φ at hA
        rw [LinearMap.mem_ker] at hA
        have hsub : φ A - φ A0 = 0 := by
          simpa [map_sub] using hA
        calc φ A = φ A0 := sub_eq_zero.mp hsub
          _ = bZ := hA0
      · intro hA
        change A - A0 ∈ LinearMap.ker φ
        rw [LinearMap.mem_ker, map_sub, hA, hA0, sub_self]
    have hnonempty : T.carrier.Nonempty := ⟨A0, by
      rw [hcarrier]
      exact hA0⟩
    have hdim : T.dim = 9 - Module.finrank K Z := by
      change Module.finrank K (LinearMap.ker φ) = 9 - Module.finrank K Z
      have h := LinearMap.finrank_range_add_finrank_ker φ
      have hrange : Module.finrank K (LinearMap.range φ) = Module.finrank K Z := by
        rw [LinearMap.range_eq_top.mpr hφsurj, finrank_top]
      have hK5 : Module.finrank K (K5 K) = 9 := finrank_K5 K
      lia
    have hzero : (0 : K5 K) ∉ T.carrier := by
      rw [hcarrier]
      intro h
      change φ (0 : K5 K) = bZ at h
      rw [map_zero] at h
      exact hbZ h.symm
    exact ⟨T, hcarrier, hnonempty, hdim, hzero⟩
  exact ⟨hbW, hs2, hZdim, hbZ, hφsurj, hslice⟩


/-! ## Rank-one preimages in the border space -/

lemma IsRankOne.rank_le_one {m n : ℕ} {B : Matrix (Fin m) (Fin n) K}
    (h : IsRankOne K B) : Matrix.rank B ≤ 1 := by
  obtain ⟨u, v, rfl⟩ := h
  have houter : Matrix.of (fun i j => u i * v j) =
      Matrix.vecMulVec u v := rfl
  rw [houter]
  exact Matrix.rank_vecMulVec_le u v

lemma rank_single_one_le_one (i : Fin 7) (j : Fin 5) :
    Matrix.rank (Matrix.single i j (1 : K)) ≤ 1 := by
  have h : Matrix.single i j (1 : K) =
      ZpdAffineRankA4.outer (K := K) (Pi.single i (1 : K)) (Pi.single j (1 : K)) := by
    ext r c
    by_cases hr : r = i <;> by_cases hc : c = j
    · subst hr; subst hc; simp [ZpdAffineRankA4.outer_apply]
    · subst hr
      have hc' : ¬ j = c := fun h => hc h.symm
      simp [Matrix.single_apply, ZpdAffineRankA4.outer_apply, hc, hc']
    · subst hc
      have hr' : ¬ i = r := fun h => hr h.symm
      simp [Matrix.single_apply, ZpdAffineRankA4.outer_apply, hr, hr']
    · have hr' : ¬ i = r := fun h => hr h.symm
      have hc' : ¬ j = c := fun h => hc h.symm
      simp [Matrix.single_apply, ZpdAffineRankA4.outer_apply, hr, hc, hr', hc']
  rw [h]
  exact Matrix.rank_vecMulVec_le _ _

/-- Coefficient vectors of a linear form on `M_{7×5}(K)` with respect to
matrix units. -/
def coeffVec75 (l : Mat75 K →ₗ[K] K) (j : Fin 5) : Fin 7 → K :=
  fun i => l (Matrix.single i j (1 : K))

lemma l_single_eq_coeffVec75 (l : Mat75 K →ₗ[K] K) (i : Fin 7) (j : Fin 5) (a : K) :
    l (Matrix.single i j a) = a * coeffVec75 l j i := by
  have hsingle : Matrix.single i j a = a • Matrix.single i j (1 : K) := by
    ext r c
    by_cases hr : r = i <;> by_cases hc : c = j <;>
      simp [Matrix.single_apply, hr, hc]
  rw [hsingle, map_smul, smul_eq_mul]
  rfl

lemma linear_form75_eq_sum (l : Mat75 K →ₗ[K] K) (C : Mat75 K) :
    l C = ∑ j : Fin 5, ∑ i : Fin 7, coeffVec75 l j i * C i j := by
  conv_lhs => rw [Matrix.matrix_eq_sum_single C]
  simp only [map_sum, l_single_eq_coeffVec75]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro j hj
  refine Finset.sum_congr rfl ?_
  intro i hi
  ring

lemma exists_matrixUnit_apply_ne_zero75 (l : Mat75 K →ₗ[K] K) (hl : l ≠ 0) :
    ∃ (i : Fin 7) (j : Fin 5), l (Matrix.single i j (1 : K)) ≠ 0 := by
  by_contra h
  push_neg at h
  apply hl
  apply LinearMap.ext
  intro C
  rw [linear_form75_eq_sum]
  refine Finset.sum_eq_zero ?_
  intro j hj
  refine Finset.sum_eq_zero ?_
  intro i hi
  have hcoeff : coeffVec75 l j i = 0 := by
    change l (Matrix.single i j (1 : K)) = 0
    exact h i j
  rw [hcoeff, zero_mul]

/-- Every `y ∈ π(U)` has a rank-`≤ 1` preimage in `U` when `dim π(U) ≤ 2`. -/
lemma exists_rankOne_preimage_U (π : VK5 K →ₗ[K] (Fin 3 → K))
    (y : Fin 3 → K) (hy : y ∈ imageU π)
    (hW2 : Module.finrank K (imageU π) ≤ 2) :
    ∃ B : U K, piU π B = y ∧ Matrix.rank B.1 ≤ 1 := by
  classical
  let W : Submodule K (Fin 3 → K) := imageU π
  let πUW : U K →ₗ[K] W :=
    LinearMap.codRestrict W (piU π) (fun B => LinearMap.mem_range_self (piU π) B)
  have hyW : y ∈ W := hy
  by_cases hW0 : Module.finrank K W = 0
  · -- `W = 0`: take `B = 0`.
    have hbot : W = ⊥ := (Submodule.finrank_eq_zero).mp hW0
    have hy0 : y = 0 := by
      have : y ∈ (⊥ : Submodule K (Fin 3 → K)) := by
        simpa [hbot] using hyW
      simpa using this
    refine ⟨0, ?_, ?_⟩
    · rw [map_zero, hy0]
    · have h0val : ((0 : U K).1 : Mat7 K) = 0 := rfl
      rw [h0val, Matrix.rank_zero]
      lia
  by_cases hW1 : Module.finrank K W = 1
  · -- `W` is a line: parametrise `π_U` by one nonzero linear form.
    have hWne : W ≠ ⊥ := by
      intro h
      rw [h] at hW1
      simp at hW1
    obtain ⟨w0, hw0W, hw0ne⟩ := (Submodule.ne_bot_iff W).mp hWne
    have hWspan : W = Submodule.span K {w0} :=
      eq_span_singleton_of_mem_of_finrank_eq_one hW1 hw0W hw0ne
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hw0ne
    let coef : (Fin 3 → K) →ₗ[K] K :=
      { toFun := fun v => v j * (w0 j)⁻¹
        map_add' := by
          intro u v
          simp only [Pi.add_apply, add_mul]
        map_smul' := by
          intro c u
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
          ring }
    have hcoef_w : coef w0 = 1 := by
      simp only [coef, LinearMap.coe_mk, AddHom.coe_mk]
      exact mul_inv_cancel₀ hj
    let ell : U K →ₗ[K] K := coef.comp (piU π)
    have hpiU_rep : ∀ B : U K, piU π B = ell B • w0 := by
      intro B
      have hmem : piU π B ∈ W := LinearMap.mem_range_self (piU π) B
      rw [hWspan] at hmem
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
      have hell : ell B = c := by
        change coef (piU π B) = c
        rw [← hc]
        simp only [map_smul, smul_eq_mul, hcoef_w, mul_one]
      rw [hell]
      exact hc.symm
    have hell_ne : ell ≠ 0 := by
      have hw0range : w0 ∈ LinearMap.range (piU π) := by
        change w0 ∈ W
        exact hw0W
      obtain ⟨B0, hB0⟩ := hw0range
      intro hzero
      have hval : ell B0 = 1 := by
        change coef (piU π B0) = 1
        rw [hB0]
        exact hcoef_w
      rw [hzero] at hval
      exact zero_ne_one hval
    let e : U K ≃ₗ[K] Mat75 K := borderEquiv K
    let l75 : Mat75 K →ₗ[K] K := ell.comp e.symm.toLinearMap
    have hl75_ne : l75 ≠ 0 := by
      intro hzero
      apply hell_ne
      apply LinearMap.ext
      intro B
      have hBB : e.symm (e B) = B := e.symm_apply_apply B
      have hval : l75 (e B) = 0 := by rw [hzero]; rfl
      change ell (e.symm (e B)) = 0 at hval
      rwa [hBB] at hval
    obtain ⟨i, jj, hjj⟩ := exists_matrixUnit_apply_ne_zero75 l75 hl75_ne
    let C : Mat75 K := Matrix.single i jj (1 : K)
    let Bunit : U K := e.symm C
    have hellBunit : ell Bunit = l75 C := rfl
    have hellBunit_ne : ell Bunit ≠ 0 := by
      rw [hellBunit]
      exact hjj
    have hrank_unit : Matrix.rank Bunit.1 ≤ 1 := by
      have hval : Bunit.1 = embed75 K C := rfl
      rw [hval, rank_embed75]
      exact rank_single_one_le_one i jj
    have hy_span : y ∈ Submodule.span K {w0} := by
      rw [← hWspan]
      exact hyW
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hy_span
    let a0 : K := c * (ell Bunit)⁻¹
    let B : U K := a0 • Bunit
    refine ⟨B, ?_, ?_⟩
    · have hellB : ell B = a0 * ell Bunit := by
        change ell (a0 • Bunit) = a0 * ell Bunit
        simpa [smul_eq_mul] using map_smul ell a0 Bunit
      have ha0 : a0 * ell Bunit = c := by
        dsimp [a0]
        rw [mul_assoc, inv_mul_cancel₀ hellBunit_ne, mul_one]
      calc
        piU π B = ell B • w0 := hpiU_rep B
        _ = c • w0 := by rw [hellB, ha0]
        _ = y := hc
    · by_cases ha0 : a0 = 0
      · have hB0 : B = 0 := by
          apply Subtype.ext
          change a0 • Bunit.1 = 0
          rw [ha0, zero_smul]
        have hB1 : B.1 = 0 := by rw [hB0]; rfl
        rw [hB1, Matrix.rank_zero]
        lia
      · have hsmul : B.1 = a0 • Bunit.1 := rfl
        rw [hsmul]
        rw [Matrix.rank_smul_of_mem_nonZeroDivisors (Bunit.1)
          (mem_nonZeroDivisors_of_ne_zero ha0)]
        exact hrank_unit
  · -- `dim W = 2`: use the two independent coordinate forms and the
    -- rank-one fibre lemma on `M_{7×5}(K)`.
    have hW2' : Module.finrank K W ≤ 2 := hW2
    have hWdim2 : Module.finrank K W = 2 := by lia
    let bas : Module.Basis (Fin 2) K W :=
      Module.finBasisOfFinrankEq K W hWdim2
    let ell1 : U K →ₗ[K] K := (bas.coord (0 : Fin 2)).comp πUW
    let ell2 : U K →ₗ[K] K := (bas.coord (1 : Fin 2)).comp πUW
    have hell_ind : ∀ a b : K, a • ell1 + b • ell2 = 0 → a = 0 ∧ b = 0 := by
      intro a b hab
      have hpre : ∀ i : Fin 2, ∃ u : U K, piU π u = (bas i : Fin 3 → K) := by
        intro i
        exact LinearMap.mem_range.mp (bas i).2
      obtain ⟨u0, hu0⟩ := hpre 0
      obtain ⟨u1, hu1⟩ := hpre 1
      have hπu0 : πUW u0 = bas 0 := by
        apply Subtype.ext
        change piU π u0 = (bas 0 : Fin 3 → K)
        exact hu0
      have hπu1 : πUW u1 = bas 1 := by
        apply Subtype.ext
        change piU π u1 = (bas 1 : Fin 3 → K)
        exact hu1
      have h01 : bas.coord (0 : Fin 2) (bas 0) = 1 := by
        simp [Module.Basis.coord_apply, Module.Basis.repr_self]
      have h10 : bas.coord (1 : Fin 2) (bas 0) = 0 := by
        simp [Module.Basis.coord_apply, Module.Basis.repr_self]
      have h00 : bas.coord (0 : Fin 2) (bas 1) = 0 := by
        simp [Module.Basis.coord_apply, Module.Basis.repr_self]
      have h11 : bas.coord (1 : Fin 2) (bas 1) = 1 := by
        simp [Module.Basis.coord_apply, Module.Basis.repr_self]
      have ha : a = 0 := by
        have hval := LinearMap.congr_fun hab u0
        simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
          Pi.zero_apply] at hval
        rw [show ell1 u0 = 1 by simp [ell1, hπu0, h01],
          show ell2 u0 = 0 by simp [ell2, hπu0, h10]] at hval
        simpa using hval
      have hb : b = 0 := by
        have hval := LinearMap.congr_fun hab u1
        simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
          Pi.zero_apply] at hval
        rw [show ell1 u1 = 0 by simp [ell1, hπu1, h00],
          show ell2 u1 = 1 by simp [ell2, hπu1, h11]] at hval
        simpa using hval
      exact ⟨ha, hb⟩
    let e : U K ≃ₗ[K] Mat75 K := borderEquiv K
    let l1' : Mat75 K →ₗ[K] K := ell1.comp e.symm.toLinearMap
    let l2' : Mat75 K →ₗ[K] K := ell2.comp e.symm.toLinearMap
    have hl_ind : ∀ a b : K, a • l1' + b • l2' = 0 → a = 0 ∧ b = 0 := by
      intro a b hab
      apply hell_ind a b
      apply LinearMap.ext
      intro B
      have hval := LinearMap.congr_fun hab (e B)
      have hsymm : e.symm (e B) = B := e.symm_apply_apply B
      simpa [l1', l2', hsymm] using hval
    let yW : W := ⟨y, hyW⟩
    let c0 : K := bas.repr yW 0
    let c1 : K := bas.repr yW 1
    obtain ⟨u, v, hu, hv, h1, h2⟩ :=
      Zpd.A4Paper.rank_one_fibre_outer (K := K) (m := 5) (by norm_num)
        l1' l2' hl_ind c0 c1
    let C : Mat75 K := ZpdAffineRankA4.outer (K := K) u v
    let B : U K := e.symm C
    refine ⟨B, ?_, ?_⟩
    · -- `π_U B = y`.
      have hell1B : ell1 B = c0 := by
        have hval := h1
        have hsymm : e.symm C = B := rfl
        simpa [l1', C, hsymm] using hval
      have hell2B : ell2 B = c1 := by
        have hval := h2
        have hsymm : e.symm C = B := rfl
        simpa [l2', C, hsymm] using hval
      have hcoord : ∀ i : Fin 2, bas.coord i (πUW B) = bas.coord i yW := by
        intro i
        fin_cases i
        · change bas.coord (0 : Fin 2) (πUW B) = bas.coord (0 : Fin 2) yW
          rw [Module.Basis.coord_apply, Module.Basis.coord_apply]
          exact hell1B
        · change bas.coord (1 : Fin 2) (πUW B) = bas.coord (1 : Fin 2) yW
          rw [Module.Basis.coord_apply, Module.Basis.coord_apply]
          exact hell2B
      have heqW : πUW B = yW := by
        have hzero : πUW B - yW = 0 := by
          apply (bas.forall_coord_eq_zero_iff).mp
          intro i
          rw [map_sub, hcoord i, sub_self]
        exact sub_eq_zero.mp hzero
      have hval := congrArg Subtype.val heqW
      change piU π B = y at hval
      exact hval
    · -- Rank at most one.
      have hval : B.1 = embed75 K C := rfl
      rw [hval, rank_embed75]
      rw [show C = ZpdAffineRankA4.outer (K := K) u v from rfl]
      rw [ZpdAffineRankA4.rank_outer_eq_one u v hu hv]



/-! ## Lemma `lem:no-rank-one-slice` -/

/-- Lemma `lem:no-rank-one-slice`: the slice `T = {A ∈ K₅ : φ(A) = b_Z}`
contains no matrix of rank at most one. -/
theorem lem_no_rank_one_slice
    (π : VK5 K →ₗ[K] (Fin 3 → K)) (hπ : Function.Surjective π)
    (b : Fin 3 → K)
    (havoid : ∀ M : VK5 K, π M = b → 3 ≤ Matrix.rank M.1) :
    ∀ A : K5 K, slicePhi π A = Submodule.mkQ (imageU π) b →
      2 ≤ Matrix.rank A.1 := by
  intro A hA
  by_contra hnot
  have hAle1 : Matrix.rank A.1 ≤ 1 := by lia
  -- `y = b - π_K(A)` lies in `W = π(U)` because `φ(A) = b_Z`.
  let y : Fin 3 → K := b - piK π A
  have hyW : y ∈ imageU π := by
    have hAk : Submodule.mkQ (imageU π) (piK π A) =
        Submodule.mkQ (imageU π) b := hA
    have hq : Submodule.mkQ (imageU π) y = 0 := by
      change Submodule.mkQ (imageU π) (b - piK π A) = 0
      rw [map_sub, hAk, sub_self]
    exact (mkQ_eq_zero_iff_mem (K := K) (imageU π) y).mp hq
  have hW2 : Module.finrank K (imageU π) ≤ 2 :=
    (prop_reduction (K := K) π hπ b havoid).2.1
  obtain ⟨B, hBpi, hBrank⟩ :=
    exists_rankOne_preimage_U (K := K) π y hyW hW2
  -- The matrix `(A,B)` lies in the fibre `π⁻¹(b)`.
  let M : VK5 K := embedK5 K A + embedU K B
  have hMpi : π M = b := by
    change π (embedK5 K A + embedU K B) = b
    rw [map_add]
    change piK π A + piU π B = b
    rw [hBpi]
    change piK π A + (b - piK π A) = b
    abel
  have h3 := havoid M hMpi
  -- Its rank is at most `rank A + rank B ≤ 2`.
  have hMval : M.1 = concat A.1 (borderLin K B.1) := by
    change lift72 K A.1 + B.1 = concat A.1 (borderLin K B.1)
    conv_lhs => rw [U_eq_embed75_borderLin (K := K) B]
    rw [← concat_eq_lift72_add_embed75]
  have hBborder : Matrix.rank (borderLin K B.1) ≤ 1 := by
    have hBval : B.1 = embed75 K (borderLin K B.1) :=
      U_eq_embed75_borderLin (K := K) B
    rw [← rank_embed75 (K := K) (borderLin K B.1), ← hBval]
    exact hBrank
  have hle := rank_concat_le (K := K) A.1 (borderLin K B.1)
  have hMrank : Matrix.rank M.1 ≤ 2 := by
    rw [hMval]
    lia
  lia

end ZpdAffine.A5
