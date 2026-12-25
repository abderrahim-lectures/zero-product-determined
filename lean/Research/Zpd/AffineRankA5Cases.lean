import Research.Zpd.AffineRankA5Reduction

/-!
# The three slice cases `s = 2, 1, 0` and the main theorem for `A₅`

This module proves Theorem `thm:no-s2`, Theorem `thm:no-s0`, Theorem
`thm:no-s1`, and assembles the exact value `m(A₅) = 40`
(`thm:a5-main`) from `lem:codim-reduction`, `thm:lower`, and
`prop:reduction`.
-/

open Matrix
open scoped BigOperators

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000

namespace ZpdAffine.A5

variable {K : Type*} [Field K]

/-! ## Case `s = 2` -/

/-- Theorem `thm:no-s2`: the case `dim π(U) = 2` is impossible. -/
theorem thm_no_s2
    (π : VK5 K →ₗ[K] (Fin 3 → K)) (hπ : Function.Surjective π)
    (b : Fin 3 → K)
    (havoid : ∀ M : VK5 K, π M = b → 3 ≤ Matrix.rank M.1)
    (hs : Module.finrank K (imageU π) = 2) : False := by
  let W : Submodule K (Fin 3 → K) := imageU π
  let Z := (Fin 3 → K) ⧸ W
  let φ := slicePhi π
  let bZ := Submodule.mkQ W b
  obtain ⟨hbW, hs_le2, hZdim, hbZ, hφsurj, hslice⟩ :=
    prop_reduction (K := K) π hπ b havoid
  have hsW : Module.finrank K W = 2 := hs
  have hZfin : Module.finrank K Z = 1 := by
    rw [hZdim, hsW]
  have hφ_ne : slicePhi π ≠ 0 := by
    intro h0
    obtain ⟨A, hA⟩ := hφsurj bZ
    rw [h0] at hA
    exact hbZ hA.symm
  obtain ⟨r, hrne⟩ :=
    exists_rankOne_apply_ne_zero (K := K) (E := Z) (slicePhi π) hφ_ne
  let R : K5 K := k5RankOneElem (K := K) r
  have hRrank : Matrix.rank R.1 = 1 := by
    change Matrix.rank (k5RankOne (K := K) r) = 1
    exact k5RankOne_rank (K := K) r
  obtain ⟨c, hc⟩ :=
    exists_smul_eq_of_finrank_eq_one (K := K) (V := Z) hZfin hrne bZ
  have hc_ne : c ≠ 0 := by
    intro hc0
    rw [hc0, zero_smul] at hc
    exact hbZ hc.symm
  have hAφ : slicePhi π (c • R) = Submodule.mkQ (imageU π) b := by
    change φ (c • R) = bZ
    rw [map_smul]
    simpa using hc
  have h2 := lem_no_rank_one_slice (K := K) π hπ b havoid (c • R) hAφ
  have hrank : Matrix.rank (c • R).1 = 1 := by
    change Matrix.rank (c • R.1) = 1
    rw [Matrix.rank_smul_of_mem_nonZeroDivisors (R.1)
      (mem_nonZeroDivisors_of_ne_zero hc_ne)]
    exact hRrank
  lia

/-! ## Case `s = 0` -/

/-- Theorem `thm:no-s0`: the case `dim π(U) = 0` is impossible. -/
theorem thm_no_s0
    (π : VK5 K →ₗ[K] (Fin 3 → K)) (hπ : Function.Surjective π)
    (b : Fin 3 → K)
    (havoid : ∀ M : VK5 K, π M = b → 3 ≤ Matrix.rank M.1)
    (hs : Module.finrank K (imageU π) = 0) : False := by
  let W : Submodule K (Fin 3 → K) := imageU π
  let Z := (Fin 3 → K) ⧸ W
  let φ := slicePhi π
  let bZ := Submodule.mkQ W b
  obtain ⟨hbW, hs_le2, hZdim, hbZ, hφsurj, hslice⟩ :=
    prop_reduction (K := K) π hπ b havoid
  obtain ⟨A, hA⟩ := hφsurj bZ
  have hsW : Module.finrank K W = 0 := hs
  have hWbot : W = ⊥ := (Submodule.finrank_eq_zero).mp hsW
  have hq : Submodule.mkQ W (piK π A) = Submodule.mkQ W b := by
    change φ A = bZ at hA
    exact hA
  have hpi_eq : piK π A = b := by
    have hmem : piK π A - b ∈ W := by
      apply (mkQ_eq_zero_iff_mem (K := K) W (piK π A - b)).mp
      rw [map_sub, hq, sub_self]
    rw [hWbot] at hmem
    have hsub : piK π A - b = 0 := by simpa using hmem
    exact sub_eq_zero.mp hsub
  have hMpi : π (embedK5 K A) = b := by
    change piK π A = b
    exact hpi_eq
  have h3 := havoid (embedK5 K A) hMpi
  have hrankle : Matrix.rank (embedK5 K A).1 ≤ 2 := by
    have h1 : Matrix.rank (embedK5 K A).1 ≤ Matrix.rank A.1 := by
      change Matrix.rank (lift72 K A.1) ≤ Matrix.rank A.1
      exact lift72_rank_le (K := K) A.1
    have hw : Matrix.rank A.1 ≤ 2 := by
      simpa using Matrix.rank_le_width A.1
    lia
  lia


/-! ## General helpers for the `s = 1` case -/

/-- A linear functional vanishing on a codimension-one subspace `D` and not
at a point `x ∉ D`. -/
lemma exists_functional_hyperplane {V : Type*} [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {D : Submodule K V} {x : V}
    (hdim : Module.finrank K D + 1 = Module.finrank K V) (hxD : x ∉ D) :
    ∃ L : V →ₗ[K] K, L x ≠ 0 ∧ L.ker = D := by
  obtain ⟨L, hLx, hDle⟩ := Submodule.exists_le_ker_of_notMem (K := K) hxD
  refine ⟨L, hLx, ?_⟩
  -- `L` is surjective because `L x ≠ 0`.
  have hsurj : Function.Surjective L := by
    intro c
    refine ⟨(c * (L x)⁻¹) • x, ?_⟩
    simp only [map_smul, smul_eq_mul, RingHom.id_apply]
    rw [mul_assoc, inv_mul_cancel₀ hLx, mul_one]
  have hrange : Module.finrank K (LinearMap.range L) = 1 := by
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self]
  have h := LinearMap.finrank_range_add_finrank_ker L
  have hker : Module.finrank K (LinearMap.ker L) = Module.finrank K D := by
    lia
  exact (Submodule.eq_of_le_of_finrank_eq hDle hker.symm).symm

/-- The linear span of the carrier `T = pt + D` of an affine subspace not
containing the origin is `D ⊔ span{pt}`. -/
lemma AffSub.span_carrier_eq {V : Type*} [AddCommGroup V] [Module K V]
    (T : AffSub K V) (h0 : (0 : V) ∉ T.carrier) :
    Submodule.span K (T.carrier : Set V) = T.dir ⊔ Submodule.span K {T.pt} := by
  apply le_antisymm
  · rw [Submodule.span_le]
    intro x hx
    have hx' : x - T.pt ∈ T.dir := hx
    have hxeq : x = (x - T.pt) + T.pt := by abel
    rw [hxeq]
    exact Submodule.add_mem_sup hx'
      (Submodule.subset_span (Set.mem_singleton T.pt))
  · apply sup_le
    · intro d hd
      have hcar : T.pt + d ∈ T.carrier := by
        change (T.pt + d) - T.pt ∈ T.dir
        simpa using hd
      have hpt : T.pt ∈ T.carrier := AffSub.pt_mem T
      have hdiff : (T.pt + d) - T.pt ∈ Submodule.span K (T.carrier : Set V) :=
        Submodule.sub_mem _ (Submodule.subset_span hcar) (Submodule.subset_span hpt)
      simpa using hdiff
    · rw [Submodule.span_singleton_le_iff_mem]
      exact Submodule.subset_span (AffSub.pt_mem T)


/-! ## Case `s = 1` -/

/-- Theorem `thm:no-s1`: the case `dim π(U) = 1` is impossible. -/
theorem thm_no_s1
    (π : VK5 K →ₗ[K] (Fin 3 → K)) (hπ : Function.Surjective π)
    (b : Fin 3 → K)
    (havoid : ∀ M : VK5 K, π M = b → 3 ≤ Matrix.rank M.1)
    (hs : Module.finrank K (imageU π) = 1) : False := by
  classical
  obtain ⟨hbW, hs_le2, hZdim, hbZ, hφsurj, hslice⟩ :=
    prop_reduction (K := K) π hπ b havoid
  have hZfin : Module.finrank K ((Fin 3 → K) ⧸ imageU π) = 2 := by
    rw [hZdim, hs]
  -- Step 1: the line `W = π(U)` and its coordinate functional `ell`.
  have hWne : imageU π ≠ ⊥ := by
    intro h
    rw [h] at hs
    simp at hs
  obtain ⟨w0, hw0W, hw0ne⟩ := (Submodule.ne_bot_iff (imageU π)).mp hWne
  have hWspan : imageU π = Submodule.span K {w0} :=
    eq_span_singleton_of_mem_of_finrank_eq_one hs hw0W hw0ne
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
    have hmem : piU π B ∈ imageU π := LinearMap.mem_range_self (piU π) B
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
      change w0 ∈ imageU π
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
  let tau : Submodule K (Vec7 K) :=
    Submodule.span K (Set.range (coeffVec75 l75))
  have htau_ne : tau ≠ ⊥ := by
    intro hbot
    apply hl75_ne
    apply LinearMap.ext
    intro C
    rw [linear_form75_eq_sum l75 C]
    refine Finset.sum_eq_zero ?_
    intro jj hj
    refine Finset.sum_eq_zero ?_
    intro i hi
    have hmem : coeffVec75 l75 jj ∈ tau := Submodule.subset_span ⟨jj, rfl⟩
    rw [hbot, Submodule.mem_bot] at hmem
    have hzero : coeffVec75 l75 jj i = 0 := by
      rw [hmem]; rfl
    rw [hzero, zero_mul]
  -- Step 2: every slice point `A` has its column plane orthogonal to `tau`.
  have horth : ∀ A : K5 K,
      slicePhi π A = Submodule.mkQ (imageU π) b →
      ∀ v ∈ Submodule.span K (Set.range A.1.col),
        ∀ t ∈ tau, (∑ i : Fin 7, t i * v i) = 0 := by
    intro A hA v hvP t ht
    by_contra hne
    have hex : ∃ j0 : Fin 5,
        (∑ i : Fin 7, coeffVec75 l75 j0 i * v i) ≠ 0 := by
      by_contra hnone
      push_neg at hnone
      apply hne
      have hzeroall : ∀ s : Vec7 K, s ∈ tau →
          (∑ i : Fin 7, s i * v i) = 0 := by
        intro s hs_tau
        change s ∈ Submodule.span K (Set.range (coeffVec75 l75)) at hs_tau
        refine Submodule.span_induction
          (p := fun s _ => (∑ i : Fin 7, s i * v i) = 0) ?_ ?_ ?_ ?_ hs_tau
        · intro z hz
          rcases hz with ⟨jj, rfl⟩
          exact hnone jj
        · simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero]
        · intro x y hx hy hx0 hy0
          simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, hx0, hy0, add_zero]
        · intro c x hx hx0
          calc
            (∑ i : Fin 7, (c • x) i * v i) = c * ∑ i : Fin 7, x i * v i := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl ?_
              intro i hi
              simp only [Pi.smul_apply, smul_eq_mul]
              ring
            _ = 0 := by rw [hx0, mul_zero]
      exact hzeroall t ht
    obtain ⟨j0, hj0⟩ := hex
    -- `y = b - π_K(A)` lies in `W`.
    let yA : Fin 3 → K := b - piK π A
    have hyW : yA ∈ imageU π := by
      have hq : Submodule.mkQ (imageU π) yA = 0 := by
        have hAK : Submodule.mkQ (imageU π) (piK π A) =
            Submodule.mkQ (imageU π) b := by
          change slicePhi π A = Submodule.mkQ (imageU π) b at hA
          exact hA
        change Submodule.mkQ (imageU π) (b - piK π A) = 0
        rw [map_sub, hAK, sub_self]
      exact (mkQ_eq_zero_iff_mem (K := K) (imageU π) yA).mp hq
    have hy_span : yA ∈ Submodule.span K {w0} := by
      rw [← hWspan]
      exact hyW
    obtain ⟨cy, hcy⟩ := Submodule.mem_span_singleton.mp hy_span
    let dval : K := ∑ i : Fin 7, coeffVec75 l75 j0 i * v i
    let cscale : K := cy * dval⁻¹
    let C : Mat75 K := Matrix.of fun i jj => if jj = j0 then cscale * v i else 0
    have hCval : l75 C = cy := by
      rw [linear_form75_eq_sum l75 C]
      rw [Finset.sum_eq_single j0]
      · have hsum : (∑ i : Fin 7, coeffVec75 l75 j0 i * C i j0) =
            cscale * dval := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl ?_
          intro i hi
          simp only [C, Matrix.of_apply, if_true]
          change coeffVec75 l75 j0 i * (cscale * v i) =
            cscale * (coeffVec75 l75 j0 i * v i)
          ring
        rw [hsum]
        dsimp [cscale]
        rw [mul_assoc, inv_mul_cancel₀ hj0, mul_one]
      · intro jj hj hne
        refine Finset.sum_eq_zero ?_
        intro i hi
        simp [C, hne]
      · intro h
        simp at h
    have hCcols : ∀ k : Fin 5,
        C.col k ∈ Submodule.span K (Set.range A.1.col) := by
      intro k
      by_cases hk : k = j0
      · subst hk
        have hcol : C.col k = cscale • v := by
          funext i
          simp [Matrix.col_apply, C, Pi.smul_apply]
        rw [hcol]
        exact Submodule.smul_mem _ _ hvP
      · have hcol : C.col k = 0 := by
          funext i
          simp [Matrix.col_apply, C, hk]
        rw [hcol]
        exact Submodule.zero_mem _
    let B : U K := e.symm C
    have hpiUB : piU π B = yA := by
      have hellB : ell B = cy := by
        change ell (e.symm C) = cy
        exact hCval
      calc
        piU π B = ell B • w0 := hpiU_rep B
        _ = cy • w0 := by rw [hellB]
        _ = yA := hcy
    let M : VK5 K := embedK5 K A + embedU K B
    have hMpi : π M = b := by
      change π (embedK5 K A + embedU K B) = b
      rw [map_add]
      change piK π A + piU π B = b
      rw [hpiUB]
      change piK π A + (b - piK π A) = b
      abel
    have h3 := havoid M hMpi
    have hMval : M.1 = concat A.1 (borderLin K B.1) := by
      change lift72 K A.1 + B.1 = concat A.1 (borderLin K B.1)
      conv_lhs => rw [U_eq_embed75_borderLin (K := K) B]
      rw [← concat_eq_lift72_add_embed75]
    have hcolspan : Submodule.span K (Set.range M.1.col) ≤
        Submodule.span K (Set.range A.1.col) := by
      rw [Submodule.span_le]
      rintro _ ⟨col, rfl⟩
      by_cases hjlt : (col : ℕ) < 2
      · have hcol : M.1.col col = A.1.col ⟨col, hjlt⟩ := by
          funext i
          rw [Matrix.col_apply, Matrix.col_apply, hMval]
          simp [concat_apply, hjlt]
        rw [hcol]
        exact Submodule.subset_span ⟨⟨col, hjlt⟩, rfl⟩
      · have hcol : M.1.col col = C.col ⟨(col : ℕ) - 2, by lia⟩ := by
          funext i
          rw [Matrix.col_apply, Matrix.col_apply, hMval]
          have hnot : ¬ (col : ℕ) < 2 := hjlt
          rw [concat_apply, dif_neg hnot]
          change B.1 i ⟨((col : ℕ) - 2) + 2, by lia⟩ =
            C i ⟨(col : ℕ) - 2, by lia⟩
          have hidx : (⟨((col : ℕ) - 2) + 2, by lia⟩ : Fin 7) = col := by
            apply Fin.ext
            simp only [Fin.val_mk]
            lia
          rw [hidx]
          have hBval : B.1 = embed75 K C := rfl
          rw [hBval, embed75_apply]
          have hle : ¬ (col : ℕ) ≤ 1 := by lia
          simp [hle]
        rw [hcol]
        exact hCcols ⟨(col : ℕ) - 2, by lia⟩
    have hPle2 : Module.finrank K (Submodule.span K (Set.range A.1.col)) ≤ 2 := by
      rw [Matrix.finrank_span_range_col A.1]
      simpa using Matrix.rank_le_width A.1
    have hrankle : Module.finrank K (Submodule.span K (Set.range M.1.col)) ≤ 2 :=
      (Submodule.finrank_mono hcolspan).trans hPle2
    have hMrank : Matrix.rank M.1 ≤ 2 := by
      rw [← Matrix.finrank_span_range_col M.1]
      exact hrankle
    lia
  -- Step 3: `A ∈ E_τ` for every slice point; the span of `T` lies in `E_τ`.
  have hT_Etau : ∀ A : K5 K,
      slicePhi π A = Submodule.mkQ (imageU π) b → A.1 ∈ Etau K tau := by
    intro A hA
    refine ⟨A.2, ?_⟩
    intro t ht
    constructor
    · have hmem : A.1.col (0 : Fin 2) ∈ Submodule.span K (Set.range A.1.col) :=
        Submodule.subset_span ⟨0, rfl⟩
      have hval := horth A hA (A.1.col 0) hmem t ht
      simpa [Matrix.col_apply] using hval
    · have hmem : A.1.col (1 : Fin 2) ∈ Submodule.span K (Set.range A.1.col) :=
        Submodule.subset_span ⟨1, rfl⟩
      have hval := horth A hA (A.1.col 1) hmem t ht
      simpa [Matrix.col_apply] using hval
  obtain ⟨T, hTcarrier, hTnonempty, hTdim, hTzero⟩ := hslice
  have hTdim7 : T.dim = 7 := by
    rw [hTdim, hZfin]
  have hTdir : Module.finrank K T.dir = 7 := hTdim7
  have hptnotD : T.pt ∉ T.dir := by
    intro hmem
    apply hTzero
    change (0 : K5 K) - T.pt ∈ T.dir
    have hneg : -T.pt ∈ T.dir := T.dir.neg_mem hmem
    simpa using hneg
  have hspanK5 : Submodule.span K (T.carrier : Set (K5 K)) =
      T.dir ⊔ Submodule.span K {T.pt} :=
    AffSub.span_carrier_eq (K := K) T hTzero
  have hspanfin : Module.finrank K (Submodule.span K (T.carrier : Set (K5 K))) = 8 := by
    rw [hspanK5, Submodule.finrank_sup_span_singleton (K := K) (p := T.dir) (v := T.pt) hptnotD]
    rw [hTdir]
  let N : Submodule K (Mat72 K) :=
    (Submodule.span K (T.carrier : Set (K5 K))).map (K5 K).subtype
  have hNfin : Module.finrank K N = 8 := by
    change Module.finrank K ((Submodule.span K (T.carrier : Set (K5 K))).map
      (K5 K).subtype) = 8
    rw [Submodule.finrank_map_subtype_eq, hspanfin]
  have hNle : N ≤ Etau K tau := by
    intro M hM
    change M ∈ (Submodule.span K (T.carrier : Set (K5 K))).map
      (K5 K).subtype at hM
    obtain ⟨A, hAspan, rfl⟩ := Submodule.mem_map.mp hM
    have hgen : ∀ B : K5 K, B ∈ T.carrier → B.1 ∈ Etau K tau := by
      intro B hB
      apply hT_Etau B
      have hB' := hB
      rw [hTcarrier] at hB'
      change slicePhi π B = Submodule.mkQ (imageU π) b at hB'
      exact hB'
    have hsub : Submodule.span K (T.carrier : Set (K5 K)) ≤
        (Etau K tau).comap (K5 K).subtype := by
      rw [Submodule.span_le]
      intro B hB
      exact hgen B hB
    exact hsub hAspan
  have hEtau_ge8 : 8 ≤ Module.finrank K (Etau K tau) := by
    rw [← hNfin]
    exact Submodule.finrank_mono hNle
  have hEtau_le8 := etau_finrank_le_eight (K := K) htau_ne
  have hEtau8 : Module.finrank K (Etau K tau) = 8 := by lia
  obtain ⟨t, htne, htau_span, h2, h3, h5, h6⟩ :=
    etau_finrank_eq_eight_imp (K := K) htau_ne hEtau8
  have hRankOneSpan :=
    span_rankOne_Etau_of_exceptional (K := K) htau_span h2 h3 h5 h6
  -- Step 4: a hyperplane functional on `H = E_τ`, and the slice is one fibre.
  let H : Submodule K (Mat72 K) := Etau K tau
  have hHfin : Module.finrank K H = 8 := hEtau8
  have hTsub : ∀ A : K5 K, A ∈ T.carrier → A.1 ∈ H := by
    intro A hA
    apply hT_Etau A
    have hA' := hA
    rw [hTcarrier] at hA'
    change slicePhi π A = Submodule.mkQ (imageU π) b at hA'
    exact hA'
  have hDmem : ∀ d : T.dir, d.1.1 ∈ H := by
    intro d
    have hcar : T.pt + d.1 ∈ T.carrier := by
      change (T.pt + d.1) - T.pt ∈ T.dir
      simpa using d.2
    have hA := hTsub (T.pt + d.1) hcar
    have hpt := hTsub T.pt (AffSub.pt_mem T)
    have hsub := H.sub_mem hA hpt
    simpa using hsub
  let ιD : T.dir →ₗ[K] H :=
    { toFun := fun d => ⟨d.1.1, hDmem d⟩
      map_add' := by
        intro d1 d2
        apply Subtype.ext
        rfl
      map_smul' := by
        intro c d
        apply Subtype.ext
        rfl }
  have hιD_inj : Function.Injective ιD := by
    intro d1 d2 hd
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun y : H => (y : Mat72 K)) hd
  let Dimg : Submodule K H := LinearMap.range ιD
  have hDimg_fin : Module.finrank K Dimg = 7 := by
    rw [LinearMap.finrank_range_of_inj hιD_inj]
    exact hTdir
  have hptH : T.pt.1 ∈ H := hTsub T.pt (AffSub.pt_mem T)
  let x : H := ⟨T.pt.1, hptH⟩
  have hxD : x ∉ Dimg := by
    intro hx
    obtain ⟨d, hd⟩ := hx
    have hdval : d.1.1 = T.pt.1 := by
      have h := congrArg (fun y : H => (y : Mat72 K)) hd
      simpa [ιD, x] using h
    have hd1 : d.1 = T.pt := Subtype.ext hdval
    have hptD : T.pt ∈ T.dir := by
      rw [← hd1]
      exact d.2
    apply hTzero
    change (0 : K5 K) - T.pt ∈ T.dir
    have hneg : -T.pt ∈ T.dir := T.dir.neg_mem hptD
    simpa using hneg
  have hdimD : Module.finrank K Dimg + 1 = Module.finrank K H := by
    rw [hDimg_fin, hHfin]
  obtain ⟨L, hLx, hLker⟩ :=
    exists_functional_hyperplane (K := K) hdimD hxD
  have hLne : L ≠ 0 := by
    intro h0
    apply hLx
    rw [h0]
    rfl
  let c : K := L x
  have hc_ne : c ≠ 0 := hLx
  have hL_iff : ∀ y : H, L y = c ↔
      ∃ A : K5 K, slicePhi π A = Submodule.mkQ (imageU π) b ∧ A.1 = y.1 := by
    intro y
    constructor
    · intro hLy
      have hdiff : y - x ∈ L.ker := by
        rw [LinearMap.mem_ker, map_sub, hLy]
        change c - c = 0
        rw [sub_self]
      rw [hLker] at hdiff
      obtain ⟨d, hd⟩ := hdiff
      refine ⟨T.pt + d.1, ?_, ?_⟩
      · have hcar : T.pt + d.1 ∈ T.carrier := by
          change (T.pt + d.1) - T.pt ∈ T.dir
          simpa using d.2
        have hcar' := hcar
        rw [hTcarrier] at hcar'
        change slicePhi π (T.pt + d.1) = Submodule.mkQ (imageU π) b at hcar'
        exact hcar'
      · have hdval : d.1.1 = y.1 - x.1 := by
          have h := congrArg (fun z : H => (z : Mat72 K)) hd
          simpa [ιD] using h
        change (T.pt + d.1).1 = y.1
        rw [show (T.pt + d.1).1 = T.pt.1 + d.1.1 from rfl, hdval]
        change T.pt.1 + (y.1 - T.pt.1) = y.1
        abel
    · rintro ⟨A, hAφ, hAy⟩
      have hcar : A ∈ T.carrier := by
        rw [hTcarrier]
        change slicePhi π A = Submodule.mkQ (imageU π) b
        exact hAφ
      have hdiffD : A - T.pt ∈ T.dir := hcar
      let d : T.dir := ⟨A - T.pt, hdiffD⟩
      have hιd : ιD d = y - x := by
        apply Subtype.ext
        change (A - T.pt).1 = y.1 - T.pt.1
        change A.1 - T.pt.1 = y.1 - T.pt.1
        rw [hAy]
      have hmem : y - x ∈ L.ker := by
        rw [hLker]
        exact ⟨d, hιd⟩
      have hz : L (y - x) = 0 := by
        simpa [LinearMap.mem_ker] using hmem
      rw [map_sub, sub_eq_zero] at hz
      exact hz
  -- Step 5: `L` is nonzero on some rank-one element of `E_τ`, contradicting
  -- `lem:no-rank-one-slice`.
  let S_H : Submodule K H := Submodule.span K {y : H | IsRankOne K y.1}
  have hmapH : S_H.map H.subtype = H := by
    apply le_antisymm
    · intro M hM
      obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.mp hM
      exact y.2
    · change Etau K tau ≤ S_H.map H.subtype
      rw [← hRankOneSpan]
      rw [Submodule.span_le]
      rintro M ⟨hMH, hR⟩
      exact Submodule.mem_map.mpr
        ⟨⟨M, hMH⟩, Submodule.subset_span hR, rfl⟩
  have hSHfin : Module.finrank K S_H = Module.finrank K H := by
    have h := Submodule.finrank_map_subtype_eq H S_H
    rw [hmapH] at h
    exact h.symm
  have hStop : S_H = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [hSHfin]
  have hexR : ∃ R : H, IsRankOne K R.1 ∧ L R ≠ 0 := by
    by_contra hnone
    push_neg at hnone
    apply hLne
    apply LinearMap.ext
    intro y
    have hyS : y ∈ S_H := by
      rw [hStop]
      exact Submodule.mem_top
    have hzero : ∀ z ∈ S_H, L z = 0 := by
      intro z hz
      refine Submodule.span_induction (p := fun z _ => L z = 0) ?_ ?_ ?_ ?_ hz
      · intro w hw
        exact hnone w hw
      · exact map_zero L
      · intro u v hu hv hu0 hv0
        rw [map_add, hu0, hv0, add_zero]
      · intro a u hu hu0
        rw [map_smul, hu0, smul_zero]
    exact hzero y hyS
  obtain ⟨R, hRis, hLR⟩ := hexR
  let s : K := c * (L R)⁻¹
  let R' : H := s • R
  have hLR' : L R' = c := by
    change L (s • R) = c
    rw [map_smul, smul_eq_mul]
    dsimp [s]
    rw [mul_assoc, inv_mul_cancel₀ hLR, mul_one]
  have hR'is : IsRankOne K R'.1 := by
    obtain ⟨u, v, huv⟩ := hRis
    refine ⟨fun i => s * u i, v, ?_⟩
    change (s • R).1 = Matrix.of (fun i j => (s * u i) * v j)
    have hsmul : (s • R).1 = s • R.1 := rfl
    rw [hsmul, huv]
    ext i j
    simp [Matrix.smul_apply, mul_assoc]
  obtain ⟨A, hAφ, hAval⟩ := (hL_iff R').mp hLR'
  have h2' := lem_no_rank_one_slice (K := K) π hπ b havoid A hAφ
  have hrankle : Matrix.rank A.1 ≤ 1 := by
    rw [hAval]
    exact hR'is.rank_le_one
  lia


/-! ## Main theorem `m(A₅) = 40` -/

/-- Every codimension-three affine subspace of `V_{K₅}` meets the rank-`≤ 2`
locus. -/
theorem exists_rank_le_two_of_codim_three
    (S : AffSub K (Mat7 K))
    (hSV : ∀ M ∈ S.carrier, M ∈ VK5 K)
    (hcodim : Module.finrank K (VK5 K) - S.dim = 3) :
    ∃ M ∈ S.carrier, Matrix.rank M ≤ 2 := by
  classical
  by_contra hnone
  push_neg at hnone
  have hlarge : ∀ M ∈ S.carrier, 3 ≤ Matrix.rank M := by
    intro M hM
    have h := hnone M hM
    lia
  have hptV : S.pt ∈ VK5 K := hSV S.pt (AffSub.pt_mem S)
  have hdirV : ∀ d ∈ S.dir, d ∈ VK5 K := by
    intro d hd
    have hcar : S.pt + d ∈ S.carrier := by
      change (S.pt + d) - S.pt ∈ S.dir
      simpa using hd
    have hmem := hSV (S.pt + d) hcar
    have hsub := (VK5 K).sub_mem hmem hptV
    simpa using hsub
  let Dsub : Submodule K (VK5 K) :=
    { carrier := {M : VK5 K | M.1 ∈ S.dir}
      zero_mem' := S.dir.zero_mem
      add_mem' := by
        intro x y hx hy
        exact S.dir.add_mem hx hy
      smul_mem' := by
        intro c x hx
        exact S.dir.smul_mem c hx }
  let eD : S.dir ≃ₗ[K] Dsub :=
    { toFun := fun d => ⟨⟨d.1, hdirV d.1 d.2⟩, d.2⟩
      invFun := fun M => ⟨M.1.1, M.2⟩
      left_inv := by
        intro d
        apply Subtype.ext
        rfl
      right_inv := by
        intro M
        apply Subtype.ext
        apply Subtype.ext
        rfl
      map_add' := by
        intro d1 d2
        apply Subtype.ext
        rfl
      map_smul' := by
        intro c d
        apply Subtype.ext
        rfl }
  have hDfin : Module.finrank K Dsub = S.dim := by
    rw [← LinearEquiv.finrank_eq eD]
    rfl
  have h44 : Module.finrank K (VK5 K) = 44 := finrank_VK5 K
  have hSdim_le : S.dim ≤ Module.finrank K (VK5 K) := by
    rw [← hDfin]
    exact Submodule.finrank_le Dsub
  have hSdim : S.dim = 41 := by lia
  have hDfin41 : Module.finrank K Dsub = 41 := by rw [hDfin, hSdim]
  have hquot : Module.finrank K ((VK5 K) ⧸ Dsub) = 3 := by
    have h := Submodule.finrank_quotient_add_finrank (R := K) (M := VK5 K) Dsub
    rw [h44, hDfin41] at h
    lia
  let bq : Module.Basis (Fin 3) K ((VK5 K) ⧸ Dsub) :=
    Module.finBasisOfFinrankEq K ((VK5 K) ⧸ Dsub) hquot
  let quotEquiv : ((VK5 K) ⧸ Dsub) ≃ₗ[K] (Fin 3 → K) := bq.equivFun
  let π : VK5 K →ₗ[K] (Fin 3 → K) :=
    quotEquiv.toLinearMap.comp (Submodule.mkQ Dsub)
  have hπker : LinearMap.ker π = Dsub := by
    ext M
    rw [LinearMap.mem_ker]
    constructor
    · intro hM
      have hmk0 : Submodule.mkQ Dsub M = 0 := by
        apply quotEquiv.injective
        simpa [π] using hM
      exact (mkQ_eq_zero_iff_mem (K := K) Dsub M).mp hmk0
    · intro hM
      have hmk0 : Submodule.mkQ Dsub M = 0 :=
        (mkQ_eq_zero_iff_mem (K := K) Dsub M).mpr hM
      change quotEquiv (Submodule.mkQ Dsub M) = 0
      rw [hmk0, map_zero]
  have hπsurj : Function.Surjective π := by
    intro z
    obtain ⟨q, hq⟩ := quotEquiv.surjective z
    obtain ⟨M, hM⟩ := (Submodule.mkQ_surjective (p := Dsub)) q
    refine ⟨M, ?_⟩
    change quotEquiv (Submodule.mkQ Dsub M) = z
    rw [hM, hq]
  let bpt : Fin 3 → K := π ⟨S.pt, hptV⟩
  have havoid : ∀ M : VK5 K, π M = bpt → 3 ≤ Matrix.rank M.1 := by
    intro M hM
    have hmemker : M - ⟨S.pt, hptV⟩ ∈ LinearMap.ker π := by
      rw [LinearMap.mem_ker, map_sub, hM]
      change bpt - bpt = 0
      rw [sub_self]
    have hD : M - ⟨S.pt, hptV⟩ ∈ Dsub := by
      rwa [← hπker]
    have hdir : M.1 - S.pt ∈ S.dir := by
      change (M - ⟨S.pt, hptV⟩).1 ∈ S.dir at hD
      simpa using hD
    have hcar : M.1 ∈ S.carrier := hdir
    exact hlarge M.1 hcar
  have hred := prop_reduction (K := K) π hπsurj bpt havoid
  have hs_le2 : Module.finrank K (imageU π) ≤ 2 := hred.2.1
  have hs_cases : Module.finrank K (imageU π) = 0 ∨
      Module.finrank K (imageU π) = 1 ∨ Module.finrank K (imageU π) = 2 := by
    lia
  rcases hs_cases with h0 | h1 | h2
  · exact thm_no_s0 (K := K) π hπsurj bpt havoid h0
  · exact thm_no_s1 (K := K) π hπsurj bpt havoid h1
  · exact thm_no_s2 (K := K) π hπsurj bpt havoid h2

/-- Theorem `thm:a5-main`: for every field `K`, `m(A₅) = 40`. -/
theorem thm_a5_main : mA5 K = 40 := by
  apply mA5_eq_40_of_codim_hit K
  intro S hSV hcodim
  exact exists_rank_le_two_of_codim_three (K := K) S hSV hcodim

end ZpdAffine.A5
