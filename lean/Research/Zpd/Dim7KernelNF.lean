import Research.Zpd.Dim7Alg
import Research.Zpd.Dim7Kernels
import Research.Zpd.Dim7LeftRight
import Research.Zpd.Dim7Indep
import Research.Zpd.Dim7Certificates
import Research.Zpd.Dim7Bridge
import Research.Zpd.Dim7Layer
import Research.Zpd.Dim7ModelMain

/-!
# Theorem `thm:kernels`: left-right normal forms of multiplication kernels

This self-contained module proves, over an arbitrary field `K`:
* the decomposition-independent kernel slice `Zpd.Dim7.Indep.kernelSub`;
* for every one of the thirteen explicit `Alg7` models, the left-right normal
  form `KA, KAp, KApp, KB, KC` of `kernelSub` for *every* decomposition and
  every choice of bases of `X1`, `Y1`;
* transport of these normal forms along algebra isomorphisms `IsIso A (model)`;
* the resulting class-dependent table of Theorem `thm:kernels` (conditional only
  on the classification disjunction of Theorem `thm:nilpotent`/`thm:nonnilpotent`).
-/




open Zpd.Dim7
open scoped BigOperators
open Matrix

namespace ZpdDim7KernelNF

variable {K : Type*} [Field K]

lemma indep_annL_eq (A : Alg7 K) : Zpd.Dim7.Indep.annL A = AnnL A := by ext x; rfl
lemma indep_annR_eq (A : Alg7 K) : Zpd.Dim7.Indep.annR A = AnnR A := by ext x; rfl

lemma linInd_bvec : LinearIndependent K (bvec (K := K)) := by
  have h := (Pi.basisFun K (Fin 7)).linearIndependent
  convert h using 2
  ext i
  simp only [Pi.basisFun_apply, bvec]

lemma linInd_sum_elim_bvec {m n : ℕ} (f : Fin m → Fin 7) (g : Fin n → Fin 7)
    (h : Function.Injective (Sum.elim f g)) :
    LinearIndependent K (Sum.elim (fun i => bvec (K := K) (f i))
      (fun j => bvec (K := K) (g j))) := by
  have hcomp := (linInd_bvec (K := K)).comp (Sum.elim f g) h
  convert hcomp using 2
  ext p
  cases p <;> rfl

noncomputable def spanBasis {n : ℕ} (v : Fin n → V7 K) (hv : LinearIndependent K v) :
    Module.Basis (Fin n) K (Submodule.span K (Set.range v)) := by
  let b : Fin n → Submodule.span K (Set.range v) :=
    fun i => ⟨v i, Submodule.subset_span ⟨i, rfl⟩⟩
  have hb : LinearIndependent K b := by
    rw [linearIndependent_iff']
    intro s g hg i hi
    have hval := congrArg (fun z : Submodule.span K (Set.range v) => (z : V7 K)) hg
    have hsum : ∑ x ∈ s, g x • v x = 0 := by
      simpa only [b, Submodule.coe_sum, Submodule.coe_smul_of_tower, Submodule.coe_zero] using hval
    exact (linearIndependent_iff'.mp hv) s g hsum i hi
  refine basisOfLinearIndependentOfCardEqFinrank' (K := K) (b := b) hb ?_
  rw [Fintype.card_fin]
  simpa using (finrank_span_eq_card hv).symm

@[simp] lemma spanBasis_apply {n : ℕ} (v : Fin n → V7 K) (hv : LinearIndependent K v)
    (i : Fin n) :
    ((spanBasis v hv i : Submodule.span K (Set.range v)) : V7 K) = v i := by
  simp only [spanBasis, coe_basisOfLinearIndependentOfCardEqFinrank']

lemma isCompl_span_elim {m n : ℕ} (hmn : m + n = 7) (v : Fin m → V7 K) (w : Fin n → V7 K)
    (hv : LinearIndependent K (Sum.elim v w)) :
    IsCompl (Submodule.span K (Set.range v)) (Submodule.span K (Set.range w)) := by
  have hspan : Submodule.span K (Set.range (Sum.elim v w)) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_span_eq_card hv]
    simp only [Fintype.card_sum, Fintype.card_fin, hmn, finrank_V7]
  have hc := hv.isCompl_span_image hspan
    (Set.isCompl_range_inl_range_inr (α := Fin m) (β := Fin n))
  have hl : (Sum.elim v w '' Set.range (Sum.inl : Fin m → Fin m ⊕ Fin n)) =
      Set.range v := by
    rw [← Set.range_comp]
    rfl
  have hr : (Sum.elim v w '' Set.range (Sum.inr : Fin n → Fin m ⊕ Fin n)) =
      Set.range w := by
    rw [← Set.range_comp]
    rfl
  simpa [hl, hr] using hc

noncomputable def mkDecompOfFamilies (A : Alg7 K)
    (X1v : Fin 3 → V7 K) (X0v : Fin 4 → V7 K)
    (Y1v : Fin 3 → V7 K) (Y0v : Fin 4 → V7 K)
    (hX : LinearIndependent K (Sum.elim X1v X0v))
    (hY : LinearIndependent K (Sum.elim Y1v Y0v))
    (hX0 : ∀ j, X0v j ∈ AnnL A) (hY0 : ∀ j, Y0v j ∈ AnnR A) :
    Zpd.Dim7.Indep.Decomp A := by
  have hX1lin : LinearIndependent K X1v := hX.comp Sum.inl Sum.inl_injective
  have hX0lin : LinearIndependent K X0v := hX.comp Sum.inr Sum.inr_injective
  have hY1lin : LinearIndependent K Y1v := hY.comp Sum.inl Sum.inl_injective
  have hY0lin : LinearIndependent K Y0v := hY.comp Sum.inr Sum.inr_injective
  refine
    { X1 := Submodule.span K (Set.range X1v)
      X0 := Submodule.span K (Set.range X0v)
      Y1 := Submodule.span K (Set.range Y1v)
      Y0 := Submodule.span K (Set.range Y0v)
      hX := isCompl_span_elim (by norm_num) X1v X0v hX
      hY := isCompl_span_elim (by norm_num) Y1v Y0v hY
      hX0 := ?_
      hY0 := ?_
      hX1 := by simpa using finrank_span_eq_card hX1lin
      hY1 := by simpa using finrank_span_eq_card hY1lin }
  · rw [Submodule.span_le]
    rintro z ⟨j, rfl⟩
    rw [indep_annL_eq]
    exact hX0 j
  · rw [Submodule.span_le]
    rintro z ⟨j, rfl⟩
    rw [indep_annR_eq]
    exact hY0 j

lemma betaMat_eq_beta6 (A : Alg7 K) (D : Zpd.Dim7.Indep.Decomp A)
    (bX : Module.Basis (Fin 3) K D.X1) (bY : Module.Basis (Fin 3) K D.Y1)
    (xv yv : Fin 3 → V7 K)
    (hx : ∀ i, ((bX i : D.X1) : V7 K) = xv i)
    (hy : ∀ i, ((bY i : D.Y1) : V7 K) = yv i) :
    Zpd.Dim7.Indep.betaMat A D bX bY =
      ZpdDim7Cert.beta6 A (xv 0) (xv 1) (xv 2) (yv 0) (yv 1) (yv 2) := by
  apply LinearMap.ext
  intro M
  change (∑ i : Fin 3, ∑ j : Fin 3, M i j • A.mul ((bX i : D.X1) : V7 K)
      ((bY j : D.Y1) : V7 K)) =
    M 0 0 • A.mul (xv 0) (yv 0) + M 0 1 • A.mul (xv 0) (yv 1) +
      M 0 2 • A.mul (xv 0) (yv 2) + M 1 0 • A.mul (xv 1) (yv 0) +
      M 1 1 • A.mul (xv 1) (yv 1) + M 1 2 • A.mul (xv 1) (yv 2) +
      M 2 0 • A.mul (xv 2) (yv 0) + M 2 1 • A.mul (xv 2) (yv 1) +
      M 2 2 • A.mul (xv 2) (yv 2)
  simp only [Fin.sum_univ_three]
  rw [hx 0, hx 1, hx 2, hy 0, hy 1, hy 2]
  ac_rfl

noncomputable def subMapEquiv (e : V7 K ≃ₗ[K] V7 K) (U : Submodule K (V7 K)) :
    U ≃ₗ[K] (U.map e.toLinearMap) where
  toFun x := ⟨e x.1, ⟨x.1, x.2, rfl⟩⟩
  invFun y := ⟨e.symm y.1, by
    rcases y.2 with ⟨x, hx, hxeq⟩
    have : e.symm y.1 = x := by
      rw [← hxeq]
      exact e.symm_apply_apply x
    rw [this]; exact hx⟩
  map_add' x y := Subtype.ext (e.map_add x.1 y.1)
  map_smul' c x := Subtype.ext (e.map_smul c x.1)
  left_inv x := Subtype.ext (e.symm_apply_apply x.1)
  right_inv y := Subtype.ext (e.apply_symm_apply y.1)

@[simp] lemma subMapEquiv_coe (e : V7 K ≃ₗ[K] V7 K) (U : Submodule K (V7 K))
    (x : U) : ((subMapEquiv e U x : U.map e.toLinearMap) : V7 K) = e x.1 := rfl

noncomputable def mapDecomp (e : V7 K ≃ₗ[K] V7 K) {A B : Alg7 K}
    (he : ∀ x y : V7 K, e (A.mul x y) = B.mul (e x) (e y))
    (D : Zpd.Dim7.Indep.Decomp A) : Zpd.Dim7.Indep.Decomp B := by
  have hAnnL : ∀ x, x ∈ AnnL A → e x ∈ AnnL B := by
    intro x hx
    rw [mem_AnnL] at hx ⊢
    intro y
    have hxy := hx (e.symm y)
    calc B.mul (e x) y = B.mul (e x) (e (e.symm y)) := by rw [e.apply_symm_apply]
      _ = e (A.mul x (e.symm y)) := (he x (e.symm y)).symm
      _ = e 0 := by rw [hxy]
      _ = 0 := map_zero e
  have hAnnR : ∀ x, x ∈ AnnR A → e x ∈ AnnR B := by
    intro x hx
    rw [mem_AnnR] at hx ⊢
    intro y
    have hxy := hx (e.symm y)
    calc B.mul y (e x) = B.mul (e (e.symm y)) (e x) := by rw [e.apply_symm_apply]
      _ = e (A.mul (e.symm y) x) := (he (e.symm y) x).symm
      _ = e 0 := by rw [hxy]
      _ = 0 := map_zero e
  refine
    { X1 := D.X1.map e.toLinearMap
      X0 := D.X0.map e.toLinearMap
      Y1 := D.Y1.map e.toLinearMap
      Y0 := D.Y0.map e.toLinearMap
      hX := Submodule.isCompl_map e D.hX
      hY := Submodule.isCompl_map e D.hY
      hX0 := ?_
      hY0 := ?_
      hX1 := ?_
      hY1 := ?_ }
  · intro z hz
    rcases hz with ⟨x, hx, rfl⟩
    exact hAnnL x (D.hX0 hx)
  · intro z hz
    rcases hz with ⟨x, hx, rfl⟩
    exact hAnnR x (D.hY0 hx)
  · rw [LinearEquiv.finrank_map_eq]
    exact D.hX1
  · rw [LinearEquiv.finrank_map_eq]
    exact D.hY1

lemma kernelSub_mapDecomp (e : V7 K ≃ₗ[K] V7 K) {A B : Alg7 K}
    (he : ∀ x y : V7 K, e (A.mul x y) = B.mul (e x) (e y))
    (D : Zpd.Dim7.Indep.Decomp A)
    (bX : Module.Basis (Fin 3) K D.X1) (bY : Module.Basis (Fin 3) K D.Y1) :
    Zpd.Dim7.Indep.kernelSub A D bX bY =
      Zpd.Dim7.Indep.kernelSub B (mapDecomp e he D)
        (bX.map (subMapEquiv e D.X1)) (bY.map (subMapEquiv e D.Y1)) := by
  ext M
  rw [Zpd.Dim7.Indep.mem_kernelSub, Zpd.Dim7.Indep.mem_kernelSub]
  have hbeta : Zpd.Dim7.Indep.betaMat B (mapDecomp e he D)
        (bX.map (subMapEquiv e D.X1)) (bY.map (subMapEquiv e D.Y1)) M =
      e (Zpd.Dim7.Indep.betaMat A D bX bY M) := by
    simp only [Zpd.Dim7.Indep.betaMat_apply, map_sum, map_smul]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    change M i j • B.mul (e ((bX i : D.X1) : V7 K)) (e ((bY j : D.Y1) : V7 K)) =
      M i j • e (A.mul ((bX i : D.X1) : V7 K) ((bY j : D.Y1) : V7 K))
    rw [he]
  rw [hbeta]
  exact e.map_eq_zero_iff.symm


noncomputable def adapt1 (e : V7 K ≃ₗ[K] V7 K) : Fin 3 → V7 K :=
  fun i => e (bvec (Fin.castLE (by norm_num : 3 ≤ 7) i))

noncomputable def adapt0 (e : V7 K ≃ₗ[K] V7 K) : Fin 4 → V7 K :=
  fun j => e (bvec (Fin.natAdd 3 j))

lemma linInd_coord_split :
    LinearIndependent K (Sum.elim
      (fun i : Fin 3 => bvec (K := K) (Fin.castLE (by norm_num : 3 ≤ 7) i))
      (fun j : Fin 4 => bvec (K := K) (Fin.natAdd 3 j))) := by
  let f : Fin 3 ⊕ Fin 4 → Fin 7 := fun p =>
    Fin.cast (by norm_num : 3 + 4 = 7) (finSumFinEquiv p)
  have hf : Function.Injective f :=
    (Fin.cast_injective (by norm_num : 3 + 4 = 7)).comp finSumFinEquiv.injective
  have h := (linInd_bvec (K := K)).comp f hf
  convert h using 2
  ext p
  cases p with
  | inl i => rfl
  | inr j => rfl

lemma linInd_adapted (e : V7 K ≃ₗ[K] V7 K) :
    LinearIndependent K (Sum.elim (adapt1 e) (adapt0 e)) := by
  have h := (linInd_coord_split (K := K)).map' e.toLinearMap (by
    rw [LinearMap.ker_eq_bot]
    exact e.injective)
  convert h using 2
  ext p
  cases p <;> rfl

noncomputable def decompFromAdapted (A : Alg7 K) (bX bY : V7 K ≃ₗ[K] V7 K)
    (hX0 : ∀ i : Fin 7, 3 ≤ i.val → bX (bvec i) ∈ AnnL A)
    (hY0 : ∀ i : Fin 7, 3 ≤ i.val → bY (bvec i) ∈ AnnR A) :
    Zpd.Dim7.Indep.Decomp A := by
  refine mkDecompOfFamilies A (adapt1 bX) (adapt0 bX) (adapt1 bY) (adapt0 bY)
    (linInd_adapted bX) (linInd_adapted bY) ?_ ?_
  · intro j
    exact hX0 (Fin.natAdd 3 j) (by
      rw [Fin.val_natAdd]
      exact Nat.le_add_right 3 (j : ℕ))
  · intro j
    exact hY0 (Fin.natAdd 3 j) (by
      rw [Fin.val_natAdd]
      exact Nat.le_add_right 3 (j : ℕ))

noncomputable def adaptedBasis (e : V7 K ≃ₗ[K] V7 K) :
    Module.Basis (Fin 3) K (Submodule.span K (Set.range (adapt1 e))) :=
  spanBasis (adapt1 e) ((linInd_adapted e).comp Sum.inl Sum.inl_injective)

@[simp] lemma adaptedBasis_apply (e : V7 K ≃ₗ[K] V7 K) (i : Fin 3) :
    ((adaptedBasis e i : Submodule.span K (Set.range (adapt1 e))) : V7 K) =
      e (bvec (Fin.castLE (by norm_num : 3 ≤ 7) i)) := by
  rw [adaptedBasis]
  exact spanBasis_apply (adapt1 e) _ i

noncomputable def adaptedBasisY (e : V7 K ≃ₗ[K] V7 K) :
    Module.Basis (Fin 3) K (Submodule.span K (Set.range (adapt1 e))) :=
  adaptedBasis e

lemma adaptedBasisY_apply (e : V7 K ≃ₗ[K] V7 K) (i : Fin 3) :
    ((adaptedBasisY e i : Submodule.span K (Set.range (adapt1 e))) : V7 K) =
      e (bvec (Fin.castLE (by norm_num : 3 ≤ 7) i)) :=
  adaptedBasis_apply e i

lemma exists_indepDecomp_of_inDecompClass {A : Alg7 K} (h : InDecompClass A) :
    Nonempty (Zpd.Dim7.Indep.Decomp A) := by
  rcases h with ⟨hA2, X1, X0, Y1, Y0, hX, hY, hX0, hY0, hX1, hY1⟩
  refine ⟨{
    X1 := X1,
    X0 := X0,
    Y1 := Y1,
    Y0 := Y0,
    hX := hX,
    hY := hY,
    hX0 := ?_,
    hY0 := ?_,
    hX1 := hX1,
    hY1 := hY1 }⟩
  · intro z hz
    rw [indep_annL_eq]
    exact hX0 hz
  · intro z hz
    rw [indep_annR_eq]
    exact hY0 hz

end ZpdDim7KernelNF



set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1200000

open Zpd.Dim7
open scoped BigOperators

namespace ZpdDim7KernelNF

noncomputable section

variable {K : Type*} [Field K]

lemma kernelSub_eq_ker_beta6 (A : Alg7 K) (D : Zpd.Dim7.Indep.Decomp A)
    (bX : Module.Basis (Fin 3) K D.X1) (bY : Module.Basis (Fin 3) K D.Y1)
    (xv yv : Fin 3 → V7 K)
    (hx : ∀ i, ((bX i : D.X1) : V7 K) = xv i)
    (hy : ∀ i, ((bY i : D.Y1) : V7 K) = yv i) :
    Zpd.Dim7.Indep.kernelSub A D bX bY =
      LinearMap.ker (ZpdDim7Cert.beta6 A (xv 0) (xv 1) (xv 2) (yv 0) (yv 1) (yv 2)) := by
  show LinearMap.ker (Zpd.Dim7.Indep.betaMat A D bX bY) = _
  rw [betaMat_eq_beta6 A D bX bY xv yv hx hy]


/-! ## Generic model-level kernel normal form -/

lemma kernelSub_decompFromAdapted_eq (A : Alg7 K) (bX bY : V7 K ≃ₗ[K] V7 K)
    (hX0 : ∀ i : Fin 7, 3 ≤ i.val → bX (bvec i) ∈ AnnL A)
    (hY0 : ∀ i : Fin 7, 3 ≤ i.val → bY (bvec i) ∈ AnnR A)
    (x0 x1 x2 y0 y1 y2 : V7 K)
    (hx0 : bX (bvec 0) = x0) (hx1 : bX (bvec 1) = x1) (hx2 : bX (bvec 2) = x2)
    (hy0 : bY (bvec 0) = y0) (hy1 : bY (bvec 1) = y1) (hy2 : bY (bvec 2) = y2) :
    Zpd.Dim7.Indep.kernelSub A (decompFromAdapted A bX bY hX0 hY0)
        (adaptedBasis bX) (adaptedBasis bY) =
      LinearMap.ker (ZpdDim7Cert.beta6 A x0 x1 x2 y0 y1 y2) := by
  have h := kernelSub_eq_ker_beta6 A (decompFromAdapted A bX bY hX0 hY0)
    (adaptedBasis bX) (adaptedBasis bY) (adapt1 bX) (adapt1 bY)
    (fun i => adaptedBasis_apply bX i)
    (fun i => adaptedBasis_apply bY i)
  rw [h]
  have hx0' : adapt1 bX 0 = x0 := by
    change bX (bvec 0) = x0
    exact hx0
  have hx1' : adapt1 bX 1 = x1 := by
    change bX (bvec 1) = x1
    exact hx1
  have hx2' : adapt1 bX 2 = x2 := by
    change bX (bvec 2) = x2
    exact hx2
  have hy0' : adapt1 bY 0 = y0 := by
    change bY (bvec 0) = y0
    exact hy0
  have hy1' : adapt1 bY 1 = y1 := by
    change bY (bvec 1) = y1
    exact hy1
  have hy2' : adapt1 bY 2 = y2 := by
    change bY (bvec 2) = y2
    exact hy2
  rw [hx0', hx1', hx2', hy0', hy1', hy2']

lemma kernelSub_normal_form_of_cert (A : Alg7 K) (Dcert : Zpd.Dim7.Indep.Decomp A)
    (bXcert : Module.Basis (Fin 3) K Dcert.X1)
    (bYcert : Module.Basis (Fin 3) K Dcert.Y1)
    (N : Submodule K (ZpdDim7.M3 K))
    (hcert : ZpdDim7.LeftRightEquiv (K := K) N
      (Zpd.Dim7.Indep.kernelSub A Dcert bXcert bYcert)) :
    ∀ (D : Zpd.Dim7.Indep.Decomp A)
      (bX : Module.Basis (Fin 3) K D.X1) (bY : Module.Basis (Fin 3) K D.Y1),
      ZpdDim7.LeftRightEquiv (K := K) N (Zpd.Dim7.Indep.kernelSub A D bX bY) := by
  intro D bX bY
  have hD := Zpd.Dim7.Indep.decomp_kernel_leftRightEquiv A Dcert D
    bXcert bYcert bX bY
  exact Zpd.Dim7.Indep.leftRightEquiv_trans hcert
    (Zpd.Dim7.Indep.leftRightEquiv_symm hD)

/-! ## The thirteen models -/


/-! ### Model `R2` -/

abbrev decompR2 : Zpd.Dim7.Indep.Decomp (R2 (K := K)) :=
  decompFromAdapted (R2 (K := K)) (ZpdDim7ModelMain.bX_R2 (K := K))
    (ZpdDim7ModelMain.bY_R2 (K := K))
    (ZpdDim7ModelMain.hX0_R2 (K := K)) (ZpdDim7ModelMain.hY0_R2 (K := K))

abbrev bXcertR2 : Module.Basis (Fin 3) K (decompR2 (K := K)).X1 :=
  adaptedBasis (ZpdDim7ModelMain.bX_R2 (K := K))

abbrev bYcertR2 : Module.Basis (Fin 3) K (decompR2 (K := K)).Y1 :=
  adaptedBasis (ZpdDim7ModelMain.bY_R2 (K := K))

lemma kernelSub_decompR2_eq :
    Zpd.Dim7.Indep.kernelSub (R2 (K := K)) (decompR2 (K := K))
        (bXcertR2 (K := K)) (bYcertR2 (K := K)) =
      LinearMap.ker (ZpdDim7Cert.beta6 (R2 (K := K))
        (bvec (K := K) 0) (bvec (K := K) 3) (bvec (K := K) 4)
        (bvec (K := K) 0) (bvec (K := K) 1) (bvec (K := K) 2)) :=
  kernelSub_decompFromAdapted_eq (R2 (K := K))
    (ZpdDim7ModelMain.bX_R2 (K := K)) (ZpdDim7ModelMain.bY_R2 (K := K))
    (ZpdDim7ModelMain.hX0_R2 (K := K)) (ZpdDim7ModelMain.hY0_R2 (K := K))
    (bvec (K := K) 0) (bvec (K := K) 3) (bvec (K := K) 4) (bvec (K := K) 0) (bvec (K := K) 1) (bvec (K := K) 2)
    (ZpdDim7ModelMain.bX_R2_0 (K := K))
    (ZpdDim7ModelMain.bX_R2_1 (K := K))
    (ZpdDim7ModelMain.bX_R2_2 (K := K))
    (ZpdDim7ModelMain.bY_R2_0 (K := K))
    (ZpdDim7ModelMain.bY_R2_1 (K := K))
    (ZpdDim7ModelMain.bY_R2_2 (K := K))

lemma R2_kernelSub_normal_form :
    ∀ (D : Zpd.Dim7.Indep.Decomp (R2 (K := K)))
      (bX : Module.Basis (Fin 3) K D.X1) (bY : Module.Basis (Fin 3) K D.Y1),
      ZpdDim7.LeftRightEquiv (K := K) (ZpdDim7.KA (K := K))
        (Zpd.Dim7.Indep.kernelSub (R2 (K := K)) D bX bY) := by
  apply kernelSub_normal_form_of_cert (R2 (K := K)) (decompR2 (K := K))
    (bXcertR2 (K := K)) (bYcertR2 (K := K)) (ZpdDim7.KA (K := K))
  rw [kernelSub_decompR2_eq]

  exact ZpdDim7ModelMain.lr_of_eq (K := K) (ZpdDim7Cert.kernel_R2_from_alg7 (K := K))

theorem kernelSub_R2_of_iso {A : Alg7 K}
    (h : IsIso A (R2 (K := K))) :
    ∀ (D : Zpd.Dim7.Indep.Decomp A)
      (bX : Module.Basis (Fin 3) K D.X1) (bY : Module.Basis (Fin 3) K D.Y1),
      ZpdDim7.LeftRightEquiv (K := K) (ZpdDim7.KA (K := K))
        (Zpd.Dim7.Indep.kernelSub A D bX bY) := by
  intro D bX bY
  rcases h with ⟨e, he⟩
  rw [kernelSub_mapDecomp e he D bX bY]
  exact R2_kernelSub_normal_form (K := K) (mapDecomp e he D) _ _


/-! ### Model `R3a` -/

abbrev decompR3a : Zpd.Dim7.Indep.Decomp (R3a (K := K)) :=
  decompFromAdapted (R3a (K := K)) (ZpdDim7ModelMain.bX_R3a (K := K))
    (ZpdDim7ModelMain.bY_R3a (K := K))
    (ZpdDim7ModelMain.hX0_R3a (K := K)) (ZpdDim7ModelMain.hY0_R3a (K := K))

abbrev bXcertR3a : Module.Basis (Fin 3) K (decompR3a (K := K)).X1 :=
  adaptedBasis (ZpdDim7ModelMain.bX_R3a (K := K))

abbrev bYcertR3a : Module.Basis (Fin 3) K (decompR3a (K := K)).Y1 :=
  adaptedBasis (ZpdDim7ModelMain.bY_R3a (K := K))

lemma kernelSub_decompR3a_eq :
    Zpd.Dim7.Indep.kernelSub (R3a (K := K)) (decompR3a (K := K))
        (bXcertR3a (K := K)) (bYcertR3a (K := K)) =
      LinearMap.ker (ZpdDim7Cert.beta6 (R3a (K := K))
        (bvec (K := K) 0) (bvec (K := K) 1) (bvec (K := K) 3)
        (bvec (K := K) 0) (bvec (K := K) 1) (bvec (K := K) 2)) :=
  kernelSub_decompFromAdapted_eq (R3a (K := K))
    (ZpdDim7ModelMain.bX_R3a (K := K)) (ZpdDim7ModelMain.bY_R3a (K := K))
    (ZpdDim7ModelMain.hX0_R3a (K := K)) (ZpdDim7ModelMain.hY0_R3a (K := K))
    (bvec (K := K) 0) (bvec (K := K) 1) (bvec (K := K) 3) (bvec (K := K) 0) (bvec (K := K) 1) (bvec (K := K) 2)
    (ZpdDim7ModelMain.bX_R3a_0 (K := K))
    (ZpdDim7ModelMain.bX_R3a_1 (K := K))
    (ZpdDim7ModelMain.bX_R3a_2 (K := K))
    (ZpdDim7ModelMain.bY_R3a_0 (K := K))
    (ZpdDim7ModelMain.bY_R3a_1 (K := K))
    (ZpdDim7ModelMain.bY_R3a_2 (K := K))

lemma R3a_kernelSub_normal_form :
    ∀ (D : Zpd.Dim7.Indep.Decomp (R3a (K := K)))
      (bX : Module.Basis (Fin 3) K D.X1) (bY : Module.Basis (Fin 3) K D.Y1),
      ZpdDim7.LeftRightEquiv (K := K) (ZpdDim7.KB (K := K))
        (Zpd.Dim7.Indep.kernelSub (R3a (K := K)) D bX bY) := by
  apply kernelSub_normal_form_of_cert (R3a (K := K)) (decompR3a (K := K))
    (bXcertR3a (K := K)) (bYcertR3a (K := K)) (ZpdDim7.KB (K := K))
  rw [kernelSub_decompR3a_eq]

  exact ZpdDim7Cert.kernel_R3a_from_alg7 (K := K)

theorem kernelSub_R3a_of_iso {A : Alg7 K}
    (h : IsIso A (R3a (K := K))) :
    ∀ (D : Zpd.Dim7.Indep.Decomp A)
      (bX : Module.Basis (Fin 3) K D.X1) (bY : Module.Basis (Fin 3) K D.Y1),
      ZpdDim7.LeftRightEquiv (K := K) (ZpdDim7.KB (K := K))
        (Zpd.Dim7.Indep.kernelSub A D bX bY) := by
  intro D bX bY
  rcases h with ⟨e, he⟩
  rw [kernelSub_mapDecomp e he D bX bY]
  exact R3a_kernelSub_normal_form (K := K) (mapDecomp e he D) _ _


/-! ### Model `R3b` -/

abbrev decompR3b : Zpd.Dim7.Indep.Decomp (R3b (K := K)) :=
  decompFromAdapted (R3b (K := K)) (ZpdDim7ModelMain.bX_R3b (K := K))
    (ZpdDim7ModelMain.bY_R3b (K := K))
    (ZpdDim7ModelMain.hX0_R3b (K := K)) (ZpdDim7ModelMain.hY0_R3b (K := K))

abbrev bXcertR3b : Module.Basis (Fin 3) K (decompR3b (K := K)).X1 :=
  adaptedBasis (ZpdDim7ModelMain.bX_R3b (K := K))

abbrev bYcertR3b : Module.Basis (Fin 3) K (decompR3b (K := K)).Y1 :=
  adaptedBasis (ZpdDim7ModelMain.bY_R3b (K := K))

lemma kernelSub_decompR3b_eq :
    Zpd.Dim7.Indep.kernelSub (R3b (K := K)) (decompR3b (K := K))
        (bXcertR3b (K := K)) (bYcertR3b (K := K)) =
      LinearMap.ker (ZpdDim7Cert.beta6 (R3b (K := K))
        (bvec (K := K) 0) (bvec (K := K) 2) (bvec (K := K) 3)
        (bvec (K := K) 0) (bvec (K := K) 1) (bvec (K := K) 6)) :=
  kernelSub_decompFromAdapted_eq (R3b (K := K))
    (ZpdDim7ModelMain.bX_R3b (K := K)) (ZpdDim7ModelMain.bY_R3b (K := K))
    (ZpdDim7ModelMain.hX0_R3b (K := K)) (ZpdDim7ModelMain.hY0_R3b (K := K))
    (bvec (K := K) 0) (bvec (K := K) 2) (bvec (K := K) 3) (bvec (K := K) 0) (bvec (K := K) 1) (bvec (K := K) 6)
    (ZpdDim7ModelMain.bX_R3b_0 (K := K))
    (ZpdDim7ModelMain.bX_R3b_1 (K := K))
    (ZpdDim7ModelMain.bX_R3b_2 (K := K))
    (ZpdDim7ModelMain.bY_R3b_0 (K := K))
    (ZpdDim7ModelMain.bY_R3b_1 (K := K))
    (ZpdDim7ModelMain.bY_R3b_2 (K := K))

lemma R3b_kernelSub_normal_form :
    ∀ (D : Zpd.Dim7.Indep.Decomp (R3b (K := K)))
      (bX : Module.Basis (Fin 3) K D.X1) (bY : Module.Basis (Fin 3) K D.Y1),
      ZpdDim7.LeftRightEquiv (K := K) (ZpdDim7.KAp (K := K))
        (Zpd.Dim7.Indep.kernelSub (R3b (K := K)) D bX bY) := by
  apply kernelSub_normal_form_of_cert (R3b (K := K)) (decompR3b (K := K))
    (bXcertR3b (K := K)) (bYcertR3b (K := K)) (ZpdDim7.KAp (K := K))
  rw [kernelSub_decompR3b_eq]

  exact ZpdDim7ModelMain.lr_of_eq (K := K) (ZpdDim7Cert.kernel_R3b_from_alg7 (K := K))

theorem kernelSub_R3b_of_iso {A : Alg7 K}
    (h : IsIso A (R3b (K := K))) :
    ∀ (D : Zpd.Dim7.Indep.Decomp A)
      (bX : Module.Basis (Fin 3) K D.X1) (bY : Module.Basis (Fin 3) K D.Y1),
      ZpdDim7.LeftRightEquiv (K := K) (ZpdDim7.KAp (K := K))
        (Zpd.Dim7.Indep.kernelSub A D bX bY) := by
  intro D bX bY
  rcases h with ⟨e, he⟩
  rw [kernelSub_mapDecomp e he D bX bY]
  exact R3b_kernelSub_normal_form (K := K) (mapDecomp e he D) _ _


/-! ### Model `R3c` -/

abbrev decompR3c : Zpd.Dim7.Indep.Decomp (R3c (K := K)) :=
  decompFromAdapted (R3c (K := K)) (ZpdDim7ModelMain.bX_R3c (K := K))
    (ZpdDim7ModelMain.bY_R3c (K := K))
    (ZpdDim7ModelMain.hX0_R3c (K := K)) (ZpdDim7ModelMain.hY0_R3c (K := K))

abbrev bXcertR3c : Module.Basis (Fin 3) K (decompR3c (K := K)).X1 :=
  adaptedBasis (ZpdDim7ModelMain.bX_R3c (K := K))

abbrev bYcertR3c : Module.Basis (Fin 3) K (decompR3c (K := K)).Y1 :=
  adaptedBasis (ZpdDim7ModelMain.bY_R3c (K := K))

lemma kernelSub_decompR3c_eq :
    Zpd.Dim7.Indep.kernelSub (R3c (K := K)) (decompR3c (K := K))
        (bXcertR3c (K := K)) (bYcertR3c (K := K)) =
      LinearMap.ker (ZpdDim7Cert.beta6 (R3c (K := K))
        (bvec (K := K) 0) (bvec (K := K) 3) (bvec (K := K) 6)
        (bvec (K := K) 0) (bvec (K := K) 1) (bvec (K := K) 2)) :=
  kernelSub_decompFromAdapted_eq (R3c (K := K))
    (ZpdDim7ModelMain.bX_R3c (K := K)) (ZpdDim7ModelMain.bY_R3c (K := K))
    (ZpdDim7ModelMain.hX0_R3c (K := K)) (ZpdDim7ModelMain.hY0_R3c (K := K))
    (bvec (K := K) 0) (bvec (K := K) 3) (bvec (K := K) 6) (bvec (K := K) 0) (bvec (K := K) 1) (bvec (K := K) 2)
    (ZpdDim7ModelMain.bX_R3c_0 (K := K))
    (ZpdDim7ModelMain.bX_R3c_1 (K := K))
    (ZpdDim7ModelMain.bX_R3c_2 (K := K))
    (ZpdDim7ModelMain.bY_R3c_0 (K := K))
    (ZpdDim7ModelMain.bY_R3c_1 (K := K))
    (ZpdDim7ModelMain.bY_R3c_2 (K := K))

lemma R3c_kernelSub_normal_form :
    ∀ (D : Zpd.Dim7.Indep.Decomp (R3c (K := K)))
      (bX : Module.Basis (Fin 3) K D.X1) (bY : Module.Basis (Fin 3) K D.Y1),
      ZpdDim7.LeftRightEquiv (K := K) (ZpdDim7.KApp (K := K))
        (Zpd.Dim7.Indep.kernelSub (R3c (K := K)) D bX bY) := by
  apply kernelSub_normal_form_of_cert (R3c (K := K)) (decompR3c (K := K))
    (bXcertR3c (K := K)) (bYcertR3c (K := K)) (ZpdDim7.KApp (K := K))
  rw [kernelSub_decompR3c_eq]

  exact ZpdDim7ModelMain.lr_of_eq (K := K) (ZpdDim7Cert.kernel_R3c_from_alg7 (K := K))

theorem kernelSub_R3c_of_iso {A : Alg7 K}
    (h : IsIso A (R3c (K := K))) :
    ∀ (D : Zpd.Dim7.Indep.Decomp A)
      (bX : Module.Basis (Fin 3) K D.X1) (bY : Module.Basis (Fin 3) K D.Y1),
      ZpdDim7.LeftRightEquiv (K := K) (ZpdDim7.KApp (K := K))
        (Zpd.Dim7.Indep.kernelSub A D bX bY) := by
  intro D bX bY
  rcases h with ⟨e, he⟩
  rw [kernelSub_mapDecomp e he D bX bY]
  exact R3c_kernelSub_normal_form (K := K) (mapDecomp e he D) _ _


/-! ### Model `R3d` -/

abbrev decompR3d : Zpd.Dim7.Indep.Decomp (R3d (K := K)) :=
  decompFromAdapted (R3d (K := K)) (ZpdDim7ModelMain.bX_R3d (K := K))
    (ZpdDim7ModelMain.bY_R3d (K := K))
    (ZpdDim7ModelMain.hX0_R3d (K := K)) (ZpdDim7ModelMain.hY0_R3d (K := K))

abbrev bXcertR3d : Module.Basis (Fin 3) K (decompR3d (K := K)).X1 :=
  adaptedBasis (ZpdDim7ModelMain.bX_R3d (K := K))

abbrev bYcertR3d : Module.Basis (Fin 3) K (decompR3d (K := K)).Y1 :=
  adaptedBasis (ZpdDim7ModelMain.bY_R3d (K := K))

lemma kernelSub_decompR3d_eq :
    Zpd.Dim7.Indep.kernelSub (R3d (K := K)) (decompR3d (K := K))
        (bXcertR3d (K := K)) (bYcertR3d (K := K)) =
      LinearMap.ker (ZpdDim7Cert.beta6 (R3d (K := K))
        (bvec (K := K) 0) (bvec (K := K) 1) (bvec (K := K) 3)
        (bvec (K := K) 0) (bvec (K := K) 1) (bvec (K := K) 2)) :=
  kernelSub_decompFromAdapted_eq (R3d (K := K))
    (ZpdDim7ModelMain.bX_R3d (K := K)) (ZpdDim7ModelMain.bY_R3d (K := K))
    (ZpdDim7ModelMain.hX0_R3d (K := K)) (ZpdDim7ModelMain.hY0_R3d (K := K))
    (bvec (K := K) 0) (bvec (K := K) 1) (bvec (K := K) 3) (bvec (K := K) 0) (bvec (K := K) 1) (bvec (K := K) 2)
    (ZpdDim7ModelMain.bX_R3d_0 (K := K))
    (ZpdDim7ModelMain.bX_R3d_1 (K := K))
    (ZpdDim7ModelMain.bX_R3d_2 (K := K))
    (ZpdDim7ModelMain.bY_R3d_0 (K := K))
    (ZpdDim7ModelMain.bY_R3d_1 (K := K))
    (ZpdDim7ModelMain.bY_R3d_2 (K := K))

lemma R3d_kernelSub_normal_form :
    ∀ (D : Zpd.Dim7.Indep.Decomp (R3d (K := K)))
      (bX : Module.Basis (Fin 3) K D.X1) (bY : Module.Basis (Fin 3) K D.Y1),
      ZpdDim7.LeftRightEquiv (K := K) (ZpdDim7.KC (K := K))
        (Zpd.Dim7.Indep.kernelSub (R3d (K := K)) D bX bY) := by
  apply kernelSub_normal_form_of_cert (R3d (K := K)) (decompR3d (K := K))
    (bXcertR3d (K := K)) (bYcertR3d (K := K)) (ZpdDim7.KC (K := K))
  rw [kernelSub_decompR3d_eq]

  exact ZpdDim7Cert.kernel_R3d_from_alg7 (K := K)

theorem kernelSub_R3d_of_iso {A : Alg7 K}
    (h : IsIso A (R3d (K := K))) :
    ∀ (D : Zpd.Dim7.Indep.Decomp A)
      (bX : Module.Basis (Fin 3) K D.X1) (bY : Module.Basis (Fin 3) K D.Y1),
      ZpdDim7.LeftRightEquiv (K := K) (ZpdDim7.KC (K := K))
        (Zpd.Dim7.Indep.kernelSub A D bX bY) := by
  intro D bX bY
  rcases h with ⟨e, he⟩
  rw [kernelSub_mapDecomp e he D bX bY]
  exact R3d_kernelSub_normal_form (K := K) (mapDecomp e he D) _ _


/-! ### Model `R4i` -/

abbrev decompR4i : Zpd.Dim7.Indep.Decomp (R4i (K := K)) :=
  decompFromAdapted (R4i (K := K)) (ZpdDim7ModelMain.bX_R4i (K := K))
    (ZpdDim7ModelMain.bY_R4i (K := K))
    (ZpdDim7ModelMain.hX0_R4i (K := K)) (ZpdDim7ModelMain.hY0_R4i (K := K))

abbrev bXcertR4i : Module.Basis (Fin 3) K (decompR4i (K := K)).X1 :=
  adaptedBasis (ZpdDim7ModelMain.bX_R4i (K := K))

abbrev bYcertR4i : Module.Basis (Fin 3) K (decompR4i (K := K)).Y1 :=
  adaptedBasis (ZpdDim7ModelMain.bY_R4i (K := K))

lemma kernelSub_decompR4i_eq :
    Zpd.Dim7.Indep.kernelSub (R4i (K := K)) (decompR4i (K := K))
        (bXcertR4i (K := K)) (bYcertR4i (K := K)) =
      LinearMap.ker (ZpdDim7Cert.beta6 (R4i (K := K))
        (bvec (K := K) 0) (bvec (K := K) 2) (bvec (K := K) 3)
        (bvec (K := K) 0) (bvec (K := K) 1) (bvec (K := K) 4)) :=
  kernelSub_decompFromAdapted_eq (R4i (K := K))
    (ZpdDim7ModelMain.bX_R4i (K := K)) (ZpdDim7ModelMain.bY_R4i (K := K))
    (ZpdDim7ModelMain.hX0_R4i (K := K)) (ZpdDim7ModelMain.hY0_R4i (K := K))
    (bvec (K := K) 0) (bvec (K := K) 2) (bvec (K := K) 3) (bvec (K := K) 0) (bvec (K := K) 1) (bvec (K := K) 4)
    (ZpdDim7ModelMain.bX_R4i_0 (K := K))
    (ZpdDim7ModelMain.bX_R4i_1 (K := K))
    (ZpdDim7ModelMain.bX_R4i_2 (K := K))
    (ZpdDim7ModelMain.bY_R4i_0 (K := K))
    (ZpdDim7ModelMain.bY_R4i_1 (K := K))
    (ZpdDim7ModelMain.bY_R4i_2 (K := K))

lemma R4i_kernelSub_normal_form :
    ∀ (D : Zpd.Dim7.Indep.Decomp (R4i (K := K)))
      (bX : Module.Basis (Fin 3) K D.X1) (bY : Module.Basis (Fin 3) K D.Y1),
      ZpdDim7.LeftRightEquiv (K := K) (ZpdDim7.KB (K := K))
        (Zpd.Dim7.Indep.kernelSub (R4i (K := K)) D bX bY) := by
  apply kernelSub_normal_form_of_cert (R4i (K := K)) (decompR4i (K := K))
    (bXcertR4i (K := K)) (bYcertR4i (K := K)) (ZpdDim7.KB (K := K))
  rw [kernelSub_decompR4i_eq]

  exact ZpdDim7Cert.kernel_R4i_from_alg7 (K := K)

theorem kernelSub_R4i_of_iso {A : Alg7 K}
    (h : IsIso A (R4i (K := K))) :
    ∀ (D : Zpd.Dim7.Indep.Decomp A)
      (bX : Module.Basis (Fin 3) K D.X1) (bY : Module.Basis (Fin 3) K D.Y1),
      ZpdDim7.LeftRightEquiv (K := K) (ZpdDim7.KB (K := K))
        (Zpd.Dim7.Indep.kernelSub A D bX bY) := by
  intro D bX bY
  rcases h with ⟨e, he⟩
  rw [kernelSub_mapDecomp e he D bX bY]
  exact R4i_kernelSub_normal_form (K := K) (mapDecomp e he D) _ _


/-! ### Model `R4p` -/

abbrev decompR4p : Zpd.Dim7.Indep.Decomp (R4p (K := K)) :=
  decompFromAdapted (R4p (K := K)) (ZpdDim7ModelMain.bX_R4p (K := K))
    (ZpdDim7ModelMain.bY_R4p (K := K))
    (ZpdDim7ModelMain.hX0_R4p (K := K)) (ZpdDim7ModelMain.hY0_R4p (K := K))

abbrev bXcertR4p : Module.Basis (Fin 3) K (decompR4p (K := K)).X1 :=
  adaptedBasis (ZpdDim7ModelMain.bX_R4p (K := K))

abbrev bYcertR4p : Module.Basis (Fin 3) K (decompR4p (K := K)).Y1 :=
  adaptedBasis (ZpdDim7ModelMain.bY_R4p (K := K))

lemma kernelSub_decompR4p_eq :
    Zpd.Dim7.Indep.kernelSub (R4p (K := K)) (decompR4p (K := K))
        (bXcertR4p (K := K)) (bYcertR4p (K := K)) =
      LinearMap.ker (ZpdDim7Cert.beta6 (R4p (K := K))
        (bvec (K := K) 0) (bvec (K := K) 2) (bvec (K := K) 3)
        (bvec (K := K) 0) (bvec (K := K) 1) (bvec (K := K) 3)) :=
  kernelSub_decompFromAdapted_eq (R4p (K := K))
    (ZpdDim7ModelMain.bX_R4p (K := K)) (ZpdDim7ModelMain.bY_R4p (K := K))
    (ZpdDim7ModelMain.hX0_R4p (K := K)) (ZpdDim7ModelMain.hY0_R4p (K := K))
    (bvec (K := K) 0) (bvec (K := K) 2) (bvec (K := K) 3) (bvec (K := K) 0) (bvec (K := K) 1) (bvec (K := K) 3)
    (ZpdDim7ModelMain.bX_R4p_0 (K := K))
    (ZpdDim7ModelMain.bX_R4p_1 (K := K))
    (ZpdDim7ModelMain.bX_R4p_2 (K := K))
    (ZpdDim7ModelMain.bY_R4p_0 (K := K))
    (ZpdDim7ModelMain.bY_R4p_1 (K := K))
    (ZpdDim7ModelMain.bY_R4p_2 (K := K))

lemma R4p_kernelSub_normal_form :
    ∀ (D : Zpd.Dim7.Indep.Decomp (R4p (K := K)))
      (bX : Module.Basis (Fin 3) K D.X1) (bY : Module.Basis (Fin 3) K D.Y1),
      ZpdDim7.LeftRightEquiv (K := K) (ZpdDim7.KB (K := K))
        (Zpd.Dim7.Indep.kernelSub (R4p (K := K)) D bX bY) := by
  apply kernelSub_normal_form_of_cert (R4p (K := K)) (decompR4p (K := K))
    (bXcertR4p (K := K)) (bYcertR4p (K := K)) (ZpdDim7.KB (K := K))
  rw [kernelSub_decompR4p_eq]

  exact ZpdDim7Cert.kernel_R4p_from_alg7 (K := K)

theorem kernelSub_R4p_of_iso {A : Alg7 K}
    (h : IsIso A (R4p (K := K))) :
    ∀ (D : Zpd.Dim7.Indep.Decomp A)
      (bX : Module.Basis (Fin 3) K D.X1) (bY : Module.Basis (Fin 3) K D.Y1),
      ZpdDim7.LeftRightEquiv (K := K) (ZpdDim7.KB (K := K))
        (Zpd.Dim7.Indep.kernelSub A D bX bY) := by
  intro D bX bY
  rcases h with ⟨e, he⟩
  rw [kernelSub_mapDecomp e he D bX bY]
  exact R4p_kernelSub_normal_form (K := K) (mapDecomp e he D) _ _


/-! ### Model `R6` -/

abbrev decompR6 : Zpd.Dim7.Indep.Decomp (R6 (K := K)) :=
  decompFromAdapted (R6 (K := K)) (ZpdDim7ModelMain.bX_R6 (K := K))
    (ZpdDim7ModelMain.bY_R6 (K := K))
    (ZpdDim7ModelMain.hX0_R6 (K := K)) (ZpdDim7ModelMain.hY0_R6 (K := K))

abbrev bXcertR6 : Module.Basis (Fin 3) K (decompR6 (K := K)).X1 :=
  adaptedBasis (ZpdDim7ModelMain.bX_R6 (K := K))

abbrev bYcertR6 : Module.Basis (Fin 3) K (decompR6 (K := K)).Y1 :=
  adaptedBasis (ZpdDim7ModelMain.bY_R6 (K := K))

lemma kernelSub_decompR6_eq :
    Zpd.Dim7.Indep.kernelSub (R6 (K := K)) (decompR6 (K := K))
        (bXcertR6 (K := K)) (bYcertR6 (K := K)) =
      LinearMap.ker (ZpdDim7Cert.beta6 (R6 (K := K))
        (bvec (K := K) 0) (bvec (K := K) 1) (bvec (K := K) 2)
        (bvec (K := K) 0) (bvec (K := K) 1) (bvec (K := K) 2)) :=
  kernelSub_decompFromAdapted_eq (R6 (K := K))
    (ZpdDim7ModelMain.bX_R6 (K := K)) (ZpdDim7ModelMain.bY_R6 (K := K))
    (ZpdDim7ModelMain.hX0_R6 (K := K)) (ZpdDim7ModelMain.hY0_R6 (K := K))
    (bvec (K := K) 0) (bvec (K := K) 1) (bvec (K := K) 2) (bvec (K := K) 0) (bvec (K := K) 1) (bvec (K := K) 2)
    (ZpdDim7ModelMain.bX_R6_0 (K := K))
    (ZpdDim7ModelMain.bX_R6_1 (K := K))
    (ZpdDim7ModelMain.bX_R6_2 (K := K))
    (ZpdDim7ModelMain.bY_R6_0 (K := K))
    (ZpdDim7ModelMain.bY_R6_1 (K := K))
    (ZpdDim7ModelMain.bY_R6_2 (K := K))

lemma R6_kernelSub_normal_form :
    ∀ (D : Zpd.Dim7.Indep.Decomp (R6 (K := K)))
      (bX : Module.Basis (Fin 3) K D.X1) (bY : Module.Basis (Fin 3) K D.Y1),
      ZpdDim7.LeftRightEquiv (K := K) (ZpdDim7.KB (K := K))
        (Zpd.Dim7.Indep.kernelSub (R6 (K := K)) D bX bY) := by
  apply kernelSub_normal_form_of_cert (R6 (K := K)) (decompR6 (K := K))
    (bXcertR6 (K := K)) (bYcertR6 (K := K)) (ZpdDim7.KB (K := K))
  rw [kernelSub_decompR6_eq]

  exact ZpdDim7ModelMain.lr_of_eq (K := K) (ZpdDim7Cert.kernel_R6_from_alg7 (K := K))

theorem kernelSub_R6_of_iso {A : Alg7 K}
    (h : IsIso A (R6 (K := K))) :
    ∀ (D : Zpd.Dim7.Indep.Decomp A)
      (bX : Module.Basis (Fin 3) K D.X1) (bY : Module.Basis (Fin 3) K D.Y1),
      ZpdDim7.LeftRightEquiv (K := K) (ZpdDim7.KB (K := K))
        (Zpd.Dim7.Indep.kernelSub A D bX bY) := by
  intro D bX bY
  rcases h with ⟨e, he⟩
  rw [kernelSub_mapDecomp e he D bX bY]
  exact R6_kernelSub_normal_form (K := K) (mapDecomp e he D) _ _


/-! ### Model `Nall` -/

abbrev decompNall : Zpd.Dim7.Indep.Decomp (Nall (K := K)) :=
  decompFromAdapted (Nall (K := K)) (ZpdDim7ModelMain.bX_Nall (K := K))
    (ZpdDim7ModelMain.bY_Nall (K := K))
    (ZpdDim7ModelMain.hX0_Nall (K := K)) (ZpdDim7ModelMain.hY0_Nall (K := K))

abbrev bXcertNall : Module.Basis (Fin 3) K (decompNall (K := K)).X1 :=
  adaptedBasis (ZpdDim7ModelMain.bX_Nall (K := K))

abbrev bYcertNall : Module.Basis (Fin 3) K (decompNall (K := K)).Y1 :=
  adaptedBasis (ZpdDim7ModelMain.bY_Nall (K := K))

lemma kernelSub_decompNall_eq :
    Zpd.Dim7.Indep.kernelSub (Nall (K := K)) (decompNall (K := K))
        (bXcertNall (K := K)) (bYcertNall (K := K)) =
      LinearMap.ker (ZpdDim7Cert.beta6 (Nall (K := K))
        (bvec (K := K) 0) (bvec (K := K) 1) (bvec (K := K) 2)
        (bvec (K := K) 0) (bvec (K := K) 1) (bvec (K := K) 2)) :=
  kernelSub_decompFromAdapted_eq (Nall (K := K))
    (ZpdDim7ModelMain.bX_Nall (K := K)) (ZpdDim7ModelMain.bY_Nall (K := K))
    (ZpdDim7ModelMain.hX0_Nall (K := K)) (ZpdDim7ModelMain.hY0_Nall (K := K))
    (bvec (K := K) 0) (bvec (K := K) 1) (bvec (K := K) 2) (bvec (K := K) 0) (bvec (K := K) 1) (bvec (K := K) 2)
    (ZpdDim7ModelMain.bX_Nall_0 (K := K))
    (ZpdDim7ModelMain.bX_Nall_1 (K := K))
    (ZpdDim7ModelMain.bX_Nall_2 (K := K))
    (ZpdDim7ModelMain.bY_Nall_0 (K := K))
    (ZpdDim7ModelMain.bY_Nall_1 (K := K))
    (ZpdDim7ModelMain.bY_Nall_2 (K := K))

lemma Nall_kernelSub_normal_form :
    ∀ (D : Zpd.Dim7.Indep.Decomp (Nall (K := K)))
      (bX : Module.Basis (Fin 3) K D.X1) (bY : Module.Basis (Fin 3) K D.Y1),
      ZpdDim7.LeftRightEquiv (K := K) (ZpdDim7.KC (K := K))
        (Zpd.Dim7.Indep.kernelSub (Nall (K := K)) D bX bY) := by
  apply kernelSub_normal_form_of_cert (Nall (K := K)) (decompNall (K := K))
    (bXcertNall (K := K)) (bYcertNall (K := K)) (ZpdDim7.KC (K := K))
  rw [kernelSub_decompNall_eq]

  exact ZpdDim7Cert.kernel_Nall_from_alg7 (K := K)

theorem kernelSub_Nall_of_iso {A : Alg7 K}
    (h : IsIso A (Nall (K := K))) :
    ∀ (D : Zpd.Dim7.Indep.Decomp A)
      (bX : Module.Basis (Fin 3) K D.X1) (bY : Module.Basis (Fin 3) K D.Y1),
      ZpdDim7.LeftRightEquiv (K := K) (ZpdDim7.KC (K := K))
        (Zpd.Dim7.Indep.kernelSub A D bX bY) := by
  intro D bX bY
  rcases h with ⟨e, he⟩
  rw [kernelSub_mapDecomp e he D bX bY]
  exact Nall_kernelSub_normal_form (K := K) (mapDecomp e he D) _ _


/-! ### Model `Nmn` -/

abbrev decompNmn : Zpd.Dim7.Indep.Decomp (Nmn (K := K)) :=
  decompFromAdapted (Nmn (K := K)) (ZpdDim7ModelMain.bX_Nmn (K := K))
    (ZpdDim7ModelMain.bY_Nmn (K := K))
    (ZpdDim7ModelMain.hX0_Nmn (K := K)) (ZpdDim7ModelMain.hY0_Nmn (K := K))

abbrev bXcertNmn : Module.Basis (Fin 3) K (decompNmn (K := K)).X1 :=
  adaptedBasis (ZpdDim7ModelMain.bX_Nmn (K := K))

abbrev bYcertNmn : Module.Basis (Fin 3) K (decompNmn (K := K)).Y1 :=
  adaptedBasis (ZpdDim7ModelMain.bY_Nmn (K := K))

lemma kernelSub_decompNmn_eq :
    Zpd.Dim7.Indep.kernelSub (Nmn (K := K)) (decompNmn (K := K))
        (bXcertNmn (K := K)) (bYcertNmn (K := K)) =
      LinearMap.ker (ZpdDim7Cert.beta6 (Nmn (K := K))
        (bvec (K := K) 0) (bvec (K := K) 1) (bvec (K := K) 2)
        (bvec (K := K) 0) (bvec (K := K) 1) (bvec (K := K) 3)) :=
  kernelSub_decompFromAdapted_eq (Nmn (K := K))
    (ZpdDim7ModelMain.bX_Nmn (K := K)) (ZpdDim7ModelMain.bY_Nmn (K := K))
    (ZpdDim7ModelMain.hX0_Nmn (K := K)) (ZpdDim7ModelMain.hY0_Nmn (K := K))
    (bvec (K := K) 0) (bvec (K := K) 1) (bvec (K := K) 2) (bvec (K := K) 0) (bvec (K := K) 1) (bvec (K := K) 3)
    (ZpdDim7ModelMain.bX_Nmn_0 (K := K))
    (ZpdDim7ModelMain.bX_Nmn_1 (K := K))
    (ZpdDim7ModelMain.bX_Nmn_2 (K := K))
    (ZpdDim7ModelMain.bY_Nmn_0 (K := K))
    (ZpdDim7ModelMain.bY_Nmn_1 (K := K))
    (ZpdDim7ModelMain.bY_Nmn_2 (K := K))

lemma Nmn_kernelSub_normal_form :
    ∀ (D : Zpd.Dim7.Indep.Decomp (Nmn (K := K)))
      (bX : Module.Basis (Fin 3) K D.X1) (bY : Module.Basis (Fin 3) K D.Y1),
      ZpdDim7.LeftRightEquiv (K := K) (ZpdDim7.KC (K := K))
        (Zpd.Dim7.Indep.kernelSub (Nmn (K := K)) D bX bY) := by
  apply kernelSub_normal_form_of_cert (Nmn (K := K)) (decompNmn (K := K))
    (bXcertNmn (K := K)) (bYcertNmn (K := K)) (ZpdDim7.KC (K := K))
  rw [kernelSub_decompNmn_eq]

  exact ZpdDim7Cert.kernel_Nmn_from_alg7 (K := K)

theorem kernelSub_Nmn_of_iso {A : Alg7 K}
    (h : IsIso A (Nmn (K := K))) :
    ∀ (D : Zpd.Dim7.Indep.Decomp A)
      (bX : Module.Basis (Fin 3) K D.X1) (bY : Module.Basis (Fin 3) K D.Y1),
      ZpdDim7.LeftRightEquiv (K := K) (ZpdDim7.KC (K := K))
        (Zpd.Dim7.Indep.kernelSub A D bX bY) := by
  intro D bX bY
  rcases h with ⟨e, he⟩
  rw [kernelSub_mapDecomp e he D bX bY]
  exact Nmn_kernelSub_normal_form (K := K) (mapDecomp e he D) _ _


/-! ### Model `Nml` -/

abbrev decompNml : Zpd.Dim7.Indep.Decomp (Nml (K := K)) :=
  decompFromAdapted (Nml (K := K)) (ZpdDim7ModelMain.bX_Nml (K := K))
    (ZpdDim7ModelMain.bY_Nml (K := K))
    (ZpdDim7ModelMain.hX0_Nml (K := K)) (ZpdDim7ModelMain.hY0_Nml (K := K))

abbrev bXcertNml : Module.Basis (Fin 3) K (decompNml (K := K)).X1 :=
  adaptedBasis (ZpdDim7ModelMain.bX_Nml (K := K))

abbrev bYcertNml : Module.Basis (Fin 3) K (decompNml (K := K)).Y1 :=
  adaptedBasis (ZpdDim7ModelMain.bY_Nml (K := K))

lemma kernelSub_decompNml_eq :
    Zpd.Dim7.Indep.kernelSub (Nml (K := K)) (decompNml (K := K))
        (bXcertNml (K := K)) (bYcertNml (K := K)) =
      LinearMap.ker (ZpdDim7Cert.beta6 (Nml (K := K))
        (bvec (K := K) 0) (bvec (K := K) 1) (bvec (K := K) 3)
        (bvec (K := K) 0) (bvec (K := K) 1) (bvec (K := K) 4)) :=
  kernelSub_decompFromAdapted_eq (Nml (K := K))
    (ZpdDim7ModelMain.bX_Nml (K := K)) (ZpdDim7ModelMain.bY_Nml (K := K))
    (ZpdDim7ModelMain.hX0_Nml (K := K)) (ZpdDim7ModelMain.hY0_Nml (K := K))
    (bvec (K := K) 0) (bvec (K := K) 1) (bvec (K := K) 3) (bvec (K := K) 0) (bvec (K := K) 1) (bvec (K := K) 4)
    (ZpdDim7ModelMain.bX_Nml_0 (K := K))
    (ZpdDim7ModelMain.bX_Nml_1 (K := K))
    (ZpdDim7ModelMain.bX_Nml_2 (K := K))
    (ZpdDim7ModelMain.bY_Nml_0 (K := K))
    (ZpdDim7ModelMain.bY_Nml_1 (K := K))
    (ZpdDim7ModelMain.bY_Nml_2 (K := K))

lemma Nml_kernelSub_normal_form :
    ∀ (D : Zpd.Dim7.Indep.Decomp (Nml (K := K)))
      (bX : Module.Basis (Fin 3) K D.X1) (bY : Module.Basis (Fin 3) K D.Y1),
      ZpdDim7.LeftRightEquiv (K := K) (ZpdDim7.KC (K := K))
        (Zpd.Dim7.Indep.kernelSub (Nml (K := K)) D bX bY) := by
  apply kernelSub_normal_form_of_cert (Nml (K := K)) (decompNml (K := K))
    (bXcertNml (K := K)) (bYcertNml (K := K)) (ZpdDim7.KC (K := K))
  rw [kernelSub_decompNml_eq]

  exact ZpdDim7Cert.kernel_Nml_from_alg7 (K := K)

theorem kernelSub_Nml_of_iso {A : Alg7 K}
    (h : IsIso A (Nml (K := K))) :
    ∀ (D : Zpd.Dim7.Indep.Decomp A)
      (bX : Module.Basis (Fin 3) K D.X1) (bY : Module.Basis (Fin 3) K D.Y1),
      ZpdDim7.LeftRightEquiv (K := K) (ZpdDim7.KC (K := K))
        (Zpd.Dim7.Indep.kernelSub A D bX bY) := by
  intro D bX bY
  rcases h with ⟨e, he⟩
  rw [kernelSub_mapDecomp e he D bX bY]
  exact Nml_kernelSub_normal_form (K := K) (mapDecomp e he D) _ _


/-! ### Model `Nnl` -/

abbrev decompNnl : Zpd.Dim7.Indep.Decomp (Nnl (K := K)) :=
  decompFromAdapted (Nnl (K := K)) (ZpdDim7ModelMain.bX_Nnl (K := K))
    (ZpdDim7ModelMain.bY_Nnl (K := K))
    (ZpdDim7ModelMain.hX0_Nnl (K := K)) (ZpdDim7ModelMain.hY0_Nnl (K := K))

abbrev bXcertNnl : Module.Basis (Fin 3) K (decompNnl (K := K)).X1 :=
  adaptedBasis (ZpdDim7ModelMain.bX_Nnl (K := K))

abbrev bYcertNnl : Module.Basis (Fin 3) K (decompNnl (K := K)).Y1 :=
  adaptedBasis (ZpdDim7ModelMain.bY_Nnl (K := K))

lemma kernelSub_decompNnl_eq :
    Zpd.Dim7.Indep.kernelSub (Nnl (K := K)) (decompNnl (K := K))
        (bXcertNnl (K := K)) (bYcertNnl (K := K)) =
      LinearMap.ker (ZpdDim7Cert.beta6 (Nnl (K := K))
        (bvec (K := K) 1) (bvec (K := K) 0) (bvec (K := K) 4)
        (bvec (K := K) 1) (bvec (K := K) 0) (bvec (K := K) 2)) :=
  kernelSub_decompFromAdapted_eq (Nnl (K := K))
    (ZpdDim7ModelMain.bX_Nnl (K := K)) (ZpdDim7ModelMain.bY_Nnl (K := K))
    (ZpdDim7ModelMain.hX0_Nnl (K := K)) (ZpdDim7ModelMain.hY0_Nnl (K := K))
    (bvec (K := K) 1) (bvec (K := K) 0) (bvec (K := K) 4) (bvec (K := K) 1) (bvec (K := K) 0) (bvec (K := K) 2)
    (ZpdDim7ModelMain.bX_Nnl_0 (K := K))
    (ZpdDim7ModelMain.bX_Nnl_1 (K := K))
    (ZpdDim7ModelMain.bX_Nnl_2 (K := K))
    (ZpdDim7ModelMain.bY_Nnl_0 (K := K))
    (ZpdDim7ModelMain.bY_Nnl_1 (K := K))
    (ZpdDim7ModelMain.bY_Nnl_2 (K := K))

lemma Nnl_kernelSub_normal_form :
    ∀ (D : Zpd.Dim7.Indep.Decomp (Nnl (K := K)))
      (bX : Module.Basis (Fin 3) K D.X1) (bY : Module.Basis (Fin 3) K D.Y1),
      ZpdDim7.LeftRightEquiv (K := K) (ZpdDim7.KC (K := K))
        (Zpd.Dim7.Indep.kernelSub (Nnl (K := K)) D bX bY) := by
  apply kernelSub_normal_form_of_cert (Nnl (K := K)) (decompNnl (K := K))
    (bXcertNnl (K := K)) (bYcertNnl (K := K)) (ZpdDim7.KC (K := K))
  rw [kernelSub_decompNnl_eq]

  exact ZpdDim7Cert.kernel_Nnl_from_alg7 (K := K)

theorem kernelSub_Nnl_of_iso {A : Alg7 K}
    (h : IsIso A (Nnl (K := K))) :
    ∀ (D : Zpd.Dim7.Indep.Decomp A)
      (bX : Module.Basis (Fin 3) K D.X1) (bY : Module.Basis (Fin 3) K D.Y1),
      ZpdDim7.LeftRightEquiv (K := K) (ZpdDim7.KC (K := K))
        (Zpd.Dim7.Indep.kernelSub A D bX bY) := by
  intro D bX bY
  rcases h with ⟨e, he⟩
  rw [kernelSub_mapDecomp e he D bX bY]
  exact Nnl_kernelSub_normal_form (K := K) (mapDecomp e he D) _ _


/-! ### Model `Ndist` -/

abbrev decompNdist : Zpd.Dim7.Indep.Decomp (Ndist (K := K)) :=
  decompFromAdapted (Ndist (K := K)) (ZpdDim7ModelMain.bX_Ndist (K := K))
    (ZpdDim7ModelMain.bY_Ndist (K := K))
    (ZpdDim7ModelMain.hX0_Ndist (K := K)) (ZpdDim7ModelMain.hY0_Ndist (K := K))

abbrev bXcertNdist : Module.Basis (Fin 3) K (decompNdist (K := K)).X1 :=
  adaptedBasis (ZpdDim7ModelMain.bX_Ndist (K := K))

abbrev bYcertNdist : Module.Basis (Fin 3) K (decompNdist (K := K)).Y1 :=
  adaptedBasis (ZpdDim7ModelMain.bY_Ndist (K := K))

lemma kernelSub_decompNdist_eq :
    Zpd.Dim7.Indep.kernelSub (Ndist (K := K)) (decompNdist (K := K))
        (bXcertNdist (K := K)) (bYcertNdist (K := K)) =
      LinearMap.ker (ZpdDim7Cert.beta6 (Ndist (K := K))
        (bvec (K := K) 0) (bvec (K := K) 1) (bvec (K := K) 3)
        (bvec (K := K) 0) (bvec (K := K) 1) (bvec (K := K) 5)) :=
  kernelSub_decompFromAdapted_eq (Ndist (K := K))
    (ZpdDim7ModelMain.bX_Ndist (K := K)) (ZpdDim7ModelMain.bY_Ndist (K := K))
    (ZpdDim7ModelMain.hX0_Ndist (K := K)) (ZpdDim7ModelMain.hY0_Ndist (K := K))
    (bvec (K := K) 0) (bvec (K := K) 1) (bvec (K := K) 3) (bvec (K := K) 0) (bvec (K := K) 1) (bvec (K := K) 5)
    (ZpdDim7ModelMain.bX_Ndist_0 (K := K))
    (ZpdDim7ModelMain.bX_Ndist_1 (K := K))
    (ZpdDim7ModelMain.bX_Ndist_2 (K := K))
    (ZpdDim7ModelMain.bY_Ndist_0 (K := K))
    (ZpdDim7ModelMain.bY_Ndist_1 (K := K))
    (ZpdDim7ModelMain.bY_Ndist_2 (K := K))

lemma Ndist_kernelSub_normal_form :
    ∀ (D : Zpd.Dim7.Indep.Decomp (Ndist (K := K)))
      (bX : Module.Basis (Fin 3) K D.X1) (bY : Module.Basis (Fin 3) K D.Y1),
      ZpdDim7.LeftRightEquiv (K := K) (ZpdDim7.KC (K := K))
        (Zpd.Dim7.Indep.kernelSub (Ndist (K := K)) D bX bY) := by
  apply kernelSub_normal_form_of_cert (Ndist (K := K)) (decompNdist (K := K))
    (bXcertNdist (K := K)) (bYcertNdist (K := K)) (ZpdDim7.KC (K := K))
  rw [kernelSub_decompNdist_eq]

  exact ZpdDim7Cert.kernel_Ndist_from_alg7 (K := K)

theorem kernelSub_Ndist_of_iso {A : Alg7 K}
    (h : IsIso A (Ndist (K := K))) :
    ∀ (D : Zpd.Dim7.Indep.Decomp A)
      (bX : Module.Basis (Fin 3) K D.X1) (bY : Module.Basis (Fin 3) K D.Y1),
      ZpdDim7.LeftRightEquiv (K := K) (ZpdDim7.KC (K := K))
        (Zpd.Dim7.Indep.kernelSub A D bX bY) := by
  intro D bX bY
  rcases h with ⟨e, he⟩
  rw [kernelSub_mapDecomp e he D bX bY]
  exact Ndist_kernelSub_normal_form (K := K) (mapDecomp e he D) _ _


/-! ## Bundled interface -/

/-- The normal-form table of Theorem `thm:kernels` as a conjunction of
implication statements along isomorphisms to the thirteen explicit models. -/
theorem thm_kernels_table_of_iso :
    (∀ A : Alg7 K, IsIso A (R2 (K := K)) →
      ∀ D bX bY, ZpdDim7.LeftRightEquiv (K := K) (ZpdDim7.KA (K := K))
        (Zpd.Dim7.Indep.kernelSub A D bX bY)) ∧
    (∀ A : Alg7 K, IsIso A (R3a (K := K)) →
      ∀ D bX bY, ZpdDim7.LeftRightEquiv (K := K) (ZpdDim7.KB (K := K))
        (Zpd.Dim7.Indep.kernelSub A D bX bY)) ∧
    (∀ A : Alg7 K, IsIso A (R3b (K := K)) →
      ∀ D bX bY, ZpdDim7.LeftRightEquiv (K := K) (ZpdDim7.KAp (K := K))
        (Zpd.Dim7.Indep.kernelSub A D bX bY)) ∧
    (∀ A : Alg7 K, IsIso A (R3c (K := K)) →
      ∀ D bX bY, ZpdDim7.LeftRightEquiv (K := K) (ZpdDim7.KApp (K := K))
        (Zpd.Dim7.Indep.kernelSub A D bX bY)) ∧
    (∀ A : Alg7 K, IsIso A (R3d (K := K)) →
      ∀ D bX bY, ZpdDim7.LeftRightEquiv (K := K) (ZpdDim7.KC (K := K))
        (Zpd.Dim7.Indep.kernelSub A D bX bY)) ∧
    (∀ A : Alg7 K, IsIso A (R4i (K := K)) →
      ∀ D bX bY, ZpdDim7.LeftRightEquiv (K := K) (ZpdDim7.KB (K := K))
        (Zpd.Dim7.Indep.kernelSub A D bX bY)) ∧
    (∀ A : Alg7 K, IsIso A (R4p (K := K)) →
      ∀ D bX bY, ZpdDim7.LeftRightEquiv (K := K) (ZpdDim7.KB (K := K))
        (Zpd.Dim7.Indep.kernelSub A D bX bY)) ∧
    (∀ A : Alg7 K, IsIso A (R6 (K := K)) →
      ∀ D bX bY, ZpdDim7.LeftRightEquiv (K := K) (ZpdDim7.KB (K := K))
        (Zpd.Dim7.Indep.kernelSub A D bX bY)) ∧
    (∀ A : Alg7 K, IsIso A (Nall (K := K)) →
      ∀ D bX bY, ZpdDim7.LeftRightEquiv (K := K) (ZpdDim7.KC (K := K))
        (Zpd.Dim7.Indep.kernelSub A D bX bY)) ∧
    (∀ A : Alg7 K, IsIso A (Nmn (K := K)) →
      ∀ D bX bY, ZpdDim7.LeftRightEquiv (K := K) (ZpdDim7.KC (K := K))
        (Zpd.Dim7.Indep.kernelSub A D bX bY)) ∧
    (∀ A : Alg7 K, IsIso A (Nml (K := K)) →
      ∀ D bX bY, ZpdDim7.LeftRightEquiv (K := K) (ZpdDim7.KC (K := K))
        (Zpd.Dim7.Indep.kernelSub A D bX bY)) ∧
    (∀ A : Alg7 K, IsIso A (Nnl (K := K)) →
      ∀ D bX bY, ZpdDim7.LeftRightEquiv (K := K) (ZpdDim7.KC (K := K))
        (Zpd.Dim7.Indep.kernelSub A D bX bY)) ∧
    (∀ A : Alg7 K, IsIso A (Ndist (K := K)) →
      ∀ D bX bY, ZpdDim7.LeftRightEquiv (K := K) (ZpdDim7.KC (K := K))
        (Zpd.Dim7.Indep.kernelSub A D bX bY)) :=
  ⟨(fun A h => kernelSub_R2_of_iso (A := A) h),
    (fun A h => kernelSub_R3a_of_iso (A := A) h),
    (fun A h => kernelSub_R3b_of_iso (A := A) h),
    (fun A h => kernelSub_R3c_of_iso (A := A) h),
    (fun A h => kernelSub_R3d_of_iso (A := A) h),
    (fun A h => kernelSub_R4i_of_iso (A := A) h),
    (fun A h => kernelSub_R4p_of_iso (A := A) h),
    (fun A h => kernelSub_R6_of_iso (A := A) h),
    (fun A h => kernelSub_Nall_of_iso (A := A) h),
    (fun A h => kernelSub_Nmn_of_iso (A := A) h),
    (fun A h => kernelSub_Nml_of_iso (A := A) h),
    (fun A h => kernelSub_Nnl_of_iso (A := A) h),
    (fun A h => kernelSub_Ndist_of_iso (A := A) h)⟩

/-- The paper's five normal forms as a predicate on a 4-dimensional kernel slice. -/
def IsKernelNormalForm (S : Submodule K (ZpdDim7.M3 K)) : Prop :=
  ZpdDim7.LeftRightEquiv (K := K) (ZpdDim7.KA (K := K)) S ∨
  ZpdDim7.LeftRightEquiv (K := K) (ZpdDim7.KAp (K := K)) S ∨
  ZpdDim7.LeftRightEquiv (K := K) (ZpdDim7.KApp (K := K)) S ∨
  ZpdDim7.LeftRightEquiv (K := K) (ZpdDim7.KB (K := K)) S ∨
  ZpdDim7.LeftRightEquiv (K := K) (ZpdDim7.KC (K := K)) S

/-- If `A` is isomorphic to one of the thirteen models, every kernel slice of `A`
is left-right equivalent to one of the five normal forms. -/
theorem kernelSub_isKernelNormalForm_of_iso_disjunction {A : Alg7 K}
    (h : IsIso A (R2 (K := K)) ∨ IsIso A (R3a (K := K)) ∨
      IsIso A (R3b (K := K)) ∨ IsIso A (R3c (K := K)) ∨
      IsIso A (R3d (K := K)) ∨ IsIso A (R4i (K := K)) ∨
      IsIso A (R4p (K := K)) ∨ IsIso A (R6 (K := K)) ∨
      IsIso A (Nall (K := K)) ∨ IsIso A (Nmn (K := K)) ∨
      IsIso A (Nml (K := K)) ∨ IsIso A (Nnl (K := K)) ∨
      IsIso A (Ndist (K := K)))
    (D : Zpd.Dim7.Indep.Decomp A)
    (bX : Module.Basis (Fin 3) K D.X1) (bY : Module.Basis (Fin 3) K D.Y1) :
    IsKernelNormalForm (K := K) (Zpd.Dim7.Indep.kernelSub A D bX bY) := by
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact Or.inl (kernelSub_R2_of_iso h D bX bY)
  · exact Or.inr (Or.inr (Or.inr (Or.inl (kernelSub_R3a_of_iso h D bX bY))))
  · exact Or.inr (Or.inl (kernelSub_R3b_of_iso h D bX bY))
  · exact Or.inr (Or.inr (Or.inl (kernelSub_R3c_of_iso h D bX bY)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (kernelSub_R3d_of_iso h D bX bY))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (kernelSub_R4i_of_iso h D bX bY))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (kernelSub_R4p_of_iso h D bX bY))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (kernelSub_R6_of_iso h D bX bY))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (kernelSub_Nall_of_iso h D bX bY))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (kernelSub_Nmn_of_iso h D bX bY))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (kernelSub_Nml_of_iso h D bX bY))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (kernelSub_Nnl_of_iso h D bX bY))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (kernelSub_Ndist_of_iso h D bX bY))))

/-- Conditional form of Theorem `thm:kernels`: once the classification
disjunction for algebras in the decomposition class is supplied, every kernel
slice is left-right equivalent to one of the five normal forms. -/
theorem thm_kernels_of_classification
    (hclass : ∀ A : Alg7 K, InDecompClass A →
      IsIso A (R2 (K := K)) ∨ IsIso A (R3a (K := K)) ∨
      IsIso A (R3b (K := K)) ∨ IsIso A (R3c (K := K)) ∨
      IsIso A (R3d (K := K)) ∨ IsIso A (R4i (K := K)) ∨
      IsIso A (R4p (K := K)) ∨ IsIso A (R6 (K := K)) ∨
      IsIso A (Nall (K := K)) ∨ IsIso A (Nmn (K := K)) ∨
      IsIso A (Nml (K := K)) ∨ IsIso A (Nnl (K := K)) ∨
      IsIso A (Ndist (K := K)))
    {A : Alg7 K} (hA : InDecompClass A)
    (D : Zpd.Dim7.Indep.Decomp A)
    (bX : Module.Basis (Fin 3) K D.X1) (bY : Module.Basis (Fin 3) K D.Y1) :
    IsKernelNormalForm (K := K) (Zpd.Dim7.Indep.kernelSub A D bX bY) :=
  kernelSub_isKernelNormalForm_of_iso_disjunction (hclass A hA) D bX bY

end

end ZpdDim7KernelNF
