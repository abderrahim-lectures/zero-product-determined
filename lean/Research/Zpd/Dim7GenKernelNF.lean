import Research.Zpd.Dim7Gen
import Research.Zpd.Dim7GenExtra
import Research.Zpd.Dim7GenModels
import Research.Zpd.Dim7GenAssembly
import Research.Zpd.Dim7KernelNF

/-!
# `thm:kernels` for `K`-valued structure-constant tables

This module ports the every-decomposition kernel normal-form theorem from the
natural-table encoding `Alg7 K` to the `K`-valued encoding `Alg7Gen K`.

It defines the decomposition predicate `Decomp` and the 3×3 kernel slice
`kernelSub` for `Alg7Gen`, proves the bridge to the `Alg7` definitions along
`Alg7Gen.ofAlg7`, transports kernel slices along `IsIso`, and transfers the
thirteen model normal-form theorems from `Dim7KernelNF` to the `K`-valued
models `mR2, …, mNdist`.  The final theorem `thm_kernelsGen_of_classification`
is conditional only on the `K`-valued classification disjunction; the
arbitrary based-algebra corollary uses `Dim7OfBasis`.
-/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000

open Zpd.Dim7
open scoped BigOperators

namespace ZpdDim7GenKernelNF

variable {K : Type*} [Field K]

/-! ## Decompositions and the kernel slice for `Alg7Gen` -/

/-- A decomposition `A = X₁ ⊕ X₀ = Y₁ ⊕ Y₀` with `X₀ ≤ Ann_l`,
`Y₀ ≤ Ann_r` and `dim X₁ = dim Y₁ = 3`, for the `K`-valued encoding. -/
structure Decomp (A : Zpd.Dim7.Alg7Gen K) where
  X1 : Submodule K (V7 K)
  X0 : Submodule K (V7 K)
  Y1 : Submodule K (V7 K)
  Y0 : Submodule K (V7 K)
  hX : IsCompl X1 X0
  hY : IsCompl Y1 Y0
  hX0 : X0 ≤ Zpd.Dim7Gen.AnnL A
  hY0 : Y0 ≤ Zpd.Dim7Gen.AnnR A
  hX1 : Module.finrank K X1 = 3
  hY1 : Module.finrank K Y1 = 3

/-- A natural-table decomposition is a `K`-valued decomposition of the cast
algebra; multiplication is definitionally unchanged by `ofAlg7`. -/
def ofAlg7Decomp (A : Alg7 K) (D : Zpd.Dim7.Indep.Decomp A) :
    Decomp (Zpd.Dim7.Alg7Gen.ofAlg7 A) where
  X1 := D.X1
  X0 := D.X0
  Y1 := D.Y1
  Y0 := D.Y0
  hX := D.hX
  hY := D.hY
  hX0 := fun _ hz => D.hX0 hz
  hY0 := fun _ hz => D.hY0 hz
  hX1 := D.hX1
  hY1 := D.hY1

/-- Conversely, a decomposition of a cast algebra comes from a natural-table
decomposition. -/
def toAlg7Decomp (A : Alg7 K) (D : Decomp (Zpd.Dim7.Alg7Gen.ofAlg7 A)) :
    Zpd.Dim7.Indep.Decomp A where
  X1 := D.X1
  X0 := D.X0
  Y1 := D.Y1
  Y0 := D.Y0
  hX := D.hX
  hY := D.hY
  hX0 := fun _ hz => D.hX0 hz
  hY0 := fun _ hz => D.hY0 hz
  hX1 := D.hX1
  hY1 := D.hY1

/-- The linear map from 3×3 coefficient matrices to `A` sending `M` to
`∑ M i j • (bX i * bY j)`, for `Alg7Gen`. -/
noncomputable def betaMat (A : Zpd.Dim7.Alg7Gen K) (D : Decomp A)
    (bX : Module.Basis (Fin 3) K D.X1) (bY : Module.Basis (Fin 3) K D.Y1) :
    Matrix (Fin 3) (Fin 3) K →ₗ[K] V7 K where
  toFun M := ∑ i : Fin 3, ∑ j : Fin 3,
    M i j • A.mul ((bX i : D.X1) : V7 K) ((bY j : D.Y1) : V7 K)
  map_add' := by
    intro M N
    simp only [Matrix.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' := by
    intro c M
    change (∑ i : Fin 3, ∑ j : Fin 3,
        (c * M i j) • A.mul ((bX i : D.X1) : V7 K) ((bY j : D.Y1) : V7 K)) =
      c • (∑ i : Fin 3, ∑ j : Fin 3,
        M i j • A.mul ((bX i : D.X1) : V7 K) ((bY j : D.Y1) : V7 K))
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [smul_smul]

@[simp] lemma betaMat_apply (A : Zpd.Dim7.Alg7Gen K) (D : Decomp A)
    (bX : Module.Basis (Fin 3) K D.X1) (bY : Module.Basis (Fin 3) K D.Y1)
    (M : Matrix (Fin 3) (Fin 3) K) :
    betaMat A D bX bY M = ∑ i : Fin 3, ∑ j : Fin 3,
      M i j • A.mul ((bX i : D.X1) : V7 K) ((bY j : D.Y1) : V7 K) := rfl

/-- The 3×3 kernel slice attached to a decomposition and bases of `X1`, `Y1`. -/
noncomputable def kernelSub (A : Zpd.Dim7.Alg7Gen K) (D : Decomp A)
    (bX : Module.Basis (Fin 3) K D.X1) (bY : Module.Basis (Fin 3) K D.Y1) :
    Submodule K (Matrix (Fin 3) (Fin 3) K) :=
  LinearMap.ker (betaMat A D bX bY)

@[simp] lemma mem_kernelSub (A : Zpd.Dim7.Alg7Gen K) (D : Decomp A)
    (bX : Module.Basis (Fin 3) K D.X1) (bY : Module.Basis (Fin 3) K D.Y1)
    (M : Matrix (Fin 3) (Fin 3) K) :
    M ∈ kernelSub A D bX bY ↔ betaMat A D bX bY M = 0 := Iff.rfl

/-- The `K`-valued kernel slice of a cast algebra is definitionally the
natural-table kernel slice. -/
lemma kernelSub_ofAlg7 (A : Alg7 K) (D : Zpd.Dim7.Indep.Decomp A)
    (bX : Module.Basis (Fin 3) K D.X1) (bY : Module.Basis (Fin 3) K D.Y1) :
    kernelSub (Zpd.Dim7.Alg7Gen.ofAlg7 A) (ofAlg7Decomp A D) bX bY =
      Zpd.Dim7.Indep.kernelSub A D bX bY := rfl

/-! ## Transport along algebra isomorphisms -/

/-- Restriction of a linear equivalence to a submodule and its image. -/
noncomputable def subMapEquiv {M M' : Type*} [AddCommMonoid M] [Module K M]
    [AddCommMonoid M'] [Module K M'] (e : M ≃ₗ[K] M') (U : Submodule K M) :
    U ≃ₗ[K] (U.map e.toLinearMap) where
  toFun x := ⟨e x.1, ⟨x.1, x.2, rfl⟩⟩
  invFun y := ⟨e.symm y.1, by
    rcases y.2 with ⟨x, hx, hxeq⟩
    have : e.symm y.1 = x := by
      rw [← hxeq]
      exact e.symm_apply_apply x
    rw [this]
    exact hx⟩
  map_add' x y := Subtype.ext (e.map_add x.1 y.1)
  map_smul' c x := Subtype.ext (e.map_smul c x.1)
  left_inv x := Subtype.ext (e.symm_apply_apply x.1)
  right_inv y := Subtype.ext (e.apply_symm_apply y.1)

@[simp] lemma subMapEquiv_coe {M M' : Type*} [AddCommMonoid M] [Module K M]
    [AddCommMonoid M'] [Module K M'] (e : M ≃ₗ[K] M') (U : Submodule K M)
    (x : U) : ((subMapEquiv e U x : U.map e.toLinearMap) : M') = e x.1 := rfl

/-- Image of a decomposition under an algebra isomorphism of `K`-valued
tables. -/
noncomputable def mapDecomp (e : V7 K ≃ₗ[K] V7 K) {A B : Zpd.Dim7.Alg7Gen K}
    (he : ∀ x y : V7 K, e (A.mul x y) = B.mul (e x) (e y))
    (D : Decomp A) : Decomp B := by
  have hAnnL : ∀ x, x ∈ Zpd.Dim7Gen.AnnL A → e x ∈ Zpd.Dim7Gen.AnnL B := by
    intro x hx
    rw [Zpd.Dim7Gen.mem_AnnL] at hx ⊢
    intro y
    have hxy := hx (e.symm y)
    calc B.mul (e x) y = B.mul (e x) (e (e.symm y)) := by rw [e.apply_symm_apply]
      _ = e (A.mul x (e.symm y)) := (he x (e.symm y)).symm
      _ = e 0 := by rw [hxy]
      _ = 0 := map_zero e
  have hAnnR : ∀ x, x ∈ Zpd.Dim7Gen.AnnR A → e x ∈ Zpd.Dim7Gen.AnnR B := by
    intro x hx
    rw [Zpd.Dim7Gen.mem_AnnR] at hx ⊢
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

/-- Kernel slices are carried to isomorphic kernel slices by `mapDecomp`. -/
lemma kernelSub_mapDecomp (e : V7 K ≃ₗ[K] V7 K) {A B : Zpd.Dim7.Alg7Gen K}
    (he : ∀ x y : V7 K, e (A.mul x y) = B.mul (e x) (e y))
    (D : Decomp A)
    (bX : Module.Basis (Fin 3) K D.X1) (bY : Module.Basis (Fin 3) K D.Y1) :
    kernelSub A D bX bY =
      kernelSub B (mapDecomp e he D)
        (bX.map (subMapEquiv e D.X1)) (bY.map (subMapEquiv e D.Y1)) := by
  ext M
  rw [mem_kernelSub, mem_kernelSub]
  have hbeta : betaMat B (mapDecomp e he D)
        (bX.map (subMapEquiv e D.X1)) (bY.map (subMapEquiv e D.Y1)) M =
      e (betaMat A D bX bY M) := by
    simp only [betaMat_apply, map_sum, map_smul]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    change M i j • B.mul (e ((bX i : D.X1) : V7 K)) (e ((bY j : D.Y1) : V7 K)) =
      M i j • e (A.mul ((bX i : D.X1) : V7 K) ((bY j : D.Y1) : V7 K))
    rw [he]
  rw [hbeta]
  exact e.map_eq_zero_iff.symm

/-! ## Normal forms of the thirteen `K`-valued models -/

/-- Transfer a natural-table model normal form to the cast `K`-valued model. -/
lemma kernelSub_ofAlg7_normal_form (A : Alg7 K)
    (L : Submodule K (ZpdDim7.M3 K))
    (h : ∀ (D : Zpd.Dim7.Indep.Decomp A)
      (bX : Module.Basis (Fin 3) K D.X1) (bY : Module.Basis (Fin 3) K D.Y1),
      ZpdDim7.LeftRightEquiv (K := K) L
        (Zpd.Dim7.Indep.kernelSub A D bX bY))
    (D : Decomp (Zpd.Dim7.Alg7Gen.ofAlg7 A))
    (bX : Module.Basis (Fin 3) K D.X1) (bY : Module.Basis (Fin 3) K D.Y1) :
    ZpdDim7.LeftRightEquiv (K := K) L
      (kernelSub (Zpd.Dim7.Alg7Gen.ofAlg7 A) D bX bY) :=
  h (toAlg7Decomp A D) bX bY

lemma kernelSub_mR2_normal_form
    (D : Decomp (Zpd.Dim7Gen.mR2 (K := K)))
    (bX : Module.Basis (Fin 3) K D.X1) (bY : Module.Basis (Fin 3) K D.Y1) :
    ZpdDim7.LeftRightEquiv (K := K) (ZpdDim7.KA (K := K))
      (kernelSub (Zpd.Dim7Gen.mR2 (K := K)) D bX bY) :=
  kernelSub_ofAlg7_normal_form (R2 (K := K)) (ZpdDim7.KA (K := K))
    (ZpdDim7KernelNF.R2_kernelSub_normal_form (K := K)) D bX bY

lemma kernelSub_mR3a_normal_form
    (D : Decomp (Zpd.Dim7Gen.mR3a (K := K)))
    (bX : Module.Basis (Fin 3) K D.X1) (bY : Module.Basis (Fin 3) K D.Y1) :
    ZpdDim7.LeftRightEquiv (K := K) (ZpdDim7.KB (K := K))
      (kernelSub (Zpd.Dim7Gen.mR3a (K := K)) D bX bY) :=
  kernelSub_ofAlg7_normal_form (R3a (K := K)) (ZpdDim7.KB (K := K))
    (ZpdDim7KernelNF.R3a_kernelSub_normal_form (K := K)) D bX bY

lemma kernelSub_mR3b_normal_form
    (D : Decomp (Zpd.Dim7Gen.mR3b (K := K)))
    (bX : Module.Basis (Fin 3) K D.X1) (bY : Module.Basis (Fin 3) K D.Y1) :
    ZpdDim7.LeftRightEquiv (K := K) (ZpdDim7.KAp (K := K))
      (kernelSub (Zpd.Dim7Gen.mR3b (K := K)) D bX bY) :=
  kernelSub_ofAlg7_normal_form (R3b (K := K)) (ZpdDim7.KAp (K := K))
    (ZpdDim7KernelNF.R3b_kernelSub_normal_form (K := K)) D bX bY

lemma kernelSub_mR3c_normal_form
    (D : Decomp (Zpd.Dim7Gen.mR3c (K := K)))
    (bX : Module.Basis (Fin 3) K D.X1) (bY : Module.Basis (Fin 3) K D.Y1) :
    ZpdDim7.LeftRightEquiv (K := K) (ZpdDim7.KApp (K := K))
      (kernelSub (Zpd.Dim7Gen.mR3c (K := K)) D bX bY) :=
  kernelSub_ofAlg7_normal_form (R3c (K := K)) (ZpdDim7.KApp (K := K))
    (ZpdDim7KernelNF.R3c_kernelSub_normal_form (K := K)) D bX bY

lemma kernelSub_mR3d_normal_form
    (D : Decomp (Zpd.Dim7Gen.mR3d (K := K)))
    (bX : Module.Basis (Fin 3) K D.X1) (bY : Module.Basis (Fin 3) K D.Y1) :
    ZpdDim7.LeftRightEquiv (K := K) (ZpdDim7.KC (K := K))
      (kernelSub (Zpd.Dim7Gen.mR3d (K := K)) D bX bY) :=
  kernelSub_ofAlg7_normal_form (R3d (K := K)) (ZpdDim7.KC (K := K))
    (ZpdDim7KernelNF.R3d_kernelSub_normal_form (K := K)) D bX bY

lemma kernelSub_mR4i_normal_form
    (D : Decomp (Zpd.Dim7Gen.mR4i (K := K)))
    (bX : Module.Basis (Fin 3) K D.X1) (bY : Module.Basis (Fin 3) K D.Y1) :
    ZpdDim7.LeftRightEquiv (K := K) (ZpdDim7.KB (K := K))
      (kernelSub (Zpd.Dim7Gen.mR4i (K := K)) D bX bY) :=
  kernelSub_ofAlg7_normal_form (R4i (K := K)) (ZpdDim7.KB (K := K))
    (ZpdDim7KernelNF.R4i_kernelSub_normal_form (K := K)) D bX bY

lemma kernelSub_mR4p_normal_form
    (D : Decomp (Zpd.Dim7Gen.mR4p (K := K)))
    (bX : Module.Basis (Fin 3) K D.X1) (bY : Module.Basis (Fin 3) K D.Y1) :
    ZpdDim7.LeftRightEquiv (K := K) (ZpdDim7.KB (K := K))
      (kernelSub (Zpd.Dim7Gen.mR4p (K := K)) D bX bY) :=
  kernelSub_ofAlg7_normal_form (R4p (K := K)) (ZpdDim7.KB (K := K))
    (ZpdDim7KernelNF.R4p_kernelSub_normal_form (K := K)) D bX bY

lemma kernelSub_mR6_normal_form
    (D : Decomp (Zpd.Dim7Gen.mR6 (K := K)))
    (bX : Module.Basis (Fin 3) K D.X1) (bY : Module.Basis (Fin 3) K D.Y1) :
    ZpdDim7.LeftRightEquiv (K := K) (ZpdDim7.KB (K := K))
      (kernelSub (Zpd.Dim7Gen.mR6 (K := K)) D bX bY) :=
  kernelSub_ofAlg7_normal_form (R6 (K := K)) (ZpdDim7.KB (K := K))
    (ZpdDim7KernelNF.R6_kernelSub_normal_form (K := K)) D bX bY

lemma kernelSub_mNall_normal_form
    (D : Decomp (Zpd.Dim7Gen.mNall (K := K)))
    (bX : Module.Basis (Fin 3) K D.X1) (bY : Module.Basis (Fin 3) K D.Y1) :
    ZpdDim7.LeftRightEquiv (K := K) (ZpdDim7.KC (K := K))
      (kernelSub (Zpd.Dim7Gen.mNall (K := K)) D bX bY) :=
  kernelSub_ofAlg7_normal_form (Nall (K := K)) (ZpdDim7.KC (K := K))
    (ZpdDim7KernelNF.Nall_kernelSub_normal_form (K := K)) D bX bY

lemma kernelSub_mNmn_normal_form
    (D : Decomp (Zpd.Dim7Gen.mNmn (K := K)))
    (bX : Module.Basis (Fin 3) K D.X1) (bY : Module.Basis (Fin 3) K D.Y1) :
    ZpdDim7.LeftRightEquiv (K := K) (ZpdDim7.KC (K := K))
      (kernelSub (Zpd.Dim7Gen.mNmn (K := K)) D bX bY) :=
  kernelSub_ofAlg7_normal_form (Nmn (K := K)) (ZpdDim7.KC (K := K))
    (ZpdDim7KernelNF.Nmn_kernelSub_normal_form (K := K)) D bX bY

lemma kernelSub_mNml_normal_form
    (D : Decomp (Zpd.Dim7Gen.mNml (K := K)))
    (bX : Module.Basis (Fin 3) K D.X1) (bY : Module.Basis (Fin 3) K D.Y1) :
    ZpdDim7.LeftRightEquiv (K := K) (ZpdDim7.KC (K := K))
      (kernelSub (Zpd.Dim7Gen.mNml (K := K)) D bX bY) :=
  kernelSub_ofAlg7_normal_form (Nml (K := K)) (ZpdDim7.KC (K := K))
    (ZpdDim7KernelNF.Nml_kernelSub_normal_form (K := K)) D bX bY

lemma kernelSub_mNnl_normal_form
    (D : Decomp (Zpd.Dim7Gen.mNnl (K := K)))
    (bX : Module.Basis (Fin 3) K D.X1) (bY : Module.Basis (Fin 3) K D.Y1) :
    ZpdDim7.LeftRightEquiv (K := K) (ZpdDim7.KC (K := K))
      (kernelSub (Zpd.Dim7Gen.mNnl (K := K)) D bX bY) :=
  kernelSub_ofAlg7_normal_form (Nnl (K := K)) (ZpdDim7.KC (K := K))
    (ZpdDim7KernelNF.Nnl_kernelSub_normal_form (K := K)) D bX bY

lemma kernelSub_mNdist_normal_form
    (D : Decomp (Zpd.Dim7Gen.mNdist (K := K)))
    (bX : Module.Basis (Fin 3) K D.X1) (bY : Module.Basis (Fin 3) K D.Y1) :
    ZpdDim7.LeftRightEquiv (K := K) (ZpdDim7.KC (K := K))
      (kernelSub (Zpd.Dim7Gen.mNdist (K := K)) D bX bY) :=
  kernelSub_ofAlg7_normal_form (Ndist (K := K)) (ZpdDim7.KC (K := K))
    (ZpdDim7KernelNF.Ndist_kernelSub_normal_form (K := K)) D bX bY

/-! ## Isomorphism transport for each model -/

theorem kernelSub_mR2_of_iso {A : Zpd.Dim7.Alg7Gen K}
    (h : Zpd.Dim7Gen.IsIso A (Zpd.Dim7Gen.mR2 (K := K)))
    (D : Decomp A) (bX : Module.Basis (Fin 3) K D.X1)
    (bY : Module.Basis (Fin 3) K D.Y1) :
    ZpdDim7.LeftRightEquiv (K := K) (ZpdDim7.KA (K := K))
      (kernelSub A D bX bY) := by
  rcases h with ⟨e, he⟩
  rw [kernelSub_mapDecomp e he D bX bY]
  exact kernelSub_mR2_normal_form (K := K) _ _ _

theorem kernelSub_mR3a_of_iso {A : Zpd.Dim7.Alg7Gen K}
    (h : Zpd.Dim7Gen.IsIso A (Zpd.Dim7Gen.mR3a (K := K)))
    (D : Decomp A) (bX : Module.Basis (Fin 3) K D.X1)
    (bY : Module.Basis (Fin 3) K D.Y1) :
    ZpdDim7.LeftRightEquiv (K := K) (ZpdDim7.KB (K := K))
      (kernelSub A D bX bY) := by
  rcases h with ⟨e, he⟩
  rw [kernelSub_mapDecomp e he D bX bY]
  exact kernelSub_mR3a_normal_form (K := K) _ _ _

theorem kernelSub_mR3b_of_iso {A : Zpd.Dim7.Alg7Gen K}
    (h : Zpd.Dim7Gen.IsIso A (Zpd.Dim7Gen.mR3b (K := K)))
    (D : Decomp A) (bX : Module.Basis (Fin 3) K D.X1)
    (bY : Module.Basis (Fin 3) K D.Y1) :
    ZpdDim7.LeftRightEquiv (K := K) (ZpdDim7.KAp (K := K))
      (kernelSub A D bX bY) := by
  rcases h with ⟨e, he⟩
  rw [kernelSub_mapDecomp e he D bX bY]
  exact kernelSub_mR3b_normal_form (K := K) _ _ _

theorem kernelSub_mR3c_of_iso {A : Zpd.Dim7.Alg7Gen K}
    (h : Zpd.Dim7Gen.IsIso A (Zpd.Dim7Gen.mR3c (K := K)))
    (D : Decomp A) (bX : Module.Basis (Fin 3) K D.X1)
    (bY : Module.Basis (Fin 3) K D.Y1) :
    ZpdDim7.LeftRightEquiv (K := K) (ZpdDim7.KApp (K := K))
      (kernelSub A D bX bY) := by
  rcases h with ⟨e, he⟩
  rw [kernelSub_mapDecomp e he D bX bY]
  exact kernelSub_mR3c_normal_form (K := K) _ _ _

theorem kernelSub_mR3d_of_iso {A : Zpd.Dim7.Alg7Gen K}
    (h : Zpd.Dim7Gen.IsIso A (Zpd.Dim7Gen.mR3d (K := K)))
    (D : Decomp A) (bX : Module.Basis (Fin 3) K D.X1)
    (bY : Module.Basis (Fin 3) K D.Y1) :
    ZpdDim7.LeftRightEquiv (K := K) (ZpdDim7.KC (K := K))
      (kernelSub A D bX bY) := by
  rcases h with ⟨e, he⟩
  rw [kernelSub_mapDecomp e he D bX bY]
  exact kernelSub_mR3d_normal_form (K := K) _ _ _

theorem kernelSub_mR4i_of_iso {A : Zpd.Dim7.Alg7Gen K}
    (h : Zpd.Dim7Gen.IsIso A (Zpd.Dim7Gen.mR4i (K := K)))
    (D : Decomp A) (bX : Module.Basis (Fin 3) K D.X1)
    (bY : Module.Basis (Fin 3) K D.Y1) :
    ZpdDim7.LeftRightEquiv (K := K) (ZpdDim7.KB (K := K))
      (kernelSub A D bX bY) := by
  rcases h with ⟨e, he⟩
  rw [kernelSub_mapDecomp e he D bX bY]
  exact kernelSub_mR4i_normal_form (K := K) _ _ _

theorem kernelSub_mR4p_of_iso {A : Zpd.Dim7.Alg7Gen K}
    (h : Zpd.Dim7Gen.IsIso A (Zpd.Dim7Gen.mR4p (K := K)))
    (D : Decomp A) (bX : Module.Basis (Fin 3) K D.X1)
    (bY : Module.Basis (Fin 3) K D.Y1) :
    ZpdDim7.LeftRightEquiv (K := K) (ZpdDim7.KB (K := K))
      (kernelSub A D bX bY) := by
  rcases h with ⟨e, he⟩
  rw [kernelSub_mapDecomp e he D bX bY]
  exact kernelSub_mR4p_normal_form (K := K) _ _ _

theorem kernelSub_mR6_of_iso {A : Zpd.Dim7.Alg7Gen K}
    (h : Zpd.Dim7Gen.IsIso A (Zpd.Dim7Gen.mR6 (K := K)))
    (D : Decomp A) (bX : Module.Basis (Fin 3) K D.X1)
    (bY : Module.Basis (Fin 3) K D.Y1) :
    ZpdDim7.LeftRightEquiv (K := K) (ZpdDim7.KB (K := K))
      (kernelSub A D bX bY) := by
  rcases h with ⟨e, he⟩
  rw [kernelSub_mapDecomp e he D bX bY]
  exact kernelSub_mR6_normal_form (K := K) _ _ _

theorem kernelSub_mNall_of_iso {A : Zpd.Dim7.Alg7Gen K}
    (h : Zpd.Dim7Gen.IsIso A (Zpd.Dim7Gen.mNall (K := K)))
    (D : Decomp A) (bX : Module.Basis (Fin 3) K D.X1)
    (bY : Module.Basis (Fin 3) K D.Y1) :
    ZpdDim7.LeftRightEquiv (K := K) (ZpdDim7.KC (K := K))
      (kernelSub A D bX bY) := by
  rcases h with ⟨e, he⟩
  rw [kernelSub_mapDecomp e he D bX bY]
  exact kernelSub_mNall_normal_form (K := K) _ _ _

theorem kernelSub_mNmn_of_iso {A : Zpd.Dim7.Alg7Gen K}
    (h : Zpd.Dim7Gen.IsIso A (Zpd.Dim7Gen.mNmn (K := K)))
    (D : Decomp A) (bX : Module.Basis (Fin 3) K D.X1)
    (bY : Module.Basis (Fin 3) K D.Y1) :
    ZpdDim7.LeftRightEquiv (K := K) (ZpdDim7.KC (K := K))
      (kernelSub A D bX bY) := by
  rcases h with ⟨e, he⟩
  rw [kernelSub_mapDecomp e he D bX bY]
  exact kernelSub_mNmn_normal_form (K := K) _ _ _

theorem kernelSub_mNml_of_iso {A : Zpd.Dim7.Alg7Gen K}
    (h : Zpd.Dim7Gen.IsIso A (Zpd.Dim7Gen.mNml (K := K)))
    (D : Decomp A) (bX : Module.Basis (Fin 3) K D.X1)
    (bY : Module.Basis (Fin 3) K D.Y1) :
    ZpdDim7.LeftRightEquiv (K := K) (ZpdDim7.KC (K := K))
      (kernelSub A D bX bY) := by
  rcases h with ⟨e, he⟩
  rw [kernelSub_mapDecomp e he D bX bY]
  exact kernelSub_mNml_normal_form (K := K) _ _ _

theorem kernelSub_mNnl_of_iso {A : Zpd.Dim7.Alg7Gen K}
    (h : Zpd.Dim7Gen.IsIso A (Zpd.Dim7Gen.mNnl (K := K)))
    (D : Decomp A) (bX : Module.Basis (Fin 3) K D.X1)
    (bY : Module.Basis (Fin 3) K D.Y1) :
    ZpdDim7.LeftRightEquiv (K := K) (ZpdDim7.KC (K := K))
      (kernelSub A D bX bY) := by
  rcases h with ⟨e, he⟩
  rw [kernelSub_mapDecomp e he D bX bY]
  exact kernelSub_mNnl_normal_form (K := K) _ _ _

theorem kernelSub_mNdist_of_iso {A : Zpd.Dim7.Alg7Gen K}
    (h : Zpd.Dim7Gen.IsIso A (Zpd.Dim7Gen.mNdist (K := K)))
    (D : Decomp A) (bX : Module.Basis (Fin 3) K D.X1)
    (bY : Module.Basis (Fin 3) K D.Y1) :
    ZpdDim7.LeftRightEquiv (K := K) (ZpdDim7.KC (K := K))
      (kernelSub A D bX bY) := by
  rcases h with ⟨e, he⟩
  rw [kernelSub_mapDecomp e he D bX bY]
  exact kernelSub_mNdist_normal_form (K := K) _ _ _

/-- The normal-form table of Theorem `thm:kernels` for `K`-valued tables, as
a conjunction of implication statements along isomorphisms to the thirteen
`K`-valued models. -/
theorem thm_kernelsGen_table_of_iso :
    (∀ A : Zpd.Dim7.Alg7Gen K, Zpd.Dim7Gen.IsIso A (Zpd.Dim7Gen.mR2 (K := K)) →
      ∀ D bX bY, ZpdDim7.LeftRightEquiv (K := K) (ZpdDim7.KA (K := K))
        (kernelSub A D bX bY)) ∧
    (∀ A : Zpd.Dim7.Alg7Gen K, Zpd.Dim7Gen.IsIso A (Zpd.Dim7Gen.mR3a (K := K)) →
      ∀ D bX bY, ZpdDim7.LeftRightEquiv (K := K) (ZpdDim7.KB (K := K))
        (kernelSub A D bX bY)) ∧
    (∀ A : Zpd.Dim7.Alg7Gen K, Zpd.Dim7Gen.IsIso A (Zpd.Dim7Gen.mR3b (K := K)) →
      ∀ D bX bY, ZpdDim7.LeftRightEquiv (K := K) (ZpdDim7.KAp (K := K))
        (kernelSub A D bX bY)) ∧
    (∀ A : Zpd.Dim7.Alg7Gen K, Zpd.Dim7Gen.IsIso A (Zpd.Dim7Gen.mR3c (K := K)) →
      ∀ D bX bY, ZpdDim7.LeftRightEquiv (K := K) (ZpdDim7.KApp (K := K))
        (kernelSub A D bX bY)) ∧
    (∀ A : Zpd.Dim7.Alg7Gen K, Zpd.Dim7Gen.IsIso A (Zpd.Dim7Gen.mR3d (K := K)) →
      ∀ D bX bY, ZpdDim7.LeftRightEquiv (K := K) (ZpdDim7.KC (K := K))
        (kernelSub A D bX bY)) ∧
    (∀ A : Zpd.Dim7.Alg7Gen K, Zpd.Dim7Gen.IsIso A (Zpd.Dim7Gen.mR4i (K := K)) →
      ∀ D bX bY, ZpdDim7.LeftRightEquiv (K := K) (ZpdDim7.KB (K := K))
        (kernelSub A D bX bY)) ∧
    (∀ A : Zpd.Dim7.Alg7Gen K, Zpd.Dim7Gen.IsIso A (Zpd.Dim7Gen.mR4p (K := K)) →
      ∀ D bX bY, ZpdDim7.LeftRightEquiv (K := K) (ZpdDim7.KB (K := K))
        (kernelSub A D bX bY)) ∧
    (∀ A : Zpd.Dim7.Alg7Gen K, Zpd.Dim7Gen.IsIso A (Zpd.Dim7Gen.mR6 (K := K)) →
      ∀ D bX bY, ZpdDim7.LeftRightEquiv (K := K) (ZpdDim7.KB (K := K))
        (kernelSub A D bX bY)) ∧
    (∀ A : Zpd.Dim7.Alg7Gen K, Zpd.Dim7Gen.IsIso A (Zpd.Dim7Gen.mNall (K := K)) →
      ∀ D bX bY, ZpdDim7.LeftRightEquiv (K := K) (ZpdDim7.KC (K := K))
        (kernelSub A D bX bY)) ∧
    (∀ A : Zpd.Dim7.Alg7Gen K, Zpd.Dim7Gen.IsIso A (Zpd.Dim7Gen.mNmn (K := K)) →
      ∀ D bX bY, ZpdDim7.LeftRightEquiv (K := K) (ZpdDim7.KC (K := K))
        (kernelSub A D bX bY)) ∧
    (∀ A : Zpd.Dim7.Alg7Gen K, Zpd.Dim7Gen.IsIso A (Zpd.Dim7Gen.mNml (K := K)) →
      ∀ D bX bY, ZpdDim7.LeftRightEquiv (K := K) (ZpdDim7.KC (K := K))
        (kernelSub A D bX bY)) ∧
    (∀ A : Zpd.Dim7.Alg7Gen K, Zpd.Dim7Gen.IsIso A (Zpd.Dim7Gen.mNnl (K := K)) →
      ∀ D bX bY, ZpdDim7.LeftRightEquiv (K := K) (ZpdDim7.KC (K := K))
        (kernelSub A D bX bY)) ∧
    (∀ A : Zpd.Dim7.Alg7Gen K, Zpd.Dim7Gen.IsIso A (Zpd.Dim7Gen.mNdist (K := K)) →
      ∀ D bX bY, ZpdDim7.LeftRightEquiv (K := K) (ZpdDim7.KC (K := K))
        (kernelSub A D bX bY)) :=
  ⟨(fun A h => kernelSub_mR2_of_iso (A := A) h),
    (fun A h => kernelSub_mR3a_of_iso (A := A) h),
    (fun A h => kernelSub_mR3b_of_iso (A := A) h),
    (fun A h => kernelSub_mR3c_of_iso (A := A) h),
    (fun A h => kernelSub_mR3d_of_iso (A := A) h),
    (fun A h => kernelSub_mR4i_of_iso (A := A) h),
    (fun A h => kernelSub_mR4p_of_iso (A := A) h),
    (fun A h => kernelSub_mR6_of_iso (A := A) h),
    (fun A h => kernelSub_mNall_of_iso (A := A) h),
    (fun A h => kernelSub_mNmn_of_iso (A := A) h),
    (fun A h => kernelSub_mNml_of_iso (A := A) h),
    (fun A h => kernelSub_mNnl_of_iso (A := A) h),
    (fun A h => kernelSub_mNdist_of_iso (A := A) h)⟩

/-- Nilpotent branch of `thm:kernels` for `K`-valued tables, conditional on
the nilpotent classification disjunction. -/
theorem thm_kernelsGen_nilpotent
    (hnilclass : ∀ A : Zpd.Dim7.Alg7Gen K, Zpd.Dim7Gen.InDecompClass A →
      Zpd.Dim7Gen.IsNilpotentAlg A →
      Zpd.Dim7Gen.IsIso A (Zpd.Dim7Gen.mNall (K := K)) ∨
        Zpd.Dim7Gen.IsIso A (Zpd.Dim7Gen.mNmn (K := K)) ∨
        Zpd.Dim7Gen.IsIso A (Zpd.Dim7Gen.mNml (K := K)) ∨
        Zpd.Dim7Gen.IsIso A (Zpd.Dim7Gen.mNnl (K := K)) ∨
        Zpd.Dim7Gen.IsIso A (Zpd.Dim7Gen.mNdist (K := K)))
    {A : Zpd.Dim7.Alg7Gen K} (hA : Zpd.Dim7Gen.InDecompClass A)
    (hnil : Zpd.Dim7Gen.IsNilpotentAlg A)
    (D : Decomp A) (bX : Module.Basis (Fin 3) K D.X1)
    (bY : Module.Basis (Fin 3) K D.Y1) :
    ZpdDim7.LeftRightEquiv (K := K) (ZpdDim7.KC (K := K))
      (kernelSub A D bX bY) := by
  rcases hnilclass A hA hnil with h | h | h | h | h
  · exact kernelSub_mNall_of_iso h D bX bY
  · exact kernelSub_mNmn_of_iso h D bX bY
  · exact kernelSub_mNml_of_iso h D bX bY
  · exact kernelSub_mNnl_of_iso h D bX bY
  · exact kernelSub_mNdist_of_iso h D bX bY

/-- Nilpotent branch of `thm:main` for `K`-valued tables, conditional on the
nilpotent classification disjunction. -/
theorem thm_mainGen_nilpotent
    (hnilclass : ∀ A : Zpd.Dim7.Alg7Gen K, Zpd.Dim7Gen.InDecompClass A →
      Zpd.Dim7Gen.IsNilpotentAlg A →
      Zpd.Dim7Gen.IsIso A (Zpd.Dim7Gen.mNall (K := K)) ∨
        Zpd.Dim7Gen.IsIso A (Zpd.Dim7Gen.mNmn (K := K)) ∨
        Zpd.Dim7Gen.IsIso A (Zpd.Dim7Gen.mNml (K := K)) ∨
        Zpd.Dim7Gen.IsIso A (Zpd.Dim7Gen.mNnl (K := K)) ∨
        Zpd.Dim7Gen.IsIso A (Zpd.Dim7Gen.mNdist (K := K)))
    {A : Zpd.Dim7.Alg7Gen K} (hA : Zpd.Dim7Gen.InDecompClass A)
    (hnil : Zpd.Dim7Gen.IsNilpotentAlg A) :
    Zpd.Dim7Gen.mAlgGen A = 41 := by
  rcases hnilclass A hA hnil with h | h | h | h | h
  · exact Zpd.Dim7Gen.mAlgGen_eq_41_of_iso_Nall h
  · exact Zpd.Dim7Gen.mAlgGen_eq_41_of_iso_Nmn h
  · exact Zpd.Dim7Gen.mAlgGen_eq_41_of_iso_Nml h
  · exact Zpd.Dim7Gen.mAlgGen_eq_41_of_iso_Nnl h
  · exact Zpd.Dim7Gen.mAlgGen_eq_41_of_iso_Ndist h

/-! ## Disjunction and classification assembly -/

/-- If `A : Alg7Gen K` is isomorphic to one of the thirteen `K`-valued models,
every kernel slice is left-right equivalent to one of the five normal forms. -/
theorem kernelSub_isKernelNormalForm_of_iso_disjunction
    {A : Zpd.Dim7.Alg7Gen K}
    (h : Zpd.Dim7Gen.IsIso A (Zpd.Dim7Gen.mR2 (K := K)) ∨
      Zpd.Dim7Gen.IsIso A (Zpd.Dim7Gen.mR3a (K := K)) ∨
      Zpd.Dim7Gen.IsIso A (Zpd.Dim7Gen.mR3b (K := K)) ∨
      Zpd.Dim7Gen.IsIso A (Zpd.Dim7Gen.mR3c (K := K)) ∨
      Zpd.Dim7Gen.IsIso A (Zpd.Dim7Gen.mR3d (K := K)) ∨
      Zpd.Dim7Gen.IsIso A (Zpd.Dim7Gen.mR4i (K := K)) ∨
      Zpd.Dim7Gen.IsIso A (Zpd.Dim7Gen.mR4p (K := K)) ∨
      Zpd.Dim7Gen.IsIso A (Zpd.Dim7Gen.mR6 (K := K)) ∨
      Zpd.Dim7Gen.IsIso A (Zpd.Dim7Gen.mNall (K := K)) ∨
      Zpd.Dim7Gen.IsIso A (Zpd.Dim7Gen.mNmn (K := K)) ∨
      Zpd.Dim7Gen.IsIso A (Zpd.Dim7Gen.mNml (K := K)) ∨
      Zpd.Dim7Gen.IsIso A (Zpd.Dim7Gen.mNnl (K := K)) ∨
      Zpd.Dim7Gen.IsIso A (Zpd.Dim7Gen.mNdist (K := K)))
    (D : Decomp A)
    (bX : Module.Basis (Fin 3) K D.X1) (bY : Module.Basis (Fin 3) K D.Y1) :
    ZpdDim7KernelNF.IsKernelNormalForm (K := K) (kernelSub A D bX bY) := by
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact Or.inl (kernelSub_mR2_of_iso h D bX bY)
  · exact Or.inr (Or.inr (Or.inr (Or.inl (kernelSub_mR3a_of_iso h D bX bY))))
  · exact Or.inr (Or.inl (kernelSub_mR3b_of_iso h D bX bY))
  · exact Or.inr (Or.inr (Or.inl (kernelSub_mR3c_of_iso h D bX bY)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (kernelSub_mR3d_of_iso h D bX bY))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (kernelSub_mR4i_of_iso h D bX bY))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (kernelSub_mR4p_of_iso h D bX bY))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (kernelSub_mR6_of_iso h D bX bY))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (kernelSub_mNall_of_iso h D bX bY))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (kernelSub_mNmn_of_iso h D bX bY))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (kernelSub_mNml_of_iso h D bX bY))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (kernelSub_mNnl_of_iso h D bX bY))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (kernelSub_mNdist_of_iso h D bX bY))))

/-- `thm:kernels` for `K`-valued tables, conditional on the classification
disjunction `IsModel13Gen`. -/
theorem thm_kernelsGen_of_classification
    (hclass : ∀ A : Zpd.Dim7.Alg7Gen K, Zpd.Dim7Gen.InDecompClass A →
      Zpd.Dim7Gen.IsModel13Gen (K := K) A)
    {A : Zpd.Dim7.Alg7Gen K} (hA : Zpd.Dim7Gen.InDecompClass A)
    (D : Decomp A)
    (bX : Module.Basis (Fin 3) K D.X1) (bY : Module.Basis (Fin 3) K D.Y1) :
    ZpdDim7KernelNF.IsKernelNormalForm (K := K) (kernelSub A D bX bY) :=
  kernelSub_isKernelNormalForm_of_iso_disjunction (hclass A hA) D bX bY

/-- `thm:kernels` for an arbitrary based seven-dimensional algebra, with the
kernel slice computed in its `ofBasis` coordinate model. -/
theorem thm_kernelsGen_ofBasis_of_classification
    (hclass : ∀ A : Zpd.Dim7.Alg7Gen K, Zpd.Dim7Gen.InDecompClass A →
      Zpd.Dim7Gen.IsModel13Gen (K := K) A)
    {A : Type*} [NonUnitalRing A] [Module K A]
    [IsScalarTower K A A] [SMulCommClass K A A]
    (b : Module.Basis (Fin 7) K A)
    (hA : Zpd.Dim7Gen.InDecompClass (Zpd.Dim7Gen.ofBasis (K := K) b))
    (D : Decomp (Zpd.Dim7Gen.ofBasis (K := K) b))
    (bX : Module.Basis (Fin 3) K D.X1) (bY : Module.Basis (Fin 3) K D.Y1) :
    ZpdDim7KernelNF.IsKernelNormalForm (K := K)
      (kernelSub (Zpd.Dim7Gen.ofBasis (K := K) b) D bX bY) :=
  thm_kernelsGen_of_classification hclass hA D bX bY


/-! ## Intrinsic arbitrary-algebra kernel slice -/

section Intrinsic

variable {A : Type*} [NonUnitalRing A] [Module K A]
  [IsScalarTower K A A] [SMulCommClass K A A]

/-- Left annihilator of an arbitrary nonunital `K`-algebra. -/
def annLOf (K : Type*) [Field K] (A : Type*) [NonUnitalRing A] [Module K A]
    [IsScalarTower K A A] [SMulCommClass K A A] : Submodule K A where
  carrier := {x | ∀ y : A, x * y = 0}
  add_mem' := by
    intro x x' hx hx' y
    rw [add_mul, hx y, hx' y, add_zero]
  zero_mem' := by
    intro y
    rw [zero_mul]
  smul_mem' := by
    intro c x hx y
    rw [smul_mul_assoc, hx y, smul_zero]

@[simp] lemma mem_annLOf (K : Type*) [Field K] (A : Type*) [NonUnitalRing A]
    [Module K A] [IsScalarTower K A A] [SMulCommClass K A A] {x : A} :
    x ∈ annLOf K A ↔ ∀ y : A, x * y = 0 := Iff.rfl

/-- Right annihilator of an arbitrary nonunital `K`-algebra. -/
def annROf (K : Type*) [Field K] (A : Type*) [NonUnitalRing A] [Module K A]
    [IsScalarTower K A A] [SMulCommClass K A A] : Submodule K A where
  carrier := {y | ∀ x : A, x * y = 0}
  add_mem' := by
    intro y y' hy hy' x
    rw [mul_add, hy x, hy' x, add_zero]
  zero_mem' := by
    intro x
    rw [mul_zero]
  smul_mem' := by
    intro c y hy x
    rw [mul_smul_comm, hy x, smul_zero]

@[simp] lemma mem_annROf (K : Type*) [Field K] (A : Type*) [NonUnitalRing A]
    [Module K A] [IsScalarTower K A A] [SMulCommClass K A A] {y : A} :
    y ∈ annROf K A ↔ ∀ x : A, x * y = 0 := Iff.rfl

/-- A decomposition `A = X₁ ⊕ X₀ = Y₁ ⊕ Y₀` of an arbitrary nonunital
`K`-algebra, with `X₀ ≤ Ann_l`, `Y₀ ≤ Ann_r` and `dim X₁ = dim Y₁ = 3`. -/
structure DecompOf (K : Type*) [Field K] (A : Type*) [NonUnitalRing A]
    [Module K A] [IsScalarTower K A A] [SMulCommClass K A A] where
  X1 : Submodule K A
  X0 : Submodule K A
  Y1 : Submodule K A
  Y0 : Submodule K A
  hX : IsCompl X1 X0
  hY : IsCompl Y1 Y0
  hX0 : X0 ≤ annLOf K A
  hY0 : Y0 ≤ annROf K A
  hX1 : Module.finrank K X1 = 3
  hY1 : Module.finrank K Y1 = 3

/-- The 3×3 multiplication-coefficient map for an arbitrary algebra and a
decomposition with chosen bases of `X1`, `Y1`. -/
noncomputable def betaMatOf (K : Type*) [Field K] (A : Type*) [NonUnitalRing A]
    [Module K A] [IsScalarTower K A A] [SMulCommClass K A A]
    (D : DecompOf K A) (bX : Module.Basis (Fin 3) K D.X1)
    (bY : Module.Basis (Fin 3) K D.Y1) :
    Matrix (Fin 3) (Fin 3) K →ₗ[K] A where
  toFun M := ∑ i : Fin 3, ∑ j : Fin 3,
    M i j • (((bX i : D.X1) : A) * ((bY j : D.Y1) : A))
  map_add' := by
    intro M N
    simp only [Matrix.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' := by
    intro c M
    change (∑ i : Fin 3, ∑ j : Fin 3,
        (c * M i j) • (((bX i : D.X1) : A) * ((bY j : D.Y1) : A))) =
      c • (∑ i : Fin 3, ∑ j : Fin 3,
        M i j • (((bX i : D.X1) : A) * ((bY j : D.Y1) : A)))
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [smul_smul]

@[simp] lemma betaMatOf_apply (K : Type*) [Field K] (A : Type*) [NonUnitalRing A]
    [Module K A] [IsScalarTower K A A] [SMulCommClass K A A]
    (D : DecompOf K A) (bX : Module.Basis (Fin 3) K D.X1)
    (bY : Module.Basis (Fin 3) K D.Y1) (M : Matrix (Fin 3) (Fin 3) K) :
    betaMatOf K A D bX bY M = ∑ i : Fin 3, ∑ j : Fin 3,
      M i j • (((bX i : D.X1) : A) * ((bY j : D.Y1) : A)) := rfl

/-- The kernel slice of an arbitrary nonunital `K`-algebra. -/
noncomputable def kernelSubOf (K : Type*) [Field K] (A : Type*) [NonUnitalRing A]
    [Module K A] [IsScalarTower K A A] [SMulCommClass K A A]
    (D : DecompOf K A) (bX : Module.Basis (Fin 3) K D.X1)
    (bY : Module.Basis (Fin 3) K D.Y1) :
    Submodule K (Matrix (Fin 3) (Fin 3) K) :=
  LinearMap.ker (betaMatOf K A D bX bY)

@[simp] lemma mem_kernelSubOf (K : Type*) [Field K] (A : Type*) [NonUnitalRing A]
    [Module K A] [IsScalarTower K A A] [SMulCommClass K A A]
    (D : DecompOf K A) (bX : Module.Basis (Fin 3) K D.X1)
    (bY : Module.Basis (Fin 3) K D.Y1) (M : Matrix (Fin 3) (Fin 3) K) :
    M ∈ kernelSubOf K A D bX bY ↔ betaMatOf K A D bX bY M = 0 := Iff.rfl

/-- One multiplication step on a subspace of an arbitrary nonunital
`K`-algebra. -/
def powStepOf (S : Submodule K A) : Submodule K A :=
  Submodule.span K {z : A | ∃ x ∈ S, ∃ y : A, z = x * y}

/-- Powers of an arbitrary nonunital `K`-algebra, indexed so that `apowOf 1`
is the square. -/
def apowOf : ℕ → Submodule K A
  | 0 => ⊤
  | n + 1 => powStepOf (apowOf n)

/-- The square of an arbitrary nonunital `K`-algebra. -/
def A2Of : Submodule K A := apowOf 1

/-- Definition 1.1 in intrinsic form: `dim A² = 5` and a decomposition
`A = X₁ ⊕ X₀ = Y₁ ⊕ Y₀` with `X₀ ≤ Ann_l`, `Y₀ ≤ Ann_r`, `dim X₁ = dim Y₁ = 3`. -/
def InDecompClassOf (K : Type*) [Field K] (A : Type*) [NonUnitalRing A]
    [Module K A] [IsScalarTower K A A] [SMulCommClass K A A] : Prop :=
  Module.finrank K (A2Of (K := K) (A := A)) = 5 ∧ Nonempty (DecompOf K A)

/-- `powStep` of the coordinate model is the image of `powStepOf`. -/
lemma powStep_ofBasis_map (b : Module.Basis (Fin 7) K A) (S : Submodule K A) :
    Zpd.Dim7Gen.powStep (Zpd.Dim7Gen.ofBasis (K := K) b)
        (S.map b.equivFun.toLinearMap) =
      (powStepOf S).map b.equivFun.toLinearMap := by
  rw [Zpd.Dim7Gen.powStep, powStepOf, Submodule.map_span]
  apply congrArg (Submodule.span K)
  ext w
  constructor
  · rintro ⟨x, ⟨a, ha, rfl⟩, y, rfl⟩
    refine ⟨a * b.equivFun.symm y, ⟨a, ha, b.equivFun.symm y, rfl⟩, ?_⟩
    have hy : b.equivFun (b.equivFun.symm y) = y := b.equivFun.apply_symm_apply y
    conv_rhs => rw [← hy]
    change b.equivFun (a * b.equivFun.symm y) =
      (Zpd.Dim7Gen.ofBasis b).mul (b.equivFun a) (b.equivFun (b.equivFun.symm y))
    rw [Zpd.Dim7Gen.equivFun_mul b]
  · rintro ⟨z, ⟨x, hx, y, rfl⟩, rfl⟩
    refine ⟨b.equivFun x, ⟨x, hx, rfl⟩, b.equivFun y, ?_⟩
    change b.equivFun (x * y) =
      (Zpd.Dim7Gen.ofBasis b).mul (b.equivFun x) (b.equivFun y)
    exact Zpd.Dim7Gen.equivFun_mul b x y

/-- `apow` of the coordinate model is the image of `apowOf`. -/
lemma apow_ofBasis_map (b : Module.Basis (Fin 7) K A) :
    ∀ n : ℕ, Zpd.Dim7Gen.apow (Zpd.Dim7Gen.ofBasis (K := K) b) n =
      (apowOf n).map b.equivFun.toLinearMap
  | 0 => by
      rw [Zpd.Dim7Gen.apow_zero]
      change ⊤ = Submodule.map b.equivFun.toLinearMap (⊤ : Submodule K A)
      rw [Submodule.map_top]
      exact (LinearMap.range_eq_top.mpr b.equivFun.surjective).symm
  | n + 1 => by
      change Zpd.Dim7Gen.powStep (Zpd.Dim7Gen.ofBasis (K := K) b)
          (Zpd.Dim7Gen.apow (Zpd.Dim7Gen.ofBasis (K := K) b) n) =
        (powStepOf (apowOf n)).map b.equivFun.toLinearMap
      rw [apow_ofBasis_map b n, powStep_ofBasis_map b (apowOf n)]

/-- The square of the coordinate model is the image of `A2Of`. -/
lemma A2_ofBasis_map (b : Module.Basis (Fin 7) K A) :
    Zpd.Dim7Gen.A2 (Zpd.Dim7Gen.ofBasis (K := K) b) =
      (A2Of (K := K) (A := A)).map b.equivFun.toLinearMap :=
  apow_ofBasis_map b 1

/-- Nilpotence in intrinsic form for an arbitrary nonunital `K`-algebra. -/
def IsNilpotentAlgOf (K : Type*) [Field K] (A : Type*) [NonUnitalRing A]
    [Module K A] [IsScalarTower K A A] [SMulCommClass K A A] : Prop :=
  ∃ n : ℕ, apowOf (K := K) (A := A) n = ⊥

/-- A power of the coordinate model vanishes exactly when the corresponding
intrinsic power vanishes. -/
lemma apow_eq_bot_iff_map (b : Module.Basis (Fin 7) K A) (n : ℕ) :
    Zpd.Dim7Gen.apow (Zpd.Dim7Gen.ofBasis (K := K) b) n = ⊥ ↔
      apowOf (K := K) (A := A) n = ⊥ := by
  rw [apow_ofBasis_map b n]
  constructor
  · intro h
    have hc := congrArg (Submodule.comap b.equivFun.toLinearMap) h
    rw [Submodule.comap_map_eq_of_injective b.equivFun.injective] at hc
    rw [hc]
    ext y
    exact b.equivFun.map_eq_zero_iff
  · intro h
    rw [h]
    ext y
    constructor
    · intro hy
      rcases (Submodule.mem_map.mp hy) with ⟨x, hx, rfl⟩
      rw [Submodule.mem_bot] at hx ⊢
      rw [hx, map_zero]
    · intro hy
      rw [Submodule.mem_bot] at hy
      rw [hy]
      exact Submodule.mem_map.mpr ⟨0, Submodule.zero_mem _, map_zero _⟩

/-- Nilpotence of the coordinate model is independent of the chosen basis. -/
lemma isNilpotentAlg_ofBasis_iff (b : Module.Basis (Fin 7) K A) :
    Zpd.Dim7Gen.IsNilpotentAlg (Zpd.Dim7Gen.ofBasis (K := K) b) ↔
      IsNilpotentAlgOf (K := K) (A := A) := by
  constructor
  · rintro ⟨n, hn⟩
    exact ⟨n, (apow_eq_bot_iff_map b n).mp hn⟩
  · rintro ⟨n, hn⟩
    exact ⟨n, (apow_eq_bot_iff_map b n).mpr hn⟩

/-- The coordinate decomposition of `ofBasis b` induced by a decomposition of
the arbitrary algebra `A`. -/
noncomputable abbrev ofBasisDecomp (b : Module.Basis (Fin 7) K A) (D : DecompOf K A) :
    Decomp (Zpd.Dim7Gen.ofBasis (K := K) b) :=
  { X1 := D.X1.map b.equivFun.toLinearMap
    X0 := D.X0.map b.equivFun.toLinearMap
    Y1 := D.Y1.map b.equivFun.toLinearMap
    Y0 := D.Y0.map b.equivFun.toLinearMap
    hX := Submodule.isCompl_map b.equivFun D.hX
    hY := Submodule.isCompl_map b.equivFun D.hY
    hX0 := by
      intro z hz
      rcases hz with ⟨x, hx, rfl⟩
      rw [Zpd.Dim7Gen.mem_AnnL]
      intro y
      have hy : b.equivFun (b.equivFun.symm y) = y := b.equivFun.apply_symm_apply y
      rw [← hy]
      change (Zpd.Dim7Gen.ofBasis b).mul (b.equivFun x)
        (b.equivFun (b.equivFun.symm y)) = 0
      rw [← Zpd.Dim7Gen.equivFun_mul b]
      rw [D.hX0 hx (b.equivFun.symm y), map_zero]
    hY0 := by
      intro z hz
      rcases hz with ⟨x, hx, rfl⟩
      rw [Zpd.Dim7Gen.mem_AnnR]
      intro y
      have hy : b.equivFun (b.equivFun.symm y) = y := b.equivFun.apply_symm_apply y
      rw [← hy]
      change (Zpd.Dim7Gen.ofBasis b).mul (b.equivFun (b.equivFun.symm y))
        (b.equivFun x) = 0
      rw [← Zpd.Dim7Gen.equivFun_mul b]
      rw [D.hY0 hx (b.equivFun.symm y), map_zero]
    hX1 := by
      rw [LinearEquiv.finrank_map_eq]
      exact D.hX1
    hY1 := by
      rw [LinearEquiv.finrank_map_eq]
      exact D.hY1 }

/-- An intrinsic decomposition-class hypothesis on `A` implies the
decomposition-class predicate on the coordinate model `ofBasis b`. -/
theorem inDecompClass_ofBasis_of_intrinsic (b : Module.Basis (Fin 7) K A)
    (h : InDecompClassOf (K := K) (A := A)) :
    Zpd.Dim7Gen.InDecompClass (Zpd.Dim7Gen.ofBasis (K := K) b) := by
  rcases h with ⟨hA2, ⟨D⟩⟩
  refine ⟨?_, ?_⟩
  · rw [A2_ofBasis_map b, LinearEquiv.finrank_map_eq]
    exact hA2
  · let E := ofBasisDecomp b D
    exact ⟨E.X1, E.X0, E.Y1, E.Y0, E.hX, E.hY, E.hX0, E.hY0, E.hX1, E.hY1⟩

/-- The intrinsic kernel slice equals the coordinate kernel slice of `ofBasis`
after mapping the decomposition and bases. -/
lemma kernelSub_ofBasisDecomp (b : Module.Basis (Fin 7) K A)
    (D : DecompOf K A) (bX : Module.Basis (Fin 3) K D.X1)
    (bY : Module.Basis (Fin 3) K D.Y1) :
    kernelSub (Zpd.Dim7Gen.ofBasis (K := K) b) (ofBasisDecomp b D)
      (bX.map (subMapEquiv b.equivFun D.X1))
      (bY.map (subMapEquiv b.equivFun D.Y1)) =
    kernelSubOf K A D bX bY := by
  ext M
  rw [mem_kernelSub, mem_kernelSubOf]
  have hbeta : betaMat (Zpd.Dim7Gen.ofBasis (K := K) b) (ofBasisDecomp b D)
        (bX.map (subMapEquiv b.equivFun D.X1))
        (bY.map (subMapEquiv b.equivFun D.Y1)) M =
      b.equivFun (betaMatOf K A D bX bY M) := by
    rw [betaMat_apply]
    simp only [map_sum, map_smul, betaMatOf_apply]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [Zpd.Dim7Gen.equivFun_mul b]
    simp only [Module.Basis.map_apply, subMapEquiv_coe]
  rw [hbeta, LinearEquiv.map_eq_zero_iff]

/-- `thm:kernels` in intrinsic form for an arbitrary based seven-dimensional
nonunital `K`-algebra, conditional on the `K`-valued classification
disjunction. -/
theorem thm_kernels_intrinsic_of_classification
    (hclass : ∀ A : Zpd.Dim7.Alg7Gen K, Zpd.Dim7Gen.InDecompClass A →
      Zpd.Dim7Gen.IsModel13Gen (K := K) A)
    (b : Module.Basis (Fin 7) K A)
    (hA : InDecompClassOf (K := K) (A := A))
    (D : DecompOf K A) (bX : Module.Basis (Fin 3) K D.X1)
    (bY : Module.Basis (Fin 3) K D.Y1) :
    ZpdDim7KernelNF.IsKernelNormalForm (K := K) (kernelSubOf K A D bX bY) := by
  have hgen : Zpd.Dim7Gen.InDecompClass (Zpd.Dim7Gen.ofBasis (K := K) b) :=
    inDecompClass_ofBasis_of_intrinsic b hA
  have h := thm_kernelsGen_of_classification hclass hgen (ofBasisDecomp b D)
    (bX.map (subMapEquiv b.equivFun D.X1))
    (bY.map (subMapEquiv b.equivFun D.Y1))
  rwa [kernelSub_ofBasisDecomp] at h

end Intrinsic

/-! ## Independence from the choice of basis -/

/-- Coordinate models attached to two bases of the same algebra are
isomorphic. -/
theorem isIso_ofBasis_ofBasis {A : Type*} [NonUnitalRing A] [Module K A]
    [IsScalarTower K A A] [SMulCommClass K A A]
    (b b' : Module.Basis (Fin 7) K A) :
    Zpd.Dim7Gen.IsIso (Zpd.Dim7Gen.ofBasis (K := K) b)
      (Zpd.Dim7Gen.ofBasis (K := K) b') := by
  let e : V7 K ≃ₗ[K] V7 K := b.equivFun.symm.trans b'.equivFun
  refine ⟨e, ?_⟩
  intro x y
  have hx : b.equivFun (b.equivFun.symm x) = x := b.equivFun.apply_symm_apply x
  have hy : b.equivFun (b.equivFun.symm y) = y := b.equivFun.apply_symm_apply y
  have e_apply : ∀ z : V7 K, e z = b'.equivFun (b.equivFun.symm z) := by
    intro z
    rfl
  calc e ((Zpd.Dim7Gen.ofBasis (K := K) b).mul x y)
      = e ((Zpd.Dim7Gen.ofBasis (K := K) b).mul
          (b.equivFun (b.equivFun.symm x))
          (b.equivFun (b.equivFun.symm y))) := by rw [hx, hy]
    _ = e (b.equivFun (b.equivFun.symm x * b.equivFun.symm y)) := by
          rw [Zpd.Dim7Gen.equivFun_mul b]
    _ = b'.equivFun (b.equivFun.symm x * b.equivFun.symm y) := by
          rw [e_apply, b.equivFun.symm_apply_apply]
    _ = (Zpd.Dim7Gen.ofBasis (K := K) b').mul
          (b'.equivFun (b.equivFun.symm x))
          (b'.equivFun (b.equivFun.symm y)) := by
          rw [Zpd.Dim7Gen.equivFun_mul b']
    _ = (Zpd.Dim7Gen.ofBasis (K := K) b').mul (e x) (e y) := by
          rw [e_apply, e_apply]

/-- The `K`-valued main value `mAlgGen (ofBasis b)` does not depend on the
chosen basis. -/
theorem mAlgGen_ofBasis_eq_of_basis {A : Type*} [NonUnitalRing A] [Module K A]
    [IsScalarTower K A A] [SMulCommClass K A A]
    (b b' : Module.Basis (Fin 7) K A) :
    Zpd.Dim7Gen.mAlgGen (Zpd.Dim7Gen.ofBasis (K := K) b) =
      Zpd.Dim7Gen.mAlgGen (Zpd.Dim7Gen.ofBasis (K := K) b') :=
  Zpd.Dim7Gen.mAlgGen_eq_of_iso (isIso_ofBasis_ofBasis b b')

/-- Membership in the decomposition class is independent of the chosen
basis. -/
theorem inDecompClass_ofBasis_iff {A : Type*} [NonUnitalRing A] [Module K A]
    [IsScalarTower K A A] [SMulCommClass K A A]
    (b b' : Module.Basis (Fin 7) K A) :
    Zpd.Dim7Gen.InDecompClass (Zpd.Dim7Gen.ofBasis (K := K) b) ↔
      Zpd.Dim7Gen.InDecompClass (Zpd.Dim7Gen.ofBasis (K := K) b') :=
  Zpd.Dim7Gen.inDecompClass_iff_of_iso (isIso_ofBasis_ofBasis b b')

/-- Isomorphism to a fixed model is unaffected by changing the basis. -/
lemma isIso_model_iff_of_isIso {A B G : Zpd.Dim7.Alg7Gen K}
    (h : Zpd.Dim7Gen.IsIso A B) : Zpd.Dim7Gen.IsIso A G ↔ Zpd.Dim7Gen.IsIso B G := by
  constructor
  · intro hAG
    exact Zpd.Dim7Gen.isIso_trans (Zpd.Dim7Gen.isIso_symm h) hAG
  · intro hBG
    exact Zpd.Dim7Gen.isIso_trans h hBG

/-- Model membership `IsModel13Gen` is independent of the chosen basis. -/
theorem isModel13Gen_ofBasis_iff {A : Type*} [NonUnitalRing A] [Module K A]
    [IsScalarTower K A A] [SMulCommClass K A A]
    (b b' : Module.Basis (Fin 7) K A) :
    Zpd.Dim7Gen.IsModel13Gen (K := K) (Zpd.Dim7Gen.ofBasis (K := K) b) ↔
      Zpd.Dim7Gen.IsModel13Gen (K := K) (Zpd.Dim7Gen.ofBasis (K := K) b') := by
  have h := isIso_ofBasis_ofBasis (K := K) b b'
  unfold Zpd.Dim7Gen.IsModel13Gen
  repeat rw [isIso_model_iff_of_isIso h]

/-- `thm:main` in intrinsic form for an arbitrary based seven-dimensional
nonunital `K`-algebra, conditional on the `K`-valued classification
disjunction. -/
theorem thm_main_intrinsic_of_classification
    (hclass : ∀ A : Zpd.Dim7.Alg7Gen K, Zpd.Dim7Gen.InDecompClass A →
      Zpd.Dim7Gen.IsModel13Gen (K := K) A)
    {A : Type*} [NonUnitalRing A] [Module K A]
    [IsScalarTower K A A] [SMulCommClass K A A]
    (b : Module.Basis (Fin 7) K A)
    (hA : InDecompClassOf (K := K) (A := A)) :
    Zpd.Dim7Gen.mAlgGen (Zpd.Dim7Gen.ofBasis (K := K) b) = 41 ∨
      Zpd.Dim7Gen.mAlgGen (Zpd.Dim7Gen.ofBasis (K := K) b) = 40 :=
  Zpd.Dim7Gen.thm_mainGen_ofBasis_of_classification hclass b
    (inDecompClass_ofBasis_of_intrinsic b hA)

/-- Combined `thm:main` and `thm:kernels` for arbitrary based algebras,
conditional only on the `K`-valued classification disjunction. -/
theorem thm_main_kernelsGen_of_classification
    (hclass : ∀ A : Zpd.Dim7.Alg7Gen K, Zpd.Dim7Gen.InDecompClass A →
      Zpd.Dim7Gen.IsModel13Gen (K := K) A)
    {A : Zpd.Dim7.Alg7Gen K} (hA : Zpd.Dim7Gen.InDecompClass A)
    (D : Decomp A) (bX : Module.Basis (Fin 3) K D.X1)
    (bY : Module.Basis (Fin 3) K D.Y1) :
    (Zpd.Dim7Gen.mAlgGen A = 41 ∨ Zpd.Dim7Gen.mAlgGen A = 40) ∧
      ZpdDim7KernelNF.IsKernelNormalForm (K := K) (kernelSub A D bX bY) :=
  ⟨(Zpd.Dim7Gen.thm_mainGen_of_classification hclass hA).2,
    thm_kernelsGen_of_classification hclass hA D bX bY⟩

/-- Combined intrinsic `thm:main` and `thm:kernels` for arbitrary based
algebras, conditional only on the `K`-valued classification disjunction. -/
theorem thm_main_kernels_intrinsic_of_classification
    (hclass : ∀ A : Zpd.Dim7.Alg7Gen K, Zpd.Dim7Gen.InDecompClass A →
      Zpd.Dim7Gen.IsModel13Gen (K := K) A)
    {A : Type*} [NonUnitalRing A] [Module K A]
    [IsScalarTower K A A] [SMulCommClass K A A]
    (b : Module.Basis (Fin 7) K A)
    (hA : InDecompClassOf (K := K) (A := A))
    (D : DecompOf K A) (bX : Module.Basis (Fin 3) K D.X1)
    (bY : Module.Basis (Fin 3) K D.Y1) :
    (Zpd.Dim7Gen.mAlgGen (Zpd.Dim7Gen.ofBasis (K := K) b) = 41 ∨
        Zpd.Dim7Gen.mAlgGen (Zpd.Dim7Gen.ofBasis (K := K) b) = 40) ∧
      ZpdDim7KernelNF.IsKernelNormalForm (K := K) (kernelSubOf K A D bX bY) :=
  ⟨thm_main_intrinsic_of_classification hclass b hA,
    thm_kernels_intrinsic_of_classification hclass b hA D bX bY⟩

/-- Intrinsic nilpotent branch of `thm:kernels` for arbitrary based algebras,
conditional on the nilpotent classification disjunction for `Alg7Gen`. -/
theorem thm_kernels_intrinsic_nilpotent
    (hnilclass : ∀ A : Zpd.Dim7.Alg7Gen K, Zpd.Dim7Gen.InDecompClass A →
      Zpd.Dim7Gen.IsNilpotentAlg A →
      Zpd.Dim7Gen.IsIso A (Zpd.Dim7Gen.mNall (K := K)) ∨
        Zpd.Dim7Gen.IsIso A (Zpd.Dim7Gen.mNmn (K := K)) ∨
        Zpd.Dim7Gen.IsIso A (Zpd.Dim7Gen.mNml (K := K)) ∨
        Zpd.Dim7Gen.IsIso A (Zpd.Dim7Gen.mNnl (K := K)) ∨
        Zpd.Dim7Gen.IsIso A (Zpd.Dim7Gen.mNdist (K := K)))
    {A : Type*} [NonUnitalRing A] [Module K A]
    [IsScalarTower K A A] [SMulCommClass K A A]
    (b : Module.Basis (Fin 7) K A)
    (hA : InDecompClassOf (K := K) (A := A))
    (hnil : IsNilpotentAlgOf (K := K) (A := A))
    (D : DecompOf K A) (bX : Module.Basis (Fin 3) K D.X1)
    (bY : Module.Basis (Fin 3) K D.Y1) :
    ZpdDim7.LeftRightEquiv (K := K) (ZpdDim7.KC (K := K))
      (kernelSubOf K A D bX bY) := by
  have hgen : Zpd.Dim7Gen.InDecompClass (Zpd.Dim7Gen.ofBasis (K := K) b) :=
    inDecompClass_ofBasis_of_intrinsic b hA
  have hnilgen : Zpd.Dim7Gen.IsNilpotentAlg (Zpd.Dim7Gen.ofBasis (K := K) b) :=
    (isNilpotentAlg_ofBasis_iff (K := K) b).mpr hnil
  have h := thm_kernelsGen_nilpotent hnilclass hgen hnilgen (ofBasisDecomp b D)
    (bX.map (subMapEquiv b.equivFun D.X1))
    (bY.map (subMapEquiv b.equivFun D.Y1))
  rwa [kernelSub_ofBasisDecomp] at h

/-- Intrinsic nilpotent branch of `thm:main` for arbitrary based algebras,
conditional on the nilpotent classification disjunction for `Alg7Gen`. -/
theorem thm_main_intrinsic_nilpotent
    (hnilclass : ∀ A : Zpd.Dim7.Alg7Gen K, Zpd.Dim7Gen.InDecompClass A →
      Zpd.Dim7Gen.IsNilpotentAlg A →
      Zpd.Dim7Gen.IsIso A (Zpd.Dim7Gen.mNall (K := K)) ∨
        Zpd.Dim7Gen.IsIso A (Zpd.Dim7Gen.mNmn (K := K)) ∨
        Zpd.Dim7Gen.IsIso A (Zpd.Dim7Gen.mNml (K := K)) ∨
        Zpd.Dim7Gen.IsIso A (Zpd.Dim7Gen.mNnl (K := K)) ∨
        Zpd.Dim7Gen.IsIso A (Zpd.Dim7Gen.mNdist (K := K)))
    {A : Type*} [NonUnitalRing A] [Module K A]
    [IsScalarTower K A A] [SMulCommClass K A A]
    (b : Module.Basis (Fin 7) K A)
    (hA : InDecompClassOf (K := K) (A := A))
    (hnil : IsNilpotentAlgOf (K := K) (A := A)) :
    Zpd.Dim7Gen.mAlgGen (Zpd.Dim7Gen.ofBasis (K := K) b) = 41 :=
  thm_mainGen_nilpotent hnilclass (inDecompClass_ofBasis_of_intrinsic b hA)
    ((isNilpotentAlg_ofBasis_iff (K := K) b).mpr hnil)

end ZpdDim7GenKernelNF
