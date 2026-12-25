import Research.Zpd.MunnAmplification
import Research.Zpd.MunnTruncatedPaper
import Research.Zpd.MunnSmith

open Research.Zpd

open Polynomial
open scoped TensorProduct Matrix
open LinearMap
open Zpd.MunnAmp

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Zpd
namespace MunnDual

noncomputable section

variable {F : Type*} [Field F]

/-- The adjoined root `t` in `R_2 = F[t]/(t^2)`. -/
abbrev rkT (F : Type*) [Field F] : MunnTruncated.Rk F 2 :=
  AdjoinRoot.root (Polynomial.X ^ 2 : Polynomial F)

/-- The class of `t` in `R_2 = F[t]/(t^2)` is a square-zero element. -/
lemma rk2_t_mul_t : rkT F * rkT F = 0 := by
  have h := MunnTruncated.t_pow_eq_zero (F := F) 2 2 le_rfl
  simpa only [pow_two, rkT, MunnTruncated.t] using h

/-- The `F`-algebra hom `DualNumber F → R_2` sending `ε` to `t`. -/
noncomputable def dualToRk : DualNumber F →ₐ[F] MunnTruncated.Rk F 2 :=
  DualNumber.lift
    ⟨(Algebra.ofId F (MunnTruncated.Rk F 2), rkT F),
      ⟨rk2_t_mul_t (F := F), fun _ => mul_comm _ _⟩⟩

/-- `dualToRk` sends `ε` to `t`. -/
lemma dualToRk_eps : dualToRk (F := F) DualNumber.eps = rkT F := by
  simp only [dualToRk, DualNumber.lift_apply_eps]

/-- `X^2` evaluated at `ε` under the canonical algebra map is zero. -/
lemma poly_X_sq_eval₂_eps :
    (Polynomial.X ^ 2 : Polynomial F).eval₂
      ((Algebra.ofId F (DualNumber F) : F →ₐ[F] DualNumber F) : F →+* DualNumber F)
      DualNumber.eps = 0 := by
  rw [Polynomial.eval₂_X_pow]
  exact DualNumber.eps_pow_two

/-- The `F`-algebra hom `R_2 → DualNumber F` sending `t` to `ε`. -/
noncomputable def rkToDual : MunnTruncated.Rk F 2 →ₐ[F] DualNumber F :=
  AdjoinRoot.liftAlgHom (Polynomial.X ^ 2 : Polynomial F)
    (Algebra.ofId F (DualNumber F)) DualNumber.eps poly_X_sq_eval₂_eps

/-- `rkToDual` sends `t` to `ε`. -/
lemma rkToDual_t : rkToDual (F := F) (rkT F) = DualNumber.eps := by
  unfold rkToDual rkT
  exact AdjoinRoot.liftAlgHom_root (Polynomial.X ^ 2 : Polynomial F)
    (Algebra.ofId F (DualNumber F)) DualNumber.eps poly_X_sq_eval₂_eps

/-- The algebra equivalence `F[ε]/(ε²) ≃ F[t]/(t²)`. -/
noncomputable def dualEquivRk : DualNumber F ≃ₐ[F] MunnTruncated.Rk F 2 := by
  refine AlgEquiv.ofAlgHom dualToRk rkToDual ?_ ?_
  · apply AdjoinRoot.algHom_ext
    simp only [AlgHom.comp_apply, AlgHom.id_apply]
    rw [rkToDual_t, dualToRk_eps]
  · apply DualNumber.algHom_ext
    simp only [AlgHom.comp_apply, AlgHom.id_apply]
    rw [dualToRk_eps, rkToDual_t]


/-- Finrank of a submodule is invariant under a linear equivalence. -/
lemma finrank_map_linearEquiv {M N : Type*} [AddCommGroup M] [Module F M]
    [AddCommGroup N] [Module F N] (e : M ≃ₗ[F] N) (S : Submodule F M) :
    Module.finrank F ↥(Submodule.map e.toLinearMap S) = Module.finrank F ↥S :=
  (Submodule.equivMapOfInjective e.toLinearMap e.injective S).finrank_eq.symm

/-! ## Transport of the sandwich defect -/

section Transport

variable {ι : Type*} [Fintype ι]
variable {B B' : Type*} [Ring B] [Algebra F B] [Ring B'] [Algebra F B']

/-- Postcomposition of row vectors by an `F`-algebra equivalence. -/
def rowEquiv (e : B ≃ₐ[F] B') : Row ι B ≃ₗ[F] Row ι B' where
  toFun x := fun i => e (x i)
  invFun y := fun i => e.symm (y i)
  map_add' x y := by
    funext i
    exact map_add e (x i) (y i)
  map_smul' c x := by
    funext i
    exact map_smul e c (x i)
  left_inv x := by
    funext i
    exact e.symm_apply_apply (x i)
  right_inv y := by
    funext i
    exact e.apply_symm_apply (y i)

/-- Entry formula for `rowEquiv`. -/
@[simp]
lemma rowEquiv_apply (e : B ≃ₐ[F] B') (x : Row ι B) (i : ι) :
    rowEquiv e x i = e (x i) := rfl

/-- Entrywise application of an algebra equivalence to a matrix. -/
def mapMatrixAlg (e : B ≃ₐ[F] B') (P : Matrix ι ι B) : Matrix ι ι B' :=
  fun i j => e (P i j)

/-- Entry formula for `mapMatrixAlg`. -/
@[simp]
lemma mapMatrixAlg_apply (e : B ≃ₐ[F] B') (P : Matrix ι ι B) (i j : ι) :
    mapMatrixAlg e P i j = e (P i j) := rfl

/-- The sandwich bilinear map commutes with an algebra equivalence. -/
lemma sandwichBilin_mapMatrixAlg (e : B ≃ₐ[F] B') (P : Matrix ι ι B)
    (x y : Row ι B) :
    sandwichBilin (F := F) (mapMatrixAlg e P) (rowEquiv e x) (rowEquiv e y) =
      e (sandwichBilin (F := F) P x y) := by
  -- Push `e` through the finite double sum and the triple products.
  simp only [sandwichBilin_apply, rowEquiv_apply, mapMatrixAlg_apply, map_sum, map_mul]

/-- The tensor-square equivalence induced by an algebra equivalence. -/
def tensorRowEquiv (e : B ≃ₐ[F] B') :
    (Row ι B ⊗[F] Row ι B) ≃ₗ[F] (Row ι B' ⊗[F] Row ι B') :=
  TensorProduct.congr (rowEquiv e) (rowEquiv e)

/-- On pure tensors, `tensorRowEquiv` acts on both factors. -/
@[simp]
lemma tensorRowEquiv_tmul (e : B ≃ₐ[F] B') (x y : Row ι B) :
    tensorRowEquiv e (x ⊗ₜ[F] y) = rowEquiv e x ⊗ₜ[F] rowEquiv e y := by
  rw [tensorRowEquiv, TensorProduct.congr_tmul]

/-- Linearity of the sandwich tensor map under an algebra equivalence. -/
lemma sandwichTensor_mapMatrixAlg (e : B ≃ₐ[F] B') (P : Matrix ι ι B) :
    (sandwichTensor (F := F) (mapMatrixAlg e P)).comp (tensorRowEquiv e).toLinearMap =
      e.toLinearMap.comp (sandwichTensor (F := F) P) := by
  apply LinearMap.ext
  intro T
  induction T using TensorProduct.induction_on with
  | zero => simp only [LinearMap.comp_apply, map_zero]
  | tmul x y =>
      simp only [LinearMap.comp_apply, tensorRowEquiv_tmul, sandwichTensor_tmul]
      exact sandwichBilin_mapMatrixAlg e P x y
  | add u v hu hv =>
      simp only [LinearMap.comp_apply, map_add, hu, hv]

/-- Pointwise form of `sandwichTensor_mapMatrixAlg`. -/
lemma sandwichTensor_mapMatrixAlg_apply (e : B ≃ₐ[F] B') (P : Matrix ι ι B)
    (S : Row ι B ⊗[F] Row ι B) :
    sandwichTensor (F := F) (mapMatrixAlg e P) (tensorRowEquiv e S) =
      e (sandwichTensor (F := F) P S) := by
  -- Check the identity on pure tensors and extend linearly.
  induction S using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul x y =>
      simp only [tensorRowEquiv_tmul, sandwichTensor_tmul, sandwichBilin_mapMatrixAlg]
  | add u v hu hv => simp only [map_add, hu, hv]

/-- The sandwich kernel is carried to the sandwich kernel by an algebra equivalence. -/
lemma map_sandwichKernel (e : B ≃ₐ[F] B') (P : Matrix ι ι B) :
    Submodule.map (tensorRowEquiv e).toLinearMap (sandwichKernel (F := F) P) =
      sandwichKernel (F := F) (mapMatrixAlg e P) := by
  -- Use the pointwise commutation of the sandwich map with `e`.
  apply le_antisymm
  · rintro T ⟨S, hS, rfl⟩
    change sandwichTensor (F := F) P S = 0 at hS
    change sandwichTensor (F := F) (mapMatrixAlg e P) (tensorRowEquiv e S) = 0
    rw [sandwichTensor_mapMatrixAlg_apply, hS, map_zero]
  · intro T hT
    refine ⟨(tensorRowEquiv e).symm T, ?_, ?_⟩
    · change sandwichTensor (F := F) P ((tensorRowEquiv e).symm T) = 0
      apply e.injective
      rw [map_zero]
      change sandwichTensor (F := F) (mapMatrixAlg e P) T = 0 at hT
      rw [← sandwichTensor_mapMatrixAlg_apply e P ((tensorRowEquiv e).symm T),
        LinearEquiv.apply_symm_apply, hT]
    · exact LinearEquiv.apply_symm_apply (tensorRowEquiv e) T

/-- The zero-product tensor span is carried to the zero-product span by an
algebra equivalence. -/
lemma map_sandwichZ2 (e : B ≃ₐ[F] B') (P : Matrix ι ι B) :
    Submodule.map (tensorRowEquiv e).toLinearMap (sandwichZ2 (F := F) P) =
      sandwichZ2 (F := F) (mapMatrixAlg e P) := by
  apply le_antisymm
  · rw [sandwichZ2, Submodule.map_span, Submodule.span_le]
    rintro T ⟨S, hS, rfl⟩
    rcases hS with ⟨x, y, hxy, rfl⟩
    apply Submodule.subset_span
    refine ⟨rowEquiv e x, rowEquiv e y, ?_, ?_⟩
    · rw [sandwichBilin_mapMatrixAlg, hxy, map_zero]
    · exact tensorRowEquiv_tmul e x y
  · rw [sandwichZ2, Submodule.span_le]
    rintro T ⟨x', y', hxy', rfl⟩
    refine ⟨(rowEquiv e).symm x' ⊗ₜ[F] (rowEquiv e).symm y', ?_, ?_⟩
    · apply Submodule.subset_span
      refine ⟨(rowEquiv e).symm x', (rowEquiv e).symm y', ?_, rfl⟩
      apply e.injective
      rw [map_zero]
      have h := sandwichBilin_mapMatrixAlg e P
        ((rowEquiv e).symm x') ((rowEquiv e).symm y')
      rw [show rowEquiv e ((rowEquiv e).symm x') = x' from
            LinearEquiv.apply_symm_apply (rowEquiv e) x',
          show rowEquiv e ((rowEquiv e).symm y') = y' from
            LinearEquiv.apply_symm_apply (rowEquiv e) y',
          hxy'] at h
      exact h.symm
    · change tensorRowEquiv e ((rowEquiv e).symm x' ⊗ₜ[F] (rowEquiv e).symm y') = x' ⊗ₜ[F] y'
      rw [tensorRowEquiv_tmul, LinearEquiv.apply_symm_apply,
        LinearEquiv.apply_symm_apply]

/-- Finrank of the sandwich kernel is invariant under an algebra equivalence. -/
lemma finrank_sandwichKernel_algEquiv (e : B ≃ₐ[F] B') (P : Matrix ι ι B) :
    Module.finrank F (sandwichKernel (F := F) P) =
      Module.finrank F (sandwichKernel (F := F) (mapMatrixAlg e P)) := by
  rw [← map_sandwichKernel (F := F) e P]
  exact (finrank_map_linearEquiv (F := F)
    (M := Row ι B ⊗[F] Row ι B) (N := Row ι B' ⊗[F] Row ι B')
    (tensorRowEquiv e) (sandwichKernel (F := F) P)).symm

/-- Finrank of the zero-product span is invariant under an algebra equivalence. -/
lemma finrank_sandwichZ2_algEquiv (e : B ≃ₐ[F] B') (P : Matrix ι ι B) :
    Module.finrank F (sandwichZ2 (F := F) P) =
      Module.finrank F (sandwichZ2 (F := F) (mapMatrixAlg e P)) := by
  rw [← map_sandwichZ2 (F := F) e P]
  exact (finrank_map_linearEquiv (F := F)
    (M := Row ι B ⊗[F] Row ι B) (N := Row ι B' ⊗[F] Row ι B')
    (tensorRowEquiv e) (sandwichZ2 (F := F) P)).symm

/-- The reduced sandwich defect is invariant under an algebra equivalence. -/
lemma sandwichDefect_algEquiv [Module.Finite F B] [Module.Finite F B']
    (e : B ≃ₐ[F] B') (P : Matrix ι ι B) :
    sandwichDefect (F := F) P = sandwichDefect (F := F) (mapMatrixAlg e P) := by
  unfold sandwichDefect
  rw [finrank_sandwichKernel_algEquiv (F := F) e P,
    finrank_sandwichZ2_algEquiv (F := F) e P]

end Transport

/-! ## Transport of the sandwich defect along reindexing -/

section Reindex

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
variable {B : Type*} [Ring B] [Algebra F B]

/-- Reindexing of row vectors along an equivalence of index types. -/
def reindexRowEquiv (σ : ι ≃ κ) : Row ι B ≃ₗ[F] Row κ B where
  toFun x := fun k => x (σ.symm k)
  invFun y := fun i => y (σ i)
  map_add' x y := by
    funext k
    rfl
  map_smul' c x := by
    funext k
    rfl
  left_inv x := by
    funext i
    exact congrArg x (Equiv.symm_apply_apply σ i)
  right_inv y := by
    funext k
    exact congrArg y (Equiv.apply_symm_apply σ k)

/-- Entry formula for `reindexRowEquiv`. -/
lemma reindexRowEquiv_apply (σ : ι ≃ κ) (x : Row ι B) (k : κ) :
    reindexRowEquiv (F := F) σ x k = x (σ.symm k) := rfl

/-- Reindexing of a square matrix along an equivalence of index types. -/
def reindexMatrix (σ : ι ≃ κ) (P : Matrix ι ι B) : Matrix κ κ B :=
  fun k l => P (σ.symm k) (σ.symm l)

/-- Entry formula for `reindexMatrix`. -/
lemma reindexMatrix_apply (σ : ι ≃ κ) (P : Matrix ι ι B) (k l : κ) :
    reindexMatrix σ P k l = P (σ.symm k) (σ.symm l) := rfl

/-- The sandwich bilinear map is invariant under reindexing. -/
lemma sandwichBilin_reindexMatrix (σ : ι ≃ κ) (P : Matrix ι ι B)
    (x y : Row ι B) :
    sandwichBilin (F := F) (reindexMatrix σ P)
        (reindexRowEquiv (F := F) σ x) (reindexRowEquiv (F := F) σ y) =
      sandwichBilin (F := F) P x y := by
  -- Rewrite the double sum over `κ` as a double sum over `ι` using `σ`.
  simp only [sandwichBilin_apply, reindexRowEquiv_apply, reindexMatrix_apply]
  calc
    ∑ k : κ, ∑ l : κ,
        x (σ.symm k) * P (σ.symm k) (σ.symm l) * y (σ.symm l)
      = ∑ k : κ, ∑ j : ι,
          x (σ.symm k) * P (σ.symm k) j * y j := by
        apply Finset.sum_congr rfl
        intro k _
        exact Fintype.sum_equiv σ.symm
          (fun l : κ => x (σ.symm k) * P (σ.symm k) (σ.symm l) * y (σ.symm l))
          (fun j : ι => x (σ.symm k) * P (σ.symm k) j * y j)
          (fun l => rfl)
    _ = ∑ i : ι, ∑ j : ι, x i * P i j * y j := by
        exact Fintype.sum_equiv σ.symm
          (fun k : κ => ∑ j : ι, x (σ.symm k) * P (σ.symm k) j * y j)
          (fun i : ι => ∑ j : ι, x i * P i j * y j)
          (fun k => rfl)

/-- The tensor-square equivalence induced by reindexing. -/
def tensorReindexEquiv (σ : ι ≃ κ) :
    (Row ι B ⊗[F] Row ι B) ≃ₗ[F] (Row κ B ⊗[F] Row κ B) :=
  TensorProduct.congr (reindexRowEquiv (F := F) σ) (reindexRowEquiv (F := F) σ)

/-- On pure tensors, `tensorReindexEquiv` acts on both factors. -/
@[simp]
lemma tensorReindexEquiv_tmul (σ : ι ≃ κ) (x y : Row ι B) :
    tensorReindexEquiv (F := F) σ (x ⊗ₜ[F] y) =
      reindexRowEquiv (F := F) σ x ⊗ₜ[F] reindexRowEquiv (F := F) σ y := by
  rw [tensorReindexEquiv, TensorProduct.congr_tmul]

/-- Linearity of the sandwich tensor map under reindexing. -/
lemma sandwichTensor_reindexMatrix (σ : ι ≃ κ) (P : Matrix ι ι B) :
    (sandwichTensor (F := F) (reindexMatrix σ P)).comp (tensorReindexEquiv (F := F) σ).toLinearMap =
      sandwichTensor (F := F) P := by
  apply LinearMap.ext
  intro T
  induction T using TensorProduct.induction_on with
  | zero => simp only [LinearMap.comp_apply, map_zero]
  | tmul x y =>
      simp only [LinearMap.comp_apply, tensorReindexEquiv_tmul, sandwichTensor_tmul]
      exact sandwichBilin_reindexMatrix σ P x y
  | add u v hu hv =>
      simp only [LinearMap.comp_apply, map_add, hu, hv]

/-- Pointwise form of `sandwichTensor_reindexMatrix`. -/
lemma sandwichTensor_reindexMatrix_apply (σ : ι ≃ κ) (P : Matrix ι ι B)
    (S : Row ι B ⊗[F] Row ι B) :
    sandwichTensor (F := F) (reindexMatrix σ P)
        (tensorReindexEquiv (F := F) σ S) =
      sandwichTensor (F := F) P S := by
  induction S using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul x y =>
      simp only [tensorReindexEquiv_tmul, sandwichTensor_tmul,
        sandwichBilin_reindexMatrix]
  | add u v hu hv => simp only [map_add, hu, hv]

/-- The sandwich kernel is carried to the sandwich kernel by reindexing. -/
lemma map_sandwichKernel_reindexMatrix (σ : ι ≃ κ) (P : Matrix ι ι B) :
    Submodule.map (tensorReindexEquiv (F := F) σ).toLinearMap (sandwichKernel (F := F) P) =
      sandwichKernel (F := F) (reindexMatrix σ P) := by
  apply le_antisymm
  · rintro T ⟨S, hS, rfl⟩
    change sandwichTensor (F := F) P S = 0 at hS
    change sandwichTensor (F := F) (reindexMatrix σ P)
      (tensorReindexEquiv (F := F) σ S) = 0
    rw [sandwichTensor_reindexMatrix_apply, hS]
  · intro T hT
    refine ⟨(tensorReindexEquiv (F := F) σ).symm T, ?_, ?_⟩
    · change sandwichTensor (F := F) P ((tensorReindexEquiv (F := F) σ).symm T) = 0
      change sandwichTensor (F := F) (reindexMatrix σ P) T = 0 at hT
      rw [← sandwichTensor_reindexMatrix_apply (F := F) σ P
        ((tensorReindexEquiv (F := F) σ).symm T),
        LinearEquiv.apply_symm_apply, hT]
    · exact LinearEquiv.apply_symm_apply (tensorReindexEquiv (F := F) σ) T

/-- The zero-product span is carried to the zero-product span by reindexing. -/
lemma map_sandwichZ2_reindexMatrix (σ : ι ≃ κ) (P : Matrix ι ι B) :
    Submodule.map (tensorReindexEquiv (F := F) σ).toLinearMap (sandwichZ2 (F := F) P) =
      sandwichZ2 (F := F) (reindexMatrix σ P) := by
  apply le_antisymm
  · rw [sandwichZ2, Submodule.map_span, Submodule.span_le]
    rintro T ⟨S, hS, rfl⟩
    rcases hS with ⟨x, y, hxy, rfl⟩
    apply Submodule.subset_span
    refine ⟨reindexRowEquiv (F := F) σ x, reindexRowEquiv (F := F) σ y, ?_, ?_⟩
    · rw [sandwichBilin_reindexMatrix (F := F), hxy]
    · exact tensorReindexEquiv_tmul (F := F) σ x y
  · rw [sandwichZ2, Submodule.span_le]
    rintro T ⟨x', y', hxy', rfl⟩
    refine ⟨(reindexRowEquiv (F := F) σ).symm x' ⊗ₜ[F] (reindexRowEquiv (F := F) σ).symm y', ?_, ?_⟩
    · apply Submodule.subset_span
      refine ⟨(reindexRowEquiv (F := F) σ).symm x', (reindexRowEquiv (F := F) σ).symm y', ?_, rfl⟩
      have h := sandwichBilin_reindexMatrix (F := F) σ P
        ((reindexRowEquiv (F := F) σ).symm x') ((reindexRowEquiv (F := F) σ).symm y')
      rw [show reindexRowEquiv (F := F) σ ((reindexRowEquiv (F := F) σ).symm x') = x' from
            LinearEquiv.apply_symm_apply (reindexRowEquiv (F := F) σ) x',
          show reindexRowEquiv (F := F) σ ((reindexRowEquiv (F := F) σ).symm y') = y' from
            LinearEquiv.apply_symm_apply (reindexRowEquiv (F := F) σ) y',
          hxy'] at h
      exact h.symm
    · change tensorReindexEquiv (F := F) σ ((reindexRowEquiv (F := F) σ).symm x' ⊗ₜ[F] (reindexRowEquiv (F := F) σ).symm y') = x' ⊗ₜ[F] y'
      rw [tensorReindexEquiv_tmul, LinearEquiv.apply_symm_apply,
        LinearEquiv.apply_symm_apply]

/-- Finrank of the sandwich kernel is invariant under reindexing. -/
lemma finrank_sandwichKernel_reindex (σ : ι ≃ κ) (P : Matrix ι ι B) :
    Module.finrank F (sandwichKernel (F := F) P) =
      Module.finrank F (sandwichKernel (F := F) (reindexMatrix σ P)) := by
  rw [← map_sandwichKernel_reindexMatrix (F := F) σ P]
  exact (finrank_map_linearEquiv (F := F)
    (M := Row ι B ⊗[F] Row ι B) (N := Row κ B ⊗[F] Row κ B)
    (tensorReindexEquiv (F := F) σ) (sandwichKernel (F := F) P)).symm

/-- Finrank of the zero-product span is invariant under reindexing. -/
lemma finrank_sandwichZ2_reindex (σ : ι ≃ κ) (P : Matrix ι ι B) :
    Module.finrank F (sandwichZ2 (F := F) P) =
      Module.finrank F (sandwichZ2 (F := F) (reindexMatrix σ P)) := by
  rw [← map_sandwichZ2_reindexMatrix (F := F) σ P]
  exact (finrank_map_linearEquiv (F := F)
    (M := Row ι B ⊗[F] Row ι B) (N := Row κ B ⊗[F] Row κ B)
    (tensorReindexEquiv (F := F) σ) (sandwichZ2 (F := F) P)).symm

/-- The reduced sandwich defect is invariant under reindexing. -/
lemma sandwichDefect_reindex [Module.Finite F B] (σ : ι ≃ κ) (P : Matrix ι ι B) :
    sandwichDefect (F := F) P =
      sandwichDefect (F := F) (reindexMatrix σ P) := by
  unfold sandwichDefect
  rw [finrank_sandwichKernel_reindex (F := F) σ P,
    finrank_sandwichZ2_reindex (F := F) σ P]

end Reindex


/-! ## Smith type `(1,0)` over commutative rings -/

section SmithType

/-- Smith type `(1,0)` over a commutative ring: left-right equivalence by
matrices of unit determinant to a matrix unit. -/
def SmithTypeOneZeroOver (R : Type*) [CommRing R] {m : Type*} [Fintype m] [DecidableEq m]
    (Q : Matrix m m R) : Prop :=
  ∃ (i0 j0 : m) (U V : Matrix m m R),
    IsUnit U.det ∧ IsUnit V.det ∧ U * Q * V = Matrix.single i0 j0 (1 : R)

/-- For the dual numbers, `DualSmithTypeOneZero` is `SmithTypeOneZeroOver`. -/
lemma dualSmithTypeOneZero_iff_over {m : Type*} [Fintype m] [DecidableEq m]
    (Q : Matrix m m (DualNumber F)) :
    DualSmithTypeOneZero Q ↔ SmithTypeOneZeroOver (DualNumber F) Q := Iff.rfl

/-- A ring equivalence fixes matrix units. -/
lemma ringEquiv_mapMatrix_single {R S : Type*} [CommRing R] [CommRing S]
    (f : R ≃+* S) {m : Type*} [Fintype m] [DecidableEq m] (i0 j0 : m) :
    f.mapMatrix (Matrix.single i0 j0 (1 : R)) =
      Matrix.single i0 j0 (1 : S) := by
  ext i j
  simp only [RingEquiv.mapMatrix_apply, Matrix.map_apply, Matrix.single_apply]
  by_cases h : i0 = i ∧ j0 = j
  · rw [if_pos h, if_pos h, map_one]
  · rw [if_neg h, if_neg h, map_zero]

/-- `SmithTypeOneZeroOver` is invariant under a coefficient ring equivalence. -/
lemma smithTypeOneZeroOver_ringEquiv {R S : Type*} [CommRing R] [CommRing S]
    (f : R ≃+* S) {m : Type*} [Fintype m] [DecidableEq m]
    (Q : Matrix m m R) :
    SmithTypeOneZeroOver R Q ↔
      SmithTypeOneZeroOver S (f.mapMatrix Q) := by
  constructor
  · rintro ⟨i0, j0, U, V, hU, hV, hUV⟩
    refine ⟨i0, j0, f.mapMatrix U, f.mapMatrix V, ?_, ?_, ?_⟩
    · rw [← f.map_det U]
      exact RingHom.isUnit_map f.toRingHom hU
    · rw [← f.map_det V]
      exact RingHom.isUnit_map f.toRingHom hV
    · calc
        f.mapMatrix U * f.mapMatrix Q * f.mapMatrix V
            = f.mapMatrix (U * Q * V) := by
              rw [← map_mul, ← map_mul]
        _ = f.mapMatrix (Matrix.single i0 j0 (1 : R)) := by rw [hUV]
        _ = Matrix.single i0 j0 (1 : S) := ringEquiv_mapMatrix_single f i0 j0
  · rintro ⟨i0, j0, U, V, hU, hV, hUV⟩
    refine ⟨i0, j0, f.symm.mapMatrix U, f.symm.mapMatrix V, ?_, ?_, ?_⟩
    · rw [← f.symm.map_det U]
      exact RingHom.isUnit_map f.symm.toRingHom hU
    · rw [← f.symm.map_det V]
      exact RingHom.isUnit_map f.symm.toRingHom hV
    · have hQ : f.symm.mapMatrix (f.mapMatrix Q) = Q := by
        ext i j
        simp only [RingEquiv.mapMatrix_apply, Matrix.map_apply]
        exact f.symm_apply_apply (Q i j)
      calc
        f.symm.mapMatrix U * Q * f.symm.mapMatrix V
            = f.symm.mapMatrix U * f.symm.mapMatrix (f.mapMatrix Q) *
                f.symm.mapMatrix V := by rw [hQ]
        _ = f.symm.mapMatrix (U * f.mapMatrix Q * V) := by
              rw [← map_mul, ← map_mul]
        _ = f.symm.mapMatrix (Matrix.single i0 j0 (1 : S)) := by rw [hUV]
        _ = Matrix.single i0 j0 (1 : R) := ringEquiv_mapMatrix_single f.symm i0 j0

/-- Reindexing a matrix unit gives the corresponding matrix unit. -/
lemma reindexRingEquiv_single {R : Type*} [CommRing R] {m n : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (σ : m ≃ n) (i0 j0 : m) (r : R) :
    Matrix.reindexRingEquiv R σ (Matrix.single i0 j0 r) =
      Matrix.single (σ i0) (σ j0) r := by
  change (Matrix.single i0 j0 r).submatrix σ.symm σ.symm =
    Matrix.single (σ i0) (σ j0) r
  rw [Matrix.submatrix_single_equiv]
  simp only [Equiv.symm_symm]

/-- The matrix reindexing ring equivalence agrees with `reindexMatrix`. -/
lemma reindexRingEquiv_eq_reindexMatrix {R : Type*} [CommRing R] {m n : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (σ : m ≃ n) (P : Matrix m m R) :
    Matrix.reindexRingEquiv R σ P = reindexMatrix σ P := by
  ext i j
  rfl

/-- Reindexing twice along `σ` and `σ.symm` is the identity. -/
lemma reindexRingEquiv_symm_apply {R : Type*} [CommRing R] {m n : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (σ : m ≃ n) (Q : Matrix m m R) :
    Matrix.reindexRingEquiv R σ.symm (Matrix.reindexRingEquiv R σ Q) = Q := by
  rw [← Matrix.symm_reindexRingEquiv (R := R) σ]
  exact (Matrix.reindexRingEquiv R σ).left_inv Q

/-- `SmithTypeOneZeroOver` is invariant under reindexing. -/
lemma smithTypeOneZeroOver_reindex {R : Type*} [CommRing R] {m n : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (σ : m ≃ n) (Q : Matrix m m R) :
    SmithTypeOneZeroOver R Q ↔
      SmithTypeOneZeroOver R (reindexMatrix σ Q) := by
  rw [← reindexRingEquiv_eq_reindexMatrix (R := R) σ Q]
  constructor
  · rintro ⟨i0, j0, U, V, hU, hV, hUV⟩
    refine ⟨σ i0, σ j0, Matrix.reindexRingEquiv R σ U,
      Matrix.reindexRingEquiv R σ V, ?_, ?_, ?_⟩
    · change IsUnit (Matrix.det (Matrix.reindex σ σ U))
      rw [Matrix.det_reindex_self]
      exact hU
    · change IsUnit (Matrix.det (Matrix.reindex σ σ V))
      rw [Matrix.det_reindex_self]
      exact hV
    · calc
        Matrix.reindexRingEquiv R σ U * Matrix.reindexRingEquiv R σ Q *
            Matrix.reindexRingEquiv R σ V
          = Matrix.reindexRingEquiv R σ (U * Q * V) := by
            rw [← map_mul, ← map_mul]
        _ = Matrix.reindexRingEquiv R σ (Matrix.single i0 j0 (1 : R)) := by rw [hUV]
        _ = Matrix.single (σ i0) (σ j0) 1 := reindexRingEquiv_single σ i0 j0 1
  · rintro ⟨i0, j0, U, V, hU, hV, hUV⟩
    refine ⟨σ.symm i0, σ.symm j0, Matrix.reindexRingEquiv R σ.symm U,
      Matrix.reindexRingEquiv R σ.symm V, ?_, ?_, ?_⟩
    · change IsUnit (Matrix.det (Matrix.reindex σ.symm σ.symm U))
      rw [Matrix.det_reindex_self]
      exact hU
    · change IsUnit (Matrix.det (Matrix.reindex σ.symm σ.symm V))
      rw [Matrix.det_reindex_self]
      exact hV
    · calc
        Matrix.reindexRingEquiv R σ.symm U * Q * Matrix.reindexRingEquiv R σ.symm V
          = Matrix.reindexRingEquiv R σ.symm U *
              Matrix.reindexRingEquiv R σ.symm
                (Matrix.reindexRingEquiv R σ Q) *
              Matrix.reindexRingEquiv R σ.symm V := by
                rw [reindexRingEquiv_symm_apply σ Q]
        _ = Matrix.reindexRingEquiv R σ.symm
              (U * Matrix.reindexRingEquiv R σ Q * V) := by
                rw [← map_mul, ← map_mul]
        _ = Matrix.reindexRingEquiv R σ.symm (Matrix.single i0 j0 (1 : R)) := by
              rw [hUV]
        _ = Matrix.single (σ.symm i0) (σ.symm j0) 1 :=
              reindexRingEquiv_single σ.symm i0 j0 1

end SmithType

/-! ## Bridge between the two sandwich formulations on `Fin n` -/

section RkBridge

variable {n : ℕ}

/-- On `Fin n`, `Munn.FP` agrees with `sandwichBilin`. -/
lemma Munn_FP_eq_sandwichBilin (P : Matrix (Fin n) (Fin n) (MunnTruncated.Rk F 2)) :
    Munn.FP (F := F) P = sandwichBilin (F := F) P := by
  apply LinearMap.ext
  intro x
  apply LinearMap.ext
  intro y
  rfl

/-- On `Fin n`, `sandwichTensor` agrees with `Munn.tensorFP`. -/
lemma sandwichTensor_eq_munn_tensorFP (P : Matrix (Fin n) (Fin n) (MunnTruncated.Rk F 2)) :
    sandwichTensor (F := F) P = Munn.tensorFP (F := F) P := by
  unfold sandwichTensor Munn.tensorFP
  rw [Munn_FP_eq_sandwichBilin (F := F) P]

/-- On `Fin n`, `sandwichZ2` agrees with `Munn.Z2FP`. -/
lemma sandwichZ2_eq_munn_Z2FP (P : Matrix (Fin n) (Fin n) (MunnTruncated.Rk F 2)) :
    sandwichZ2 (F := F) P = Munn.Z2FP (F := F) P := by
  unfold sandwichZ2 Munn.Z2FP
  rw [Munn_FP_eq_sandwichBilin (F := F) P]

/-- On `Fin n`, `sandwichDefect` agrees with the Munn kernel/Z2 difference. -/
lemma sandwichDefect_eq_munn_defect (P : Matrix (Fin n) (Fin n) (MunnTruncated.Rk F 2)) :
    sandwichDefect (F := F) (B := MunnTruncated.Rk F 2) P =
      Module.finrank F (LinearMap.ker (Munn.tensorFP (F := F) P)) -
        Module.finrank F (Munn.Z2FP (F := F) P) := by
  unfold sandwichDefect sandwichKernel
  rw [sandwichTensor_eq_munn_tensorFP (F := F) P,
    sandwichZ2_eq_munn_Z2FP (F := F) P]

end RkBridge


/-! ## Arithmetic of the truncated criterion for `k = 2` -/

section DualArithmetic

/-- For `d ≤ 2`, `choose d 2 = 1` exactly when `d = 2`. -/
lemma choose_two_eq_one_iff_of_le_two {d : ℕ} (hd : d ≤ 2) :
    Nat.choose d 2 = 1 ↔ d = 2 := by
  constructor
  · intro h
    by_contra hne
    have hlt : d < 2 := lt_of_le_of_ne hd hne
    rw [Nat.choose_eq_zero_of_lt hlt] at h
    exact Nat.zero_ne_one h
  · intro h
    subst h
    exact Nat.choose_self 2

/-- The gap `d a 2` is at most two. -/
lemma d_le_two {n : ℕ} [NeZero n] {a : Fin n → ℕ} (hle : ∀ i, a i ≤ 2) :
    MunnTruncated.d a 2 ≤ 2 :=
  le_trans (MunnTruncated.d_le_c (k := 2) (n := n) (a := a) hle) (Nat.sub_le 2 (a 0))

/-- For sorted exponents bounded by two with `a 0 < 2`, the gap is two exactly
in Smith type `(1,0)`, i.e. one exponent `0` and all remaining exponents `2`. -/
lemma d_eq_two_iff {n : ℕ} [NeZero n] {a : Fin n → ℕ}
    (hmono : ∀ i j : Fin n, i ≤ j → a i ≤ a j)
    (hle : ∀ i, a i ≤ 2) (ha0 : a 0 < 2) :
    MunnTruncated.d a 2 = 2 ↔
      (a 0 = 0 ∧ ∀ i : Fin n, i ≠ 0 → a i = 2) := by
  constructor
  · intro hd
    by_cases hsec : MunnTruncated.secondVal a 2 = 2
    · have hc : MunnTruncated.d a 2 = MunnTruncated.c a 2 := by
        unfold MunnTruncated.d
        rw [if_pos hsec]
      have hsub : 2 - a 0 = 2 := by
        rw [MunnTruncated.c] at hc
        rw [hc] at hd
        exact hd
      have ha0eq : a 0 = 0 := by
        have hcancel : (2 - a 0) + a 0 = 2 :=
          Nat.sub_add_cancel (le_of_lt ha0)
        rw [hsub] at hcancel
        have hcancel' : 2 + a 0 = 2 + 0 := by
          simpa only [Nat.add_zero] using hcancel
        exact Nat.add_left_cancel hcancel'
      refine ⟨ha0eq, ?_⟩
      intro i hi
      by_cases h1 : 1 < n
      · let j1 : Fin n := ⟨1, h1⟩
        have hsec1 : MunnTruncated.secondVal a 2 = a j1 :=
          MunnTruncated.secondVal_eq_of_one_lt (k := 2) (n := n) (a := a) h1
        have haj1 : a j1 = 2 := by
          rw [← hsec1]
          exact hsec
        have hival : i.val ≠ 0 := by
          intro hv
          exact hi (Fin.ext hv)
        have hpos : 0 < i.val := Nat.pos_of_ne_zero hival
        have hj1le : (1 : ℕ) ≤ i.val := Nat.succ_le_of_lt hpos
        have hleij : a j1 ≤ a i := hmono j1 i hj1le
        rw [haj1] at hleij
        exact le_antisymm (hle i) hleij
      · have hnle : n ≤ 1 := le_of_not_gt h1
        have hval0 : i.val = 0 := by
          have hlt : i.val < 1 := lt_of_lt_of_le i.isLt hnle
          exact Nat.lt_one_iff.mp hlt
        exact absurd (Fin.ext hval0) hi
    · exfalso
      have hsub : MunnTruncated.secondVal a 2 - a 0 = 2 := by
        unfold MunnTruncated.d at hd
        rw [if_neg hsec] at hd
        exact hd
      have hge : 2 ≤ MunnTruncated.secondVal a 2 := by
        calc
          2 = MunnTruncated.secondVal a 2 - a 0 := hsub.symm
          _ ≤ MunnTruncated.secondVal a 2 := Nat.sub_le _ _
      have hle2 : MunnTruncated.secondVal a 2 ≤ 2 :=
        MunnTruncated.secondVal_le_k (k := 2) (n := n) (a := a) hle
      exact hsec (le_antisymm hle2 hge)
  · rintro ⟨ha0eq, hall⟩
    have hsec : MunnTruncated.secondVal a 2 = 2 := by
      by_cases h1 : 1 < n
      · rw [MunnTruncated.secondVal_eq_of_one_lt (k := 2) (n := n) (a := a) h1]
        apply hall
        intro h
        have hv : (1 : ℕ) = 0 := congrArg Fin.val h
        exact Nat.one_ne_zero hv
      · unfold MunnTruncated.secondVal
        rw [dif_neg h1]
    unfold MunnTruncated.d
    rw [if_pos hsec]
    rw [MunnTruncated.c, ha0eq]

/-- The truncated-criterion defect is one exactly in Smith type `(1,0)`. -/
lemma choose_d_eq_one_iff {n : ℕ} [NeZero n] {a : Fin n → ℕ}
    (hmono : ∀ i j : Fin n, i ≤ j → a i ≤ a j)
    (hle : ∀ i, a i ≤ 2) (ha0 : a 0 < 2) :
    Nat.choose (MunnTruncated.d a 2) 2 = 1 ↔
      (a 0 = 0 ∧ ∀ i : Fin n, i ≠ 0 → a i = 2) := by
  rw [choose_two_eq_one_iff_of_le_two (d_le_two hle)]
  exact d_eq_two_iff hmono hle ha0

/-- The truncated-criterion defect is zero outside Smith type `(1,0)`. -/
lemma choose_d_eq_zero_of_not {n : ℕ} [NeZero n] {a : Fin n → ℕ}
    (hmono : ∀ i j : Fin n, i ≤ j → a i ≤ a j)
    (hle : ∀ i, a i ≤ 2) (ha0 : a 0 < 2)
    (hnot : ¬ (a 0 = 0 ∧ ∀ i : Fin n, i ≠ 0 → a i = 2)) :
    Nat.choose (MunnTruncated.d a 2) 2 = 0 := by
  by_cases hd2 : MunnTruncated.d a 2 = 2
  · exact absurd ((d_eq_two_iff hmono hle ha0).mp hd2) hnot
  · have hlt : MunnTruncated.d a 2 < 2 := lt_of_le_of_ne (d_le_two hle) hd2
    exact Nat.choose_eq_zero_of_lt hlt

/-- The diagonal matrix with exponents `(0,2,...,2)` is the `(0,0)`-matrix unit. -/
lemma diagMat_good_eq_single {n : ℕ} [NeZero n] :
    MunnTruncatedPaper.diagMat (F := F) 2 n
        (fun i : Fin n => if i = 0 then 0 else 2) =
      Matrix.single 0 0 (1 : MunnTruncated.Rk F 2) := by
  ext i j
  rw [MunnTruncatedPaper.diagMat_apply, Matrix.single_apply]
  by_cases hi0 : i = 0
  · subst i
    by_cases hj0 : j = 0
    · subst j
      simp only [↓reduceIte, pow_zero, and_self]
    · rw [if_neg (fun h : (0 : Fin n) = j => hj0 h.symm)]
      rw [if_neg (fun h => hj0 h.2.symm)]
  · by_cases hij : i = j
    · subst j
      rw [if_pos rfl]
      rw [if_neg hi0]
      rw [MunnTruncated.t_pow_eq_zero (F := F) 2 2 le_rfl]
      rw [if_neg (fun h => hi0 h.1.symm)]
    · rw [if_neg hij]
      rw [if_neg (fun h => hij (h.1.symm.trans h.2))]

/-- The permutation matrix associated with a permutation is a unit of the matrix ring. -/
noncomputable def permGL (σ : Equiv.Perm (Fin n)) : GL (Fin n) (MunnTruncated.Rk F 2) :=
  ⟨σ.permMatrix (MunnTruncated.Rk F 2), (σ⁻¹).permMatrix (MunnTruncated.Rk F 2),
    by
      have h := Matrix.permMatrix_mul (R := MunnTruncated.Rk F 2) σ⁻¹ σ
      rw [inv_mul_cancel, Matrix.permMatrix_one] at h
      exact h.symm,
    by
      have h := Matrix.permMatrix_mul (R := MunnTruncated.Rk F 2) σ σ⁻¹
      rw [mul_inv_cancel, Matrix.permMatrix_one] at h
      exact h.symm⟩

/-- Underlying matrix of `permGL`. -/
@[simp]
lemma permGL_val (σ : Equiv.Perm (Fin n)) :
    ((permGL (F := F) σ : GL (Fin n) (MunnTruncated.Rk F 2)) :
      Matrix (Fin n) (Fin n) (MunnTruncated.Rk F 2)) =
    σ.permMatrix (MunnTruncated.Rk F 2) := rfl

/-- Row and column swaps move a matrix unit to the `(0,0)`-matrix unit. -/
lemma permMatrix_single_mul [NeZero n] (i0 j0 : Fin n) :
    (Equiv.swap 0 i0).permMatrix (MunnTruncated.Rk F 2) *
        Matrix.single i0 j0 (1 : MunnTruncated.Rk F 2) *
        (Equiv.swap 0 j0).permMatrix (MunnTruncated.Rk F 2) =
      Matrix.single 0 0 (1 : MunnTruncated.Rk F 2) := by
  rw [Matrix.mul_assoc]
  simp only [Equiv.Perm.permMatrix]
  rw [PEquiv.mul_toMatrix_toPEquiv, PEquiv.toMatrix_toPEquiv_mul]
  simp only [Matrix.submatrix_submatrix, Function.id_comp, Function.comp_id]
  rw [Matrix.submatrix_single_equiv]
  simp only [Equiv.symm_swap, Equiv.swap_apply_right]

end DualArithmetic


/-! ## Smith tuple characterization over `R_2 = F[t]/(t^2)` -/

section FinSmith

/-- Given Smith data `U Q V = diag(t^{a_i})` over `R_2`, the matrix `Q` has
Smith type `(1,0)` exactly when `a 0 = 0` and all other exponents are `2`. -/
lemma smithTypeOneZeroOver_fin_iff_good {n : ℕ} [NeZero n]
    (Q : Matrix (Fin n) (Fin n) (MunnTruncated.Rk F 2))
    (a : Fin n → ℕ) (U V : GL (Fin n) (MunnTruncated.Rk F 2))
    (hle : ∀ i, a i ≤ 2)
    (hmono : ∀ i j : Fin n, i < j → a i ≤ a j)
    (hUPV : (U : Matrix (Fin n) (Fin n) (MunnTruncated.Rk F 2)) * Q *
      (V : Matrix (Fin n) (Fin n) (MunnTruncated.Rk F 2)) =
      MunnTruncatedPaper.diagMat (F := F) 2 n a)
    (huniq : ∀ (b : Fin n → ℕ) (U' V' : GL (Fin n) (MunnTruncated.Rk F 2)),
      (∀ i, b i ≤ 2) → (∀ i j : Fin n, i < j → b i ≤ b j) →
      (U' : Matrix (Fin n) (Fin n) (MunnTruncated.Rk F 2)) * Q *
        (V' : Matrix (Fin n) (Fin n) (MunnTruncated.Rk F 2)) =
        MunnTruncatedPaper.diagMat (F := F) 2 n b →
      ∀ i, a i = b i) :
    SmithTypeOneZeroOver (MunnTruncated.Rk F 2) Q ↔
      (a 0 = 0 ∧ ∀ i : Fin n, i ≠ 0 → a i = 2) := by
  constructor
  · -- `(→)`: use Smith uniqueness against the explicit tuple `(0,2,...,2)`.
    rintro ⟨i0, j0, U0, V0, hU0, hV0, hUV0⟩
    have hU0unit : IsUnit U0 := (Matrix.isUnit_iff_isUnit_det U0).mpr hU0
    have hV0unit : IsUnit V0 := (Matrix.isUnit_iff_isUnit_det V0).mpr hV0
    let u0 : GL (Fin n) (MunnTruncated.Rk F 2) := hU0unit.unit
    let v0 : GL (Fin n) (MunnTruncated.Rk F 2) := hV0unit.unit
    have hu0 : (u0 : Matrix (Fin n) (Fin n) (MunnTruncated.Rk F 2)) = U0 :=
      IsUnit.unit_spec hU0unit
    have hv0 : (v0 : Matrix (Fin n) (Fin n) (MunnTruncated.Rk F 2)) = V0 :=
      IsUnit.unit_spec hV0unit
    let b : Fin n → ℕ := fun i => if i = 0 then 0 else 2
    have hb_le : ∀ i, b i ≤ 2 := by
      intro i
      by_cases hi : i = 0
      · simp only [b, hi, if_true]
        exact Nat.zero_le 2
      · simp only [b, hi, if_false]
        exact le_rfl
    have hb_mono : ∀ i j : Fin n, i < j → b i ≤ b j := by
      intro i j hij
      by_cases hi : i = 0
      · simp only [b, hi, if_true]
        exact Nat.zero_le _
      · have hj : j ≠ 0 := by
          intro h
          rw [h] at hij
          exact absurd hij (Nat.not_lt_zero i)
        simp only [b, hi, hj, if_false]
        exact le_rfl
    let U' : GL (Fin n) (MunnTruncated.Rk F 2) :=
      permGL (F := F) (Equiv.swap 0 i0) * u0
    let V' : GL (Fin n) (MunnTruncated.Rk F 2) :=
      v0 * permGL (F := F) (Equiv.swap 0 j0)
    -- Move the matrix unit `E_{i0 j0}` to `E_{00}` by row/column swaps.
    have hUV' : (U' : Matrix (Fin n) (Fin n) (MunnTruncated.Rk F 2)) * Q *
        (V' : Matrix (Fin n) (Fin n) (MunnTruncated.Rk F 2)) =
        MunnTruncatedPaper.diagMat (F := F) 2 n b := by
      have hdiag : MunnTruncatedPaper.diagMat (F := F) 2 n b =
          Matrix.single 0 0 (1 : MunnTruncated.Rk F 2) :=
        diagMat_good_eq_single (F := F) (n := n)
      have hU'val : (U' : Matrix (Fin n) (Fin n) (MunnTruncated.Rk F 2)) =
          (Equiv.swap 0 i0).permMatrix (MunnTruncated.Rk F 2) * U0 := by
        simp only [U', Units.val_mul, permGL_val, hu0]
      have hV'val : (V' : Matrix (Fin n) (Fin n) (MunnTruncated.Rk F 2)) =
          V0 * (Equiv.swap 0 j0).permMatrix (MunnTruncated.Rk F 2) := by
        simp only [V', Units.val_mul, permGL_val, hv0]
      rw [hdiag, hU'val, hV'val]
      calc
        ((Equiv.swap 0 i0).permMatrix (MunnTruncated.Rk F 2) * U0) * Q *
            (V0 * (Equiv.swap 0 j0).permMatrix (MunnTruncated.Rk F 2))
          = (Equiv.swap 0 i0).permMatrix (MunnTruncated.Rk F 2) * (U0 * Q * V0) *
              (Equiv.swap 0 j0).permMatrix (MunnTruncated.Rk F 2) := by
                simp only [Matrix.mul_assoc]
        _ = (Equiv.swap 0 i0).permMatrix (MunnTruncated.Rk F 2) *
              Matrix.single i0 j0 (1 : MunnTruncated.Rk F 2) *
              (Equiv.swap 0 j0).permMatrix (MunnTruncated.Rk F 2) := by
                rw [hUV0]
        _ = Matrix.single 0 0 (1 : MunnTruncated.Rk F 2) :=
              permMatrix_single_mul (F := F) i0 j0
    have hab := huniq b U' V' hb_le hb_mono hUV'
    refine ⟨?_, ?_⟩
    · have h0 := hab 0
      rw [h0]
      simp only [b, ↓reduceIte]
    · intro i hi
      have hi' := hab i
      rw [hi']
      simp only [b, hi, if_false]
  · -- `(←)`: the good tuple makes `diag(t^{a_i})` equal to the `(0,0)`-unit.
    rintro ⟨ha0eq, hall⟩
    let b : Fin n → ℕ := fun i => if i = 0 then 0 else 2
    have hab : a = b := by
      funext i
      by_cases hi : i = 0
      · subst hi
        rw [ha0eq]
        simp only [b, ↓reduceIte]
      · rw [hall i hi]
        simp only [b, hi, if_false]
    refine ⟨0, 0, (U : Matrix (Fin n) (Fin n) (MunnTruncated.Rk F 2)),
      (V : Matrix (Fin n) (Fin n) (MunnTruncated.Rk F 2)), ?_, ?_, ?_⟩
    · exact (Matrix.isUnit_iff_isUnit_det
        (U : Matrix (Fin n) (Fin n) (MunnTruncated.Rk F 2))).mp ⟨U, rfl⟩
    · exact (Matrix.isUnit_iff_isUnit_det
        (V : Matrix (Fin n) (Fin n) (MunnTruncated.Rk F 2))).mp ⟨V, rfl⟩
    · rw [hUPV, hab]
      exact diagMat_good_eq_single (F := F) (n := n)

end FinSmith

/-! ## The classification of the reduced defect over the dual numbers -/

section DualClassification

variable {F : Type*} [Field F]

/-- Over the dual numbers, the reduced defect is `1` exactly on Smith type
`(1,0)` and `0` otherwise (nonempty index type). -/
theorem dual_smith_defect_classification_nonempty {m : Type*} [Fintype m] [DecidableEq m]
    [Nonempty m] (Q : Matrix m m (DualNumber F)) :
    (DualSmithTypeOneZero Q ∧
        sandwichDefect (F := F) (B := DualNumber F) Q = 1) ∨
      (¬ DualSmithTypeOneZero Q ∧
        sandwichDefect (F := F) (B := DualNumber F) Q = 0) := by
  let n := Fintype.card m
  haveI hn : NeZero n :=
    (show NeZero (Fintype.card m) from inferInstance)
  -- Transport the dual-number matrix to `R_2 = F[t]/(t^2)` and reindex by `Fin`.
  let σ : m ≃ Fin n := Fintype.equivFin m
  let e : DualNumber F ≃ₐ[F] MunnTruncated.Rk F 2 := dualEquivRk (F := F)
  let Qrk : Matrix m m (MunnTruncated.Rk F 2) := mapMatrixAlg e Q
  let Qfin : Matrix (Fin n) (Fin n) (MunnTruncated.Rk F 2) := reindexMatrix σ Qrk
  have hmap_eq : e.toRingEquiv.mapMatrix Q = Qrk := by
    ext i j
    change e (Q i j) = mapMatrixAlg e Q i j
    rw [mapMatrixAlg_apply]
  have htype_map : DualSmithTypeOneZero Q ↔
      SmithTypeOneZeroOver (MunnTruncated.Rk F 2) Qrk := by
    have h1 := (dualSmithTypeOneZero_iff_over (F := F) Q).trans
      (smithTypeOneZeroOver_ringEquiv e.toRingEquiv Q)
    rw [hmap_eq] at h1
    exact h1
  have htype_fin : DualSmithTypeOneZero Q ↔
      SmithTypeOneZeroOver (MunnTruncated.Rk F 2) Qfin := by
    refine htype_map.trans ?_
    exact smithTypeOneZeroOver_reindex (R := MunnTruncated.Rk F 2) σ Qrk
  have hdef1 : sandwichDefect (F := F) (B := DualNumber F) Q =
      sandwichDefect (F := F) (B := MunnTruncated.Rk F 2) Qrk :=
    sandwichDefect_algEquiv (F := F) e Q
  have hdef2 : sandwichDefect (F := F) (B := MunnTruncated.Rk F 2) Qrk =
      sandwichDefect (F := F) (B := MunnTruncated.Rk F 2) Qfin :=
    sandwichDefect_reindex (F := F) σ Qrk
  have hdef : sandwichDefect (F := F) (B := DualNumber F) Q =
      sandwichDefect (F := F) (B := MunnTruncated.Rk F 2) Qfin :=
    hdef1.trans hdef2
  -- Obtain the Smith exponents and the uniqueness assertion for `Qfin`.
  rcases MunnSmith.paper_prop_smith F 2 (by norm_num : (1 : ℕ) ≤ 2) n Qfin with
    ⟨⟨a, U, V, hle, hmono, hUV⟩, huniq_smith⟩
  have hmono_le : ∀ i j : Fin n, i ≤ j → a i ≤ a j := by
    intro i j hij
    by_cases h : i = j
    · rw [h]
    · exact hmono i j (lt_of_le_of_ne hij h)
  have hUPV : (U : Matrix (Fin n) (Fin n) (MunnTruncated.Rk F 2)) * Qfin *
      (V : Matrix (Fin n) (Fin n) (MunnTruncated.Rk F 2)) =
      MunnTruncatedPaper.diagMat (F := F) 2 n a := by
    simpa only [MunnTruncatedPaper.diagMat, MunnSmith.truncT, MunnTruncated.t]
      using hUV
  have huniq : ∀ (b : Fin n → ℕ) (U' V' : GL (Fin n) (MunnTruncated.Rk F 2)),
      (∀ i, b i ≤ 2) → (∀ i j : Fin n, i < j → b i ≤ b j) →
      (U' : Matrix (Fin n) (Fin n) (MunnTruncated.Rk F 2)) * Qfin *
        (V' : Matrix (Fin n) (Fin n) (MunnTruncated.Rk F 2)) =
        MunnTruncatedPaper.diagMat (F := F) 2 n b →
      ∀ i, a i = b i := by
    intro b U' V' hb hbmono hUVb
    have hUVb' : (U' : Matrix (Fin n) (Fin n) (MunnSmith.Rk F 2)) * Qfin *
        (V' : Matrix (Fin n) (Fin n) (MunnSmith.Rk F 2)) =
        Matrix.diagonal (fun i => MunnSmith.truncT F 2 ^ b i) := by
      simpa only [MunnTruncatedPaper.diagMat, MunnSmith.truncT, MunnTruncated.t]
        using hUVb
    exact huniq_smith a b U V U' V' hle hb hmono hbmono hUV hUVb'
  have htype_good : SmithTypeOneZeroOver (MunnTruncated.Rk F 2) Qfin ↔
      (a 0 = 0 ∧ ∀ i : Fin n, i ≠ 0 → a i = 2) :=
    smithTypeOneZeroOver_fin_iff_good (F := F) Qfin a U V hle hmono hUPV huniq
  have hdefRk : sandwichDefect (F := F) (B := MunnTruncated.Rk F 2) Qfin =
      Module.finrank F (LinearMap.ker (Munn.tensorFP (F := F) Qfin)) -
        Module.finrank F (Munn.Z2FP (F := F) Qfin) :=
    sandwichDefect_eq_munn_defect (F := F) (n := n) Qfin
  -- Apply the truncated criterion at `k = 2` and split on whether `Qfin = 0`.
  have hcrit := MunnTruncatedPaper.paper_thm_truncated_criterion (F := F) (k := 2)
    (n := n) Qfin a U V hmono_le hle hUPV
  by_cases ha2 : a 0 = 2
  · have hcrit0 := hcrit.1 ha2
    have hdef0 : sandwichDefect (F := F) (B := MunnTruncated.Rk F 2) Qfin = 0 := by
      rw [hdefRk]
      exact hcrit0.1
    have hnotgood : ¬ (a 0 = 0 ∧ ∀ i : Fin n, i ≠ 0 → a i = 2) := by
      rintro ⟨h00, _⟩
      rw [ha2] at h00
      exact absurd h00 (Nat.succ_ne_zero 1)
    have hnottype : ¬ DualSmithTypeOneZero Q := by
      intro hD
      exact hnotgood (htype_good.mp ((htype_fin).mp hD))
    exact Or.inr ⟨hnottype, by rw [hdef, hdef0]⟩
  · have ha0lt : a 0 < 2 := lt_of_le_of_ne (hle 0) ha2
    have hcrit1 := hcrit.2 ha0lt
    have hdef_choose : sandwichDefect (F := F) (B := MunnTruncated.Rk F 2) Qfin =
        Nat.choose (MunnTruncated.d a 2) 2 := by
      rw [hdefRk]
      exact hcrit1.1
    by_cases hgood : a 0 = 0 ∧ ∀ i : Fin n, i ≠ 0 → a i = 2
    · have hchoose : Nat.choose (MunnTruncated.d a 2) 2 = 1 :=
        (choose_d_eq_one_iff hmono_le hle ha0lt).mpr hgood
      have hdef1 : sandwichDefect (F := F) (B := MunnTruncated.Rk F 2) Qfin = 1 := by
        rw [hdef_choose, hchoose]
      have hD : DualSmithTypeOneZero Q := htype_fin.mpr (htype_good.mpr hgood)
      exact Or.inl ⟨hD, by rw [hdef, hdef1]⟩
    · have hchoose0 : Nat.choose (MunnTruncated.d a 2) 2 = 0 :=
        choose_d_eq_zero_of_not hmono_le hle ha0lt hgood
      have hdef0 : sandwichDefect (F := F) (B := MunnTruncated.Rk F 2) Qfin = 0 := by
        rw [hdef_choose, hchoose0]
      have hnottype : ¬ DualSmithTypeOneZero Q := by
        intro hD
        exact hgood (htype_good.mp (htype_fin.mp hD))
      exact Or.inr ⟨hnottype, by rw [hdef, hdef0]⟩

/-- Over the dual numbers, the reduced defect is `1` exactly on Smith type
`(1,0)` and `0` otherwise, for any finite index type. -/
theorem dual_smith_defect_classification {m : Type*} [Fintype m] [DecidableEq m]
    (Q : Matrix m m (DualNumber F)) :
    (DualSmithTypeOneZero Q ∧
        sandwichDefect (F := F) (B := DualNumber F) Q = 1) ∨
      (¬ DualSmithTypeOneZero Q ∧
        sandwichDefect (F := F) (B := DualNumber F) Q = 0) := by
  by_cases hm : Nonempty m
  · haveI : Nonempty m := hm
    exact dual_smith_defect_classification_nonempty (F := F) Q
  · haveI : IsEmpty m := ⟨fun a => hm ⟨a⟩⟩
    have hrow : Subsingleton (Row m (DualNumber F)) :=
      ⟨fun x y => by funext i; exact (IsEmpty.false i).elim⟩
    have hzero : ∀ T : Row m (DualNumber F) ⊗[F] Row m (DualNumber F), T = 0 := by
      intro T
      induction T using TensorProduct.induction_on with
      | zero => rfl
      | tmul x y =>
          have hx : x = 0 := Subsingleton.elim x 0
          rw [hx, TensorProduct.zero_tmul]
      | add a b ha hb => rw [ha, hb]; exact zero_add 0
    have htensor : Subsingleton
        (Row m (DualNumber F) ⊗[F] Row m (DualNumber F)) :=
      ⟨fun x y => by rw [hzero x, hzero y]⟩
    have htop : ∀ (S : Submodule F
        (Row m (DualNumber F) ⊗[F] Row m (DualNumber F))), S = ⊤ := by
      intro S
      apply eq_top_iff.mpr
      intro x _
      have hx : x = 0 := Subsingleton.elim x 0
      rw [hx]
      exact S.zero_mem
    have hdef : sandwichDefect (F := F) (B := DualNumber F) Q = 0 := by
      unfold sandwichDefect
      rw [htop (sandwichKernel (F := F) Q), htop (sandwichZ2 (F := F) Q)]
      exact Nat.sub_self _
    have hnot : ¬ DualSmithTypeOneZero Q := by
      rintro ⟨i0, _⟩
      exact hm ⟨i0⟩
    exact Or.inr ⟨hnot, hdef⟩

/-- Corollary `cor:amplified-dual-criterion` (unconditional): over the dual
numbers the amplified Munn algebra `M(M_2(F[ε]/(ε²)), P)` is zero product
determined iff the block expansion `\\widehat P` does not have Smith type
`(1,0)`, and in the failing case the reduced defect equals `4`. -/
theorem paper_cor_amplified_dual_criterion
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (P : Matrix ι ι (dualMatrixAlg F)) :
    (IsZPDAlgebra (K := F) (A := Munn F ι (dualMatrixAlg F) P) ↔
      ¬ DualSmithTypeOneZero (blockP (ι := ι) (κ := Fin 2) P)) ∧
    (DualSmithTypeOneZero (blockP (ι := ι) (κ := Fin 2) P) →
      ¬ IsZPDAlgebra (K := F) (A := Munn F ι (dualMatrixAlg F) P) ∧
      sandwichDefect (F := F) (B := dualMatrixAlg F) P = 4) := by
  haveI hne : Nonempty (ι × Fin 2) :=
    ⟨(Classical.choice (inferInstance : Nonempty ι), (0 : Fin 2))⟩
  exact cor_amplified_dual_criterion_of_smith (F := F) P
    (fun Q => dual_smith_defect_classification (F := F) Q)

/-- Alias for `paper_cor_amplified_dual_criterion`. -/
theorem cor_amplified_dual_criterion
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (P : Matrix ι ι (dualMatrixAlg F)) :
    (IsZPDAlgebra (K := F) (A := Munn F ι (dualMatrixAlg F) P) ↔
      ¬ DualSmithTypeOneZero (blockP (ι := ι) (κ := Fin 2) P)) ∧
    (DualSmithTypeOneZero (blockP (ι := ι) (κ := Fin 2) P) →
      ¬ IsZPDAlgebra (K := F) (A := Munn F ι (dualMatrixAlg F) P) ∧
      sandwichDefect (F := F) (B := dualMatrixAlg F) P = 4) :=
  paper_cor_amplified_dual_criterion (F := F) P

end DualClassification

end

end MunnDual
end Zpd