import Research.Zpd.MunnSemisimple
import Research.Zpd.MunnAmplification

open Research.Zpd

/-!
# Structural isomorphisms of the Munn construction (member m2, direction d8)

This file develops algebra-level structural results around the Munn algebra
`Munn F ι A P` (`X * Y = X P Y`) and their consequences for zero-product
determinedness (`IsZPDAlgebra`) and zero-product balancedness
(`IsZeroProductBalanced`):

1. Transfer of `IsZPDAlgebra` and `IsZeroProductBalanced` along an invertible
   multiplicative linear map and along an `AlgEquiv` (possibly non-unital).
2. The direct-product decomposition
   `Munn F κ (∀ i, A i) P ≃ₐ[F] ∀ i, Munn F κ (A i) (componentP P i)`,
   the bridge `Munn F (Fin n) B P ≃ₐ[F] MunnAlg F B n P`, and the resulting
   product criteria for zpd and zpb of Munn algebras.
3. The opposite-algebra isomorphism
   `(Munn F κ A P)ᵒᵖ ≃ₐ[F] Munn F κ Aᵒᵖ Pᵀ` (transpose of the sandwich
   matrix over the opposite ring) and invariance of zpd/zpb under passing to
   the opposite algebra and under transposing the sandwich matrix.
4. The product decomposition for the paper's `MunnPaperM.MunnAlg` model and
   for the `MatProd ι D k` coefficient algebra.

The finite-product theorems are stated for an arbitrary finite family of
coefficient rings `A : ι → Type*`; the binary product `A₁ × A₂` is the special
case `ι = Bool` (or `Fin 2` with `Fin.cases`), and the block-diagonal index
splitting follows by taking a block-diagonal sandwich matrix.
-/

open scoped TensorProduct
open LinearMap

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Zpd
namespace MunnStruct

/-! ## Part 1: transfer of zpd and zpb along multiplicative linear equivalences -/

section Transfer

variable {F : Type*} [Field F] {X Y : Type*}
  [NonUnitalNonAssocRing X] [Module F X] [IsScalarTower F X X] [SMulCommClass F X X]
  [NonUnitalNonAssocRing Y] [Module F Y] [IsScalarTower F Y Y] [SMulCommClass F Y Y]

/-- `IsZeroProductBalanced` is the bilinear-map zero-product balancedness
`IsZPBBilin` applied to the multiplication bilinear map. -/
lemma isZeroProductBalanced_iff_isZPBBilin_mulBilin :
    IsZeroProductBalanced (K := F) (A := X) ↔
      Zpd.MunnPaperB.IsZPBBilin (Research.Zpd.mulBilin (K := F) (A := X)) := by
  rfl

/-- Zero-product determinedness transfers both ways along an invertible
multiplicative linear map. -/
theorem isZPDAlgebra_congr_mulEquiv (e : X ≃ₗ[F] Y)
    (hmul : ∀ x y : X, e (x * y) = e x * e y) :
    IsZPDAlgebra (K := F) (A := X) ↔ IsZPDAlgebra (K := F) (A := Y) := by
  constructor
  · -- forward direction: existing transfer lemma of `MunnAmplification`
    exact Zpd.MunnAmp.isZPDAlgebra_of_mulEquiv (F := F) e hmul
  · -- reverse direction: apply the forward transfer to the inverse map
    intro hY
    have hmul_symm : ∀ y z : Y, e.symm (y * z) = e.symm y * e.symm z := by
      intro y z
      apply e.injective
      rw [e.apply_symm_apply, hmul, e.apply_symm_apply, e.apply_symm_apply]
    exact Zpd.MunnAmp.isZPDAlgebra_of_mulEquiv (F := F) e.symm hmul_symm hY

/-- Zero-product balancedness transfers both ways along an invertible
multiplicative linear map. -/
theorem isZeroProductBalanced_congr_mulEquiv (e : X ≃ₗ[F] Y)
    (hmul : ∀ x y : X, e (x * y) = e x * e y) :
    IsZeroProductBalanced (K := F) (A := X) ↔
      IsZeroProductBalanced (K := F) (A := Y) := by
  rw [isZeroProductBalanced_iff_isZPBBilin_mulBilin (F := F) (X := X),
    isZeroProductBalanced_iff_isZPBBilin_mulBilin (F := F) (X := Y)]
  refine Zpd.MunnPaperB.isZPBBilin_congr_equiv (F := F) e
    (Research.Zpd.mulBilin (K := F) (A := X)) (Research.Zpd.mulBilin (K := F) (A := Y)) ?_
  intro x y
  exact (hmul x y).symm

/-- Zero-product determinedness transfers both ways along a (possibly
non-unital) algebra equivalence. -/
theorem isZPDAlgebra_congr_algEquiv (e : X ≃ₐ[F] Y) :
    IsZPDAlgebra (K := F) (A := X) ↔ IsZPDAlgebra (K := F) (A := Y) :=
  isZPDAlgebra_congr_mulEquiv (F := F) e.toLinearEquiv (fun x y => e.map_mul x y)

/-- Zero-product balancedness transfers both ways along a (possibly
non-unital) algebra equivalence. -/
theorem isZeroProductBalanced_congr_algEquiv (e : X ≃ₐ[F] Y) :
    IsZeroProductBalanced (K := F) (A := X) ↔
      IsZeroProductBalanced (K := F) (A := Y) :=
  isZeroProductBalanced_congr_mulEquiv (F := F) e.toLinearEquiv
    (fun x y => e.map_mul x y)

end Transfer

/-! ## Part 2: product decomposition of Munn algebras -/

section MunnProduct

variable {F : Type*} [Field F]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {κ : Type*} [Fintype κ] [DecidableEq κ]
variable {A : ι → Type*} [∀ i, Ring (A i)] [∀ i, Algebra F (A i)]

/-- The `i`-th component of a matrix over a product algebra. -/
def componentMat (M : Matrix κ κ (∀ i, A i)) (i : ι) : Matrix κ κ (A i) :=
  fun a b => M a b i

/-- The `i`-th component of a sandwich matrix over a product algebra. -/
def componentP (P : Matrix κ κ (∀ i, A i)) (i : ι) : Matrix κ κ (A i) :=
  componentMat P i

/-- Entry formula for `componentMat`. -/
@[simp]
lemma componentMat_apply (M : Matrix κ κ (∀ i, A i)) (i : ι) (a b : κ) :
    componentMat M i a b = M a b i := rfl

/-- Componentwise matrix multiplication over a product algebra. -/
lemma componentMat_mul (M N : Matrix κ κ (∀ i, A i)) (i : ι) :
    componentMat (M * N) i = componentMat M i * componentMat N i := by
  ext a b
  simp only [componentMat, Matrix.mul_apply, Finset.sum_apply, Pi.mul_apply]

/-- The `i`-th Munn-algebra component of an element of a Munn algebra over a
product algebra. -/
def munnComponent (P : Matrix κ κ (∀ i, A i)) (X : Zpd.MunnAmp.Munn F κ (∀ i, A i) P)
    (i : ι) : Zpd.MunnAmp.Munn F κ (A i) (componentP P i) :=
  ⟨componentMat X.mat i⟩

/-- The `i`-th component depends only on the matrix of `X`. -/
@[simp]
lemma munnComponent_mat (P : Matrix κ κ (∀ i, A i)) (X : Zpd.MunnAmp.Munn F κ (∀ i, A i) P)
    (i : ι) : (munnComponent P X i).mat = componentMat X.mat i := rfl

/-- Reassembly of an element of a Munn algebra over a product algebra from its
components. -/
def munnProductAssemble (P : Matrix κ κ (∀ i, A i))
    (Y : ∀ i, Zpd.MunnAmp.Munn F κ (A i) (componentP P i)) :
    Zpd.MunnAmp.Munn F κ (∀ i, A i) P :=
  ⟨fun a b i => (Y i).mat a b⟩

/-- The linear equivalence between a Munn algebra over a product algebra and
the product of the component Munn algebras. -/
noncomputable def munnProdEquiv (P : Matrix κ κ (∀ i, A i)) :
    Zpd.MunnAmp.Munn F κ (∀ i, A i) P ≃ₗ[F]
      (∀ i, Zpd.MunnAmp.Munn F κ (A i) (componentP P i)) where
  toFun X := munnComponent P X
  invFun := munnProductAssemble P
  map_add' X Y := by
    funext i
    apply Zpd.MunnAmp.Munn.ext
    change componentMat (X.mat + Y.mat) i = componentMat X.mat i + componentMat Y.mat i
    rfl
  map_smul' c X := by
    funext i
    apply Zpd.MunnAmp.Munn.ext
    change componentMat (c • X.mat) i = c • componentMat X.mat i
    rfl
  left_inv X := by
    apply Zpd.MunnAmp.Munn.ext
    ext a b i
    rfl
  right_inv Y := by
    funext i
    apply Zpd.MunnAmp.Munn.ext
    ext a b
    rfl

/-- The product equivalence maps a Munn product to the componentwise Munn
product. -/
lemma munnProdEquiv_mul (P : Matrix κ κ (∀ i, A i))
    (X Y : Zpd.MunnAmp.Munn F κ (∀ i, A i) P) :
    munnProdEquiv (F := F) P (X * Y) =
      munnProdEquiv (F := F) P X * munnProdEquiv (F := F) P Y := by
  funext i
  apply Zpd.MunnAmp.Munn.ext
  change componentMat (X.mat * P * Y.mat) i =
    componentMat X.mat i * componentP P i * componentMat Y.mat i
  rw [componentMat_mul, componentMat_mul]
  rfl

/-- The product decomposition of Munn algebras as an algebra equivalence. -/
noncomputable def munnProdAlgEquiv (P : Matrix κ κ (∀ i, A i)) :
    Zpd.MunnAmp.Munn F κ (∀ i, A i) P ≃ₐ[F]
      (∀ i, Zpd.MunnAmp.Munn F κ (A i) (componentP P i)) :=
  AlgEquiv.ofLinearEquiv (munnProdEquiv (F := F) P) (munnProdEquiv_mul (F := F) P)

end MunnProduct

/-! ## Part 2b: zpd and zpb of a finite product of algebras -/

section PiCriteria

variable {F : Type*} [Field F] {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {X : ι → Type*} [∀ i, NonUnitalNonAssocRing (X i)] [∀ i, Module F (X i)]
  [∀ i, IsScalarTower F (X i) (X i)] [∀ i, SMulCommClass F (X i) (X i)]

/-- The `i`-th coordinate embedding of a factor into the product algebra. -/
noncomputable def coordVec (i : ι) : X i →ₗ[F] (∀ j, X j) :=
  LinearMap.single F X i

/-- The coordinate embedding preserves multiplication inside one factor. -/
lemma coordVec_mul_same (i : ι) (x y : X i) :
    coordVec (F := F) i x * coordVec (F := F) i y = coordVec (F := F) i (x * y) := by
  funext k
  by_cases hk : k = i
  · subst hk
    simp only [coordVec, LinearMap.single_apply, Pi.mul_apply, Pi.single_eq_same]
  · simp only [coordVec, LinearMap.single_apply, Pi.mul_apply,
      Pi.single_eq_of_ne hk, mul_zero]

/-- Coordinate vectors supported in different factors multiply to zero. -/
lemma coordVec_mul_ne {i j : ι} (hij : i ≠ j) (x : X i) (y : X j) :
    coordVec (F := F) i x * coordVec (F := F) j y = 0 := by
  funext k
  by_cases hki : k = i
  · subst hki
    simp only [coordVec, LinearMap.single_apply, Pi.mul_apply,
      Pi.single_eq_same, Pi.single_eq_of_ne hij, mul_zero, Pi.zero_apply]
  · simp only [coordVec, LinearMap.single_apply, Pi.mul_apply,
      Pi.single_eq_of_ne hki, zero_mul, Pi.zero_apply]

/-- Every element of a product algebra is the sum of its coordinate vectors. -/
lemma sum_coordVec (x : ∀ i, X i) :
    ∑ i : ι, coordVec (F := F) i (x i) = x := by
  funext k
  rw [Finset.sum_apply]
  rw [Finset.sum_eq_single k]
  · simp only [coordVec, LinearMap.single_apply, Pi.single_eq_same]
  · intro j _ hj
    simp only [coordVec, LinearMap.single_apply, Pi.single_eq_of_ne (Ne.symm hj)]
  · intro hk
    exact (hk (Finset.mem_univ k)).elim

/-- A product of algebras is zero-product determined iff every factor is. -/
theorem isZPDAlgebra_pi_iff :
    IsZPDAlgebra (K := F) (A := ∀ i, X i) ↔
      ∀ i, IsZPDAlgebra (K := F) (A := X i) := by
  constructor
  · -- product zpd implies each factor zpd: restrict along the coordinate embedding
    intro h i φ hφ
    let Φ : (∀ j, X j) →ₗ[F] (∀ j, X j) →ₗ[F] F :=
      LinearMap.mk₂ F (fun x y => φ (x i) (y i))
        (by intro x₁ x₂ y; simp only [Pi.add_apply, map_add, LinearMap.add_apply])
        (by intro c x y; simp only [Pi.smul_apply, map_smul, LinearMap.smul_apply,
          smul_eq_mul])
        (by intro x y₁ y₂; simp only [Pi.add_apply, map_add])
        (by intro c x y; simp only [Pi.smul_apply, map_smul, LinearMap.smul_apply,
          smul_eq_mul])
    have hΦ : ∀ x y, x * y = 0 → Φ x y = 0 := by
      intro x y hxy
      change φ (x i) (y i) = 0
      apply hφ
      change x i * y i = 0
      have hi : (x * y) i = 0 := by rw [hxy]; rfl
      exact hi
    obtain ⟨τ, hτ⟩ := h Φ hΦ
    refine ⟨τ.comp (coordVec (F := F) i), ?_⟩
    intro x y
    have h := hτ (coordVec (F := F) i x) (coordVec (F := F) i y)
    change Φ (coordVec (F := F) i x) (coordVec (F := F) i y) =
      τ (coordVec (F := F) i x * coordVec (F := F) i y) at h
    have h1 : Φ (coordVec (F := F) i x) (coordVec (F := F) i y) = φ x y := by
      change φ ((coordVec (F := F) i x) i) ((coordVec (F := F) i y) i) = φ x y
      rw [coordVec, LinearMap.single_apply, LinearMap.single_apply,
        Pi.single_eq_same, Pi.single_eq_same]
    rw [h1, coordVec_mul_same] at h
    exact h
  · -- each factor zpd implies the product is zpd
    intro h Φ hΦ
    -- the `i`-th coordinate bilinear form of `Φ`
    have hcoord : ∀ i, ∃ τi : X i →ₗ[F] F,
        ∀ x y : X i, Φ (coordVec (F := F) i x) (coordVec (F := F) i y) =
          τi (x * y) := by
      intro i
      let φi : X i →ₗ[F] X i →ₗ[F] F :=
        LinearMap.mk₂ F (fun x y => Φ (coordVec (F := F) i x) (coordVec (F := F) i y))
          (by intro x₁ x₂ y; simp only [map_add, LinearMap.add_apply])
          (by intro c x y; simp only [map_smul, LinearMap.smul_apply, smul_eq_mul])
          (by intro x y₁ y₂; simp only [map_add])
          (by intro c x y; simp only [map_smul, LinearMap.smul_apply, smul_eq_mul])
      have hzero : ∀ x y : X i, x * y = 0 → φi x y = 0 := by
        intro x y hxy
        change Φ (coordVec (F := F) i x) (coordVec (F := F) i y) = 0
        apply hΦ
        change coordVec (F := F) i x * coordVec (F := F) i y = 0
        rw [coordVec_mul_same, hxy, map_zero]
      exact h i φi hzero
    choose τi hτi using hcoord
    -- the candidate factorisation: sum over the coordinates
    let τ : (∀ i, X i) →ₗ[F] F :=
      ∑ i : ι, (τi i).comp (LinearMap.proj i)
    refine ⟨τ, ?_⟩
    intro x y
    -- cross terms of the expansion vanish
    have hcross : ∀ i j : ι, i ≠ j →
        Φ (coordVec (F := F) i (x i)) (coordVec (F := F) j (y j)) = 0 := by
      intro i j hij
      apply hΦ
      exact coordVec_mul_ne (F := F) hij (x i) (y j)
    have hdiag : Φ x y =
        ∑ i : ι, Φ (coordVec (F := F) i (x i)) (coordVec (F := F) i (y i)) := by
      calc Φ x y
          = Φ (∑ i : ι, coordVec (F := F) i (x i))
              (∑ j : ι, coordVec (F := F) j (y j)) := by
              rw [sum_coordVec (F := F) x, sum_coordVec (F := F) y]
        _ = ∑ i : ι, Φ (coordVec (F := F) i (x i))
              (∑ j : ι, coordVec (F := F) j (y j)) := by
              rw [show Φ (∑ i : ι, coordVec (F := F) i (x i)) =
                ∑ i : ι, Φ (coordVec (F := F) i (x i)) from
                  map_sum Φ (fun i => coordVec (F := F) i (x i)) Finset.univ]
              rw [LinearMap.sum_apply]
        _ = ∑ i : ι, ∑ j : ι,
              Φ (coordVec (F := F) i (x i)) (coordVec (F := F) j (y j)) := by
              apply Finset.sum_congr rfl
              intro i _
              rw [map_sum]
        _ = ∑ i : ι, Φ (coordVec (F := F) i (x i)) (coordVec (F := F) i (y i)) := by
              apply Finset.sum_congr rfl
              intro i _
              rw [Finset.sum_eq_single i]
              · intro j _ hji
                exact hcross i j (Ne.symm hji)
              · intro hi
                exact (hi (Finset.mem_univ i)).elim
    rw [hdiag]
    calc ∑ i : ι, Φ (coordVec (F := F) i (x i)) (coordVec (F := F) i (y i))
        = ∑ i : ι, τi i (x i * y i) := by
          apply Finset.sum_congr rfl
          intro i _
          exact hτi i (x i) (y i)
      _ = τ (x * y) := by
          simp only [τ, LinearMap.sum_apply, LinearMap.comp_apply,
            LinearMap.proj_apply, Pi.mul_apply]

end PiCriteria

/-! ## Part 2c: tensor decomposition over a finite product and zpb of products -/

section PiTensor

variable {F : Type*} [Field F] {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {X : ι → Type*} [∀ i, NonUnitalNonAssocRing (X i)] [∀ i, Module F (X i)]
  [∀ i, IsScalarTower F (X i) (X i)] [∀ i, SMulCommClass F (X i) (X i)]

/-- Projection of a tensor over a product algebra onto the `(i,j)` tensor
component. -/
noncomputable def crossProj (i j : ι) :
    ((∀ k, X k) ⊗[F] (∀ k, X k)) →ₗ[F] X i ⊗[F] X j :=
  TensorProduct.map (LinearMap.proj i) (LinearMap.proj j)

/-- Inclusion of the `(i,j)` tensor component into the tensor square of a
product algebra. -/
noncomputable def crossIncl (i j : ι) :
    X i ⊗[F] X j →ₗ[F] ((∀ k, X k) ⊗[F] (∀ k, X k)) :=
  TensorProduct.map (coordVec (F := F) i) (coordVec (F := F) j)

/-- `crossProj` on a pure tensor. -/
@[simp]
lemma crossProj_tmul (i j : ι) (x y : ∀ k, X k) :
    crossProj (F := F) i j (x ⊗ₜ[F] y) = x i ⊗ₜ[F] y j := by
  simp only [crossProj, TensorProduct.map_tmul, LinearMap.proj_apply]

/-- `crossIncl` on a pure tensor. -/
@[simp]
lemma crossIncl_tmul (i j : ι) (x : X i) (y : X j) :
    crossIncl (F := F) i j (x ⊗ₜ[F] y) =
      coordVec (F := F) i x ⊗ₜ[F] coordVec (F := F) j y := by
  simp only [crossIncl, TensorProduct.map_tmul]

/-- A tensor over a finite product is the sum of its `(i,j)` components. -/
lemma sum_crossIncl_crossProj (t : (∀ k, X k) ⊗[F] (∀ k, X k)) :
    ∑ i : ι, ∑ j : ι, crossIncl (F := F) i j (crossProj (F := F) i j t) = t := by
  induction t using TensorProduct.inductionOn with
  | tmul x y =>
      simp only [crossProj_tmul, crossIncl_tmul]
      calc ∑ i : ι, ∑ j : ι, coordVec (F := F) i (x i) ⊗ₜ[F]
            coordVec (F := F) j (y j)
          = ∑ i : ι, coordVec (F := F) i (x i) ⊗ₜ[F]
              (∑ j : ι, coordVec (F := F) j (y j)) := by
              apply Finset.sum_congr rfl
              intro i _
              rw [TensorProduct.tmul_sum]
        _ = (∑ i : ι, coordVec (F := F) i (x i)) ⊗ₜ[F]
              (∑ j : ι, coordVec (F := F) j (y j)) := by
              rw [TensorProduct.sum_tmul]
        _ = x ⊗ₜ[F] y := by
              rw [sum_coordVec (F := F) x, sum_coordVec (F := F) y]
  | add t₁ t₂ ih₁ ih₂ =>
      simp only [map_add, Finset.sum_add_distrib, ih₁, ih₂]

/-- A tensor over a product algebra lies in the zero-product span iff all its
diagonal components lie in the zero-product spans of the factors. -/
theorem mem_Z2Algebra_pi_iff (t : (∀ k, X k) ⊗[F] (∀ k, X k)) :
    t ∈ Z2Algebra (K := F) (A := ∀ k, X k) ↔
      ∀ i : ι, crossProj (F := F) i i t ∈ Z2Algebra (K := F) (A := X i) := by
  constructor
  · -- forward: diagonal projections send zero-product pure tensors to zero-product pure tensors
    intro ht i
    have key : ∀ u ∈ Z2Algebra (K := F) (A := ∀ k, X k),
        crossProj (F := F) i i u ∈ Z2Algebra (K := F) (A := X i) := by
      intro u hu
      induction hu using Submodule.span_induction with
      | mem u hu =>
          rcases hu with ⟨x, y, hxy, rfl⟩
          change x * y = 0 at hxy
          simp only [crossProj_tmul]
          apply Submodule.subset_span
          refine ⟨x i, y i, ?_, rfl⟩
          change x i * y i = 0
          have h := congrFun hxy i
          simpa only [Pi.mul_apply, Pi.zero_apply] using h
      | zero => simp only [map_zero, Submodule.zero_mem]
      | add u v hu hv ihu ihv =>
          simp only [map_add]
          exact Submodule.add_mem _ ihu ihv
      | smul c u hu ihu =>
          simp only [map_smul]
          exact Submodule.smul_mem _ c ihu
    exact key t ht
  · -- backward: diagonal parts lift zero products, off-diagonal parts are free
    intro h
    have hdiag : ∀ i : ι, crossIncl (F := F) i i (crossProj (F := F) i i t) ∈
        Z2Algebra (K := F) (A := ∀ k, X k) := by
      intro i
      have key : ∀ u ∈ Z2Algebra (K := F) (A := X i),
          crossIncl (F := F) i i u ∈ Z2Algebra (K := F) (A := ∀ k, X k) := by
        intro u hu
        induction hu using Submodule.span_induction with
        | mem u hu =>
            rcases hu with ⟨x, y, hxy, rfl⟩
            change x * y = 0 at hxy
            rw [crossIncl_tmul]
            apply Submodule.subset_span
            refine ⟨coordVec (F := F) i x, coordVec (F := F) i y, ?_, rfl⟩
            change coordVec (F := F) i x * coordVec (F := F) i y = 0
            rw [coordVec_mul_same, hxy, map_zero]
        | zero => simp only [map_zero, Submodule.zero_mem]
        | add u v hu hv ihu ihv =>
            simp only [map_add]
            exact Submodule.add_mem _ ihu ihv
        | smul c u hu ihu =>
            simp only [map_smul]
            exact Submodule.smul_mem _ c ihu
      exact key _ (h i)
    have hoff : ∀ i j : ι, i ≠ j →
        crossIncl (F := F) i j (crossProj (F := F) i j t) ∈
          Z2Algebra (K := F) (A := ∀ k, X k) := by
      intro i j hij
      have key : ∀ u : X i ⊗[F] X j,
          crossIncl (F := F) i j u ∈ Z2Algebra (K := F) (A := ∀ k, X k) := by
        intro u
        induction u using TensorProduct.inductionOn with
        | tmul x y =>
            rw [crossIncl_tmul]
            apply Submodule.subset_span
            refine ⟨coordVec (F := F) i x, coordVec (F := F) j y, ?_, rfl⟩
            exact coordVec_mul_ne (F := F) hij x y
        | add u₁ u₂ ih₁ ih₂ =>
            simp only [map_add]
            exact Submodule.add_mem _ ih₁ ih₂
      exact key _
    rw [← sum_crossIncl_crossProj (F := F) t]
    apply Submodule.sum_mem
    intro i _
    apply Submodule.sum_mem
    intro j _
    by_cases hij : i = j
    · subst hij
      exact hdiag i
    · exact hoff i j hij

/-- A product of algebras is zero-product balanced iff every factor is. -/
theorem isZeroProductBalanced_pi_iff :
    IsZeroProductBalanced (K := F) (A := ∀ i, X i) ↔
      ∀ i, IsZeroProductBalanced (K := F) (A := X i) := by
  constructor
  · -- product zpb -> each factor zpb: restrict along the coordinate embedding
    intro h i a b c
    have hmem : ((coordVec (F := F) i a * coordVec (F := F) i b) ⊗ₜ[F]
        coordVec (F := F) i c -
          coordVec (F := F) i a ⊗ₜ[F]
            (coordVec (F := F) i b * coordVec (F := F) i c)) ∈
        Z2Algebra (K := F) (A := ∀ k, X k) := h _ _ _
    have hproj := (mem_Z2Algebra_pi_iff (F := F) (X := X) _).mp hmem i
    have hval : crossProj (F := F) i i
        ((coordVec (F := F) i a * coordVec (F := F) i b) ⊗ₜ[F]
          coordVec (F := F) i c -
            coordVec (F := F) i a ⊗ₜ[F]
              (coordVec (F := F) i b * coordVec (F := F) i c)) =
        (a * b) ⊗ₜ[F] c - a ⊗ₜ[F] (b * c) := by
      rw [map_sub, crossProj_tmul, crossProj_tmul, coordVec_mul_same,
        coordVec_mul_same]
      simp only [coordVec, LinearMap.single_apply, Pi.single_eq_same]
    rw [hval] at hproj
    exact hproj
  · -- each factor zpb -> product zpb
    intro h a b c
    rw [mem_Z2Algebra_pi_iff (F := F) (X := X)]
    intro i
    have hcoord : crossProj (F := F) i i
        ((a * b) ⊗ₜ[F] c - a ⊗ₜ[F] (b * c)) =
        (a i * b i) ⊗ₜ[F] c i - a i ⊗ₜ[F] (b i * c i) := by
      rw [map_sub, crossProj_tmul, crossProj_tmul]
      simp only [Pi.mul_apply]
    rw [hcoord]
    exact h i (a i) (b i) (c i)

end PiTensor

/-! ## Part 2d: product criteria for Munn algebras and the bridge to `MunnAlg` -/

section MunnProductCriteria

variable {F : Type*} [Field F]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {κ : Type*} [Fintype κ] [DecidableEq κ]
variable {A : ι → Type*} [∀ i, Ring (A i)] [∀ i, Algebra F (A i)]

/-- `M(B,P)` for a product coefficient algebra `B = ∀ i, A i` is
zero-product determined iff every component Munn algebra is. -/
theorem isZPDAlgebra_munn_prod_iff (P : Matrix κ κ (∀ i, A i)) :
    IsZPDAlgebra (K := F) (A := Zpd.MunnAmp.Munn F κ (∀ i, A i) P) ↔
      ∀ i, IsZPDAlgebra (K := F)
        (A := Zpd.MunnAmp.Munn F κ (A i) (componentP P i)) := by
  rw [isZPDAlgebra_congr_mulEquiv (F := F) (e := munnProdEquiv (F := F) P)
    (munnProdEquiv_mul (F := F) P)]
  exact isZPDAlgebra_pi_iff (F := F)
    (X := fun i => Zpd.MunnAmp.Munn F κ (A i) (componentP P i))

/-- `M(B,P)` for a product coefficient algebra `B = ∀ i, A i` is
zero-product balanced iff every component Munn algebra is. -/
theorem isZeroProductBalanced_munn_prod_iff (P : Matrix κ κ (∀ i, A i)) :
    IsZeroProductBalanced (K := F) (A := Zpd.MunnAmp.Munn F κ (∀ i, A i) P) ↔
      ∀ i, IsZeroProductBalanced (K := F)
        (A := Zpd.MunnAmp.Munn F κ (A i) (componentP P i)) := by
  rw [isZeroProductBalanced_congr_mulEquiv (F := F) (e := munnProdEquiv (F := F) P)
    (munnProdEquiv_mul (F := F) P)]
  exact isZeroProductBalanced_pi_iff (F := F)
    (X := fun i => Zpd.MunnAmp.Munn F κ (A i) (componentP P i))

end MunnProductCriteria

section BridgeMunnAlg

variable {F : Type*} [Field F] {B : Type*} [Ring B] [Algebra F B]
variable {n : ℕ} (P : Matrix (Fin n) (Fin n) B)

/-- The identity linear equivalence between the `MunnAmp.Munn` type synonym
and the paper's `MunnAlg` type synonym. -/
noncomputable def munnToMunnAlgEquiv :
    Zpd.MunnAmp.Munn F (Fin n) B P ≃ₗ[F] Zpd.MunnPaperM.MunnAlg F B n P where
  toFun X := Zpd.MunnPaperM.MunnAlg.ofMat X.mat
  invFun X := ⟨Zpd.MunnPaperM.MunnAlg.toMat X⟩
  map_add' X Y := by
    apply Zpd.MunnPaperM.MunnAlg.toMat_injective
    rfl
  map_smul' c X := by
    apply Zpd.MunnPaperM.MunnAlg.toMat_injective
    rfl
  left_inv X := by
    apply Zpd.MunnAmp.Munn.ext
    rfl
  right_inv X := by
    apply Zpd.MunnPaperM.MunnAlg.toMat_injective
    rfl

/-- The bridge is multiplicative. -/
lemma munnToMunnAlgEquiv_mul (X Y : Zpd.MunnAmp.Munn F (Fin n) B P) :
    munnToMunnAlgEquiv (F := F) P (X * Y) =
      munnToMunnAlgEquiv (F := F) P X * munnToMunnAlgEquiv (F := F) P Y := by
  apply Zpd.MunnPaperM.MunnAlg.toMat_injective
  rfl

/-- The bridge as an algebra equivalence. -/
noncomputable def munnToMunnAlgAlgEquiv :
    Zpd.MunnAmp.Munn F (Fin n) B P ≃ₐ[F] Zpd.MunnPaperM.MunnAlg F B n P :=
  AlgEquiv.ofLinearEquiv (munnToMunnAlgEquiv (F := F) P) (munnToMunnAlgEquiv_mul (F := F) P)

/-- The bridge preserves zpd. -/
lemma isZPDAlgebra_munnToMunnAlg_iff :
    IsZPDAlgebra (K := F) (A := Zpd.MunnAmp.Munn F (Fin n) B P) ↔
      IsZPDAlgebra (K := F) (A := Zpd.MunnPaperM.MunnAlg F B n P) :=
  isZPDAlgebra_congr_mulEquiv (F := F) (e := munnToMunnAlgEquiv (F := F) P)
    (munnToMunnAlgEquiv_mul (F := F) P)

/-- The bridge preserves zero-product balancedness. -/
lemma isZeroProductBalanced_munnToMunnAlg_iff :
    IsZeroProductBalanced (K := F) (A := Zpd.MunnAmp.Munn F (Fin n) B P) ↔
      IsZeroProductBalanced (K := F) (A := Zpd.MunnPaperM.MunnAlg F B n P) :=
  isZeroProductBalanced_congr_mulEquiv (F := F) (e := munnToMunnAlgEquiv (F := F) P)
    (munnToMunnAlgEquiv_mul (F := F) P)

end BridgeMunnAlg

section MatProdCriteria

variable {F : Type*} [Field F] {ι : Type*} [Fintype ι] [DecidableEq ι]
  {D : ι → Type*} [∀ i, DivisionRing (D i)] [∀ i, Algebra F (D i)] {k : ι → ℕ} {n : ℕ}

/-- The paper's component matrix `componentMatrix P i` is the product component
`componentP P i`. -/
lemma componentP_eq_componentMatrix
    (P : Matrix (Fin n) (Fin n) (Zpd.MunnPaper.MatProd ι D k)) (i : ι) :
    componentP (κ := Fin n) (A := fun i => Matrix (Fin (k i)) (Fin (k i)) (D i)) P i =
      Zpd.MunnPaper.componentMatrix P i := rfl

/-- For the paper's product algebra `MatProd ι D k`, zpd of `M(B,P)` (in the
`MunnAlg` model) is componentwise. -/
theorem isZPDAlgebra_munnAlg_semisimple_prod_iff
    (P : Matrix (Fin n) (Fin n) (Zpd.MunnPaper.MatProd ι D k)) :
    IsZPDAlgebra (K := F)
        (A := Zpd.MunnPaperM.MunnAlg F (Zpd.MunnPaper.MatProd ι D k) n P) ↔
      ∀ i : ι, IsZPDAlgebra (K := F)
        (A := Zpd.MunnPaperM.MunnAlg F (Matrix (Fin (k i)) (Fin (k i)) (D i)) n
          (Zpd.MunnPaper.componentMatrix P i)) := by
  rw [← isZPDAlgebra_munnToMunnAlg_iff (F := F) (B := Zpd.MunnPaper.MatProd ι D k) (P := P)]
  rw [isZPDAlgebra_munn_prod_iff (F := F) (κ := Fin n)
    (A := fun i => Matrix (Fin (k i)) (Fin (k i)) (D i)) P]
  apply forall_congr'
  intro i
  rw [componentP_eq_componentMatrix (D := D) (k := k) P i]
  exact isZPDAlgebra_munnToMunnAlg_iff (F := F)
    (B := Matrix (Fin (k i)) (Fin (k i)) (D i)) (n := n) (P := Zpd.MunnPaper.componentMatrix P i)

/-- For the paper's product algebra `MatProd ι D k`, zero-product balancedness
of `M(B,P)` (in the `MunnAlg` model) is componentwise. -/
theorem isZeroProductBalanced_munnAlg_semisimple_prod_iff
    (P : Matrix (Fin n) (Fin n) (Zpd.MunnPaper.MatProd ι D k)) :
    IsZeroProductBalanced (K := F)
        (A := Zpd.MunnPaperM.MunnAlg F (Zpd.MunnPaper.MatProd ι D k) n P) ↔
      ∀ i : ι, IsZeroProductBalanced (K := F)
        (A := Zpd.MunnPaperM.MunnAlg F (Matrix (Fin (k i)) (Fin (k i)) (D i)) n
          (Zpd.MunnPaper.componentMatrix P i)) := by
  rw [← isZeroProductBalanced_munnToMunnAlg_iff (F := F)
    (B := Zpd.MunnPaper.MatProd ι D k) (P := P)]
  rw [isZeroProductBalanced_munn_prod_iff (F := F) (κ := Fin n)
    (A := fun i => Matrix (Fin (k i)) (Fin (k i)) (D i)) P]
  apply forall_congr'
  intro i
  rw [componentP_eq_componentMatrix (D := D) (k := k) P i]
  exact isZeroProductBalanced_munnToMunnAlg_iff (F := F)
    (B := Matrix (Fin (k i)) (Fin (k i)) (D i)) (n := n) (P := Zpd.MunnPaper.componentMatrix P i)

end MatProdCriteria

/-! ## Part 3: opposite algebras and opposite invariance of zpd and zpb -/

section Opposite

variable {F : Type*} [Field F] {A : Type*} [NonUnitalNonAssocRing A] [Module F A]
  [IsScalarTower F A A] [SMulCommClass F A A]

/-- `op` as an `F`-linear equivalence `A ≃ₗ Aᵒᵖ`. -/
noncomputable def opLE : A ≃ₗ[F] MulOpposite A where
  toFun := MulOpposite.op
  invFun := MulOpposite.unop
  map_add' := MulOpposite.op_add
  map_smul' := MulOpposite.op_smul
  left_inv := MulOpposite.unop_op
  right_inv := MulOpposite.op_unop

/-- `opLE` is `MulOpposite.op`. -/
@[simp]
lemma opLE_apply (x : A) : opLE (F := F) x = MulOpposite.op x := rfl

/-- `opLE.symm` is `MulOpposite.unop`. -/
@[simp]
lemma opLE_symm_apply (x : MulOpposite A) :
    (opLE (F := F)).symm x = MulOpposite.unop x := rfl

/-- Zero-product determinedness is invariant under passing to the opposite
algebra. -/
theorem isZPDAlgebra_opposite_iff :
    IsZPDAlgebra (K := F) (A := MulOpposite A) ↔
      IsZPDAlgebra (K := F) (A := A) := by
  constructor
  · -- zpd of the opposite algebra implies zpd of the algebra
    intro h φ hφ
    let φ' : MulOpposite A →ₗ[F] MulOpposite A →ₗ[F] F :=
      LinearMap.mk₂ F (fun a b => φ (MulOpposite.unop b) (MulOpposite.unop a))
        (by
          intro a₁ a₂ b
          simp only [MulOpposite.unop_add, map_add, LinearMap.add_apply])
        (by
          intro c a b
          rw [MulOpposite.unop_smul]
          simp only [map_smul, LinearMap.smul_apply, smul_eq_mul])
        (by
          intro a b₁ b₂
          simp only [MulOpposite.unop_add, map_add, LinearMap.add_apply])
        (by
          intro c a b
          rw [MulOpposite.unop_smul]
          simp only [map_smul, LinearMap.smul_apply, smul_eq_mul])
    have hφ' : ∀ a b : MulOpposite A, a * b = 0 → φ' a b = 0 := by
      intro a b hab
      change φ (MulOpposite.unop b) (MulOpposite.unop a) = 0
      apply hφ
      change MulOpposite.unop b * MulOpposite.unop a = 0
      have h1 : MulOpposite.unop (a * b) = 0 := by rw [hab]; rfl
      rw [MulOpposite.unop_mul] at h1
      exact h1
    obtain ⟨τ', hτ'⟩ := h φ' hφ'
    let τ : A →ₗ[F] F := τ'.comp (opLE (F := F)).toLinearMap
    refine ⟨τ, ?_⟩
    intro x y
    have h := hτ' (MulOpposite.op y) (MulOpposite.op x)
    change φ' (MulOpposite.op y) (MulOpposite.op x) =
      τ' (MulOpposite.op y * MulOpposite.op x) at h
    have h1 : φ' (MulOpposite.op y) (MulOpposite.op x) = φ x y := by
      change φ (MulOpposite.unop (MulOpposite.op x))
        (MulOpposite.unop (MulOpposite.op y)) = φ x y
      rw [MulOpposite.unop_op, MulOpposite.unop_op]
    have h2 : τ' (MulOpposite.op y * MulOpposite.op x) = τ (x * y) := by
      have hτval : τ (x * y) = τ' (MulOpposite.op (x * y)) := rfl
      rw [hτval, ← MulOpposite.op_mul]
    rw [h1, h2] at h
    exact h
  · -- zpd of the algebra implies zpd of the opposite algebra
    intro h φ hφ
    let ψ : A →ₗ[F] A →ₗ[F] F :=
      LinearMap.mk₂ F (fun x y => φ (MulOpposite.op y) (MulOpposite.op x))
        (by
          intro x₁ x₂ y
          rw [MulOpposite.op_add]
          simp only [map_add, LinearMap.add_apply])
        (by
          intro c x y
          rw [MulOpposite.op_smul]
          simp only [map_smul, LinearMap.smul_apply, smul_eq_mul])
        (by
          intro x y₁ y₂
          rw [MulOpposite.op_add]
          simp only [map_add, LinearMap.add_apply])
        (by
          intro c x y
          rw [MulOpposite.op_smul]
          simp only [map_smul, LinearMap.smul_apply, smul_eq_mul])
    have hψ : ∀ x y : A, x * y = 0 → ψ x y = 0 := by
      intro x y hxy
      change φ (MulOpposite.op y) (MulOpposite.op x) = 0
      apply hφ
      change MulOpposite.op y * MulOpposite.op x = 0
      rw [← MulOpposite.op_mul]
      rw [hxy]
      rfl
    obtain ⟨τ, hτ⟩ := h ψ hψ
    let τ' : MulOpposite A →ₗ[F] F :=
      τ.comp (opLE (F := F)).symm.toLinearMap
    refine ⟨τ', ?_⟩
    intro a b
    have h := hτ (MulOpposite.unop b) (MulOpposite.unop a)
    change ψ (MulOpposite.unop b) (MulOpposite.unop a) =
      τ (MulOpposite.unop b * MulOpposite.unop a) at h
    have h1 : ψ (MulOpposite.unop b) (MulOpposite.unop a) = φ a b := by
      change φ (MulOpposite.op (MulOpposite.unop a))
        (MulOpposite.op (MulOpposite.unop b)) = φ a b
      rw [MulOpposite.op_unop, MulOpposite.op_unop]
    have h2 : τ (MulOpposite.unop b * MulOpposite.unop a) = τ' (a * b) := by
      have hτval : τ' (a * b) = τ (MulOpposite.unop (a * b)) := rfl
      rw [hτval, MulOpposite.unop_mul]
    rw [h1, h2] at h
    exact h

/-- The linear equivalence `(Aᵒᵖ)ᵒᵖ ≃ₗ[F] A` given by double `unop`. -/
noncomputable def doubleOpLinearEquiv :
    MulOpposite (MulOpposite A) ≃ₗ[F] A where
  toFun x := MulOpposite.unop (MulOpposite.unop x)
  invFun a := MulOpposite.op (MulOpposite.op a)
  map_add' x y := by
    simp only [MulOpposite.unop_add]
  map_smul' c x := by
    simp only [MulOpposite.unop_smul, RingHom.id_apply]
  left_inv x := rfl
  right_inv a := rfl

/-- Double opposite is multiplicatively the original algebra. -/
lemma doubleOpLinearEquiv_mul (x y : MulOpposite (MulOpposite A)) :
    doubleOpLinearEquiv (F := F) (x * y) =
      doubleOpLinearEquiv (F := F) x * doubleOpLinearEquiv (F := F) y := by
  change MulOpposite.unop (MulOpposite.unop (x * y)) =
    MulOpposite.unop (MulOpposite.unop x) *
      MulOpposite.unop (MulOpposite.unop y)
  rw [MulOpposite.unop_mul, MulOpposite.unop_mul]

/-- The tensor equivalence `Aᵒᵖ ⊗ Aᵒᵖ ≃ A ⊗ A` induced by `unop`. -/
noncomputable def opTensorEquiv :
    (MulOpposite A ⊗[F] MulOpposite A) ≃ₗ[F] (A ⊗[F] A) :=
  TensorProduct.congr ((opLE (F := F)).symm) ((opLE (F := F)).symm)

/-- `opTensorEquiv` on pure tensors. -/
@[simp]
lemma opTensorEquiv_tmul (x y : MulOpposite A) :
    opTensorEquiv (F := F) (x ⊗ₜ[F] y) =
      MulOpposite.unop x ⊗ₜ[F] MulOpposite.unop y := by
  change TensorProduct.congr ((opLE (F := F)).symm) ((opLE (F := F)).symm)
    (x ⊗ₜ[F] y) = _
  rw [TensorProduct.congr_tmul]
  simp only [opLE_symm_apply]

/-- The swap equivalence `A ⊗ A ≃ A ⊗ A`. -/
noncomputable def swapEquiv : (A ⊗[F] A) ≃ₗ[F] (A ⊗[F] A) :=
  TensorProduct.comm F A A

/-- `swapEquiv` on pure tensors. -/
@[simp]
lemma swapEquiv_tmul (x y : A) :
    swapEquiv (F := F) (x ⊗ₜ[F] y) = y ⊗ₜ[F] x := by
  change TensorProduct.comm F A A (x ⊗ₜ[F] y) = _
  rw [TensorProduct.comm_tmul]

/-- `swapEquiv` is an involution. -/
lemma swapEquiv_apply_apply (t : A ⊗[F] A) :
    swapEquiv (F := F) (swapEquiv (F := F) t) = t := by
  induction t using TensorProduct.inductionOn with
  | tmul x y => rw [swapEquiv_tmul, swapEquiv_tmul]
  | add x y ihx ihy => simp only [map_add, ihx, ihy]

/-- The image of `Z₂(Aᵒᵖ)` under `opTensorEquiv` is the span of tensors
`x ⊗ y` with the reversed product `y * x = 0`. -/
lemma map_opTensorEquiv_Z2Algebra :
    Submodule.map (opTensorEquiv (F := F)).toLinearMap
        (Z2Algebra (K := F) (A := MulOpposite A)) =
      Submodule.span F
        {t : A ⊗[F] A | ∃ x y : A, y * x = 0 ∧ t = x ⊗ₜ[F] y} := by
  rw [Z2Algebra_eq_span, Submodule.map_span]
  congr 1
  ext t
  constructor
  · rintro ⟨u, ⟨x, y, hxy, rfl⟩, rfl⟩
    refine ⟨MulOpposite.unop x, MulOpposite.unop y, ?_, ?_⟩
    · have h1 : MulOpposite.unop (x * y) = 0 := by rw [hxy]; rfl
      rw [MulOpposite.unop_mul] at h1
      exact h1
    · exact opTensorEquiv_tmul (F := F) x y
  · rintro ⟨x, y, hyx, rfl⟩
    refine ⟨MulOpposite.op x ⊗ₜ[F] MulOpposite.op y, ?_, ?_⟩
    · refine ⟨MulOpposite.op x, MulOpposite.op y, ?_, rfl⟩
      rw [← MulOpposite.op_mul]
      change MulOpposite.op (y * x) = (0 : MulOpposite A)
      rw [hyx]
      rfl
    · change opTensorEquiv (F := F)
        (MulOpposite.op x ⊗ₜ[F] MulOpposite.op y) = x ⊗ₜ[F] y
      rw [opTensorEquiv_tmul, MulOpposite.unop_op, MulOpposite.unop_op]

/-- The image of `Z₂(A)` under the swap is the span of tensors `x ⊗ y` with
the reversed product `y * x = 0`. -/
lemma map_swapEquiv_Z2Algebra :
    Submodule.map (swapEquiv (F := F)).toLinearMap (Z2Algebra (K := F) (A := A)) =
      Submodule.span F
        {t : A ⊗[F] A | ∃ x y : A, y * x = 0 ∧ t = x ⊗ₜ[F] y} := by
  rw [Z2Algebra_eq_span, Submodule.map_span]
  congr 1
  ext t
  constructor
  · rintro ⟨u, ⟨x, y, hxy, rfl⟩, rfl⟩
    refine ⟨y, x, hxy, ?_⟩
    exact swapEquiv_tmul (F := F) x y
  · rintro ⟨x, y, hyx, rfl⟩
    refine ⟨y ⊗ₜ[F] x, ?_, ?_⟩
    · exact ⟨y, x, hyx, rfl⟩
    · exact swapEquiv_tmul (F := F) y x

/-- If `A` is zero-product balanced then so is its opposite algebra. -/
lemma isZeroProductBalanced_op
    (hbal : IsZeroProductBalanced (K := F) (A := A)) :
    IsZeroProductBalanced (K := F) (A := MulOpposite A) := by
  intro a b c
  -- image of the associator tensor under `unop ⊗ unop`
  have hD : opTensorEquiv (F := F) ((a * b) ⊗ₜ[F] c - a ⊗ₜ[F] (b * c)) =
      (MulOpposite.unop b * MulOpposite.unop a) ⊗ₜ[F] MulOpposite.unop c -
        MulOpposite.unop a ⊗ₜ[F]
          (MulOpposite.unop c * MulOpposite.unop b) := by
    rw [map_sub, opTensorEquiv_tmul, opTensorEquiv_tmul,
      MulOpposite.unop_mul, MulOpposite.unop_mul]
  -- swapping gives the associator of `A` with the factors ordered `c, b, a`
  have hswap_mem : swapEquiv (F := F)
      (opTensorEquiv (F := F) ((a * b) ⊗ₜ[F] c - a ⊗ₜ[F] (b * c))) ∈
      Z2Algebra (K := F) (A := A) := by
    rw [hD, map_sub, swapEquiv_tmul, swapEquiv_tmul]
    have h0 := hbal (MulOpposite.unop c) (MulOpposite.unop b)
      (MulOpposite.unop a)
    have hneg : MulOpposite.unop c ⊗ₜ[F]
          (MulOpposite.unop b * MulOpposite.unop a) -
          (MulOpposite.unop c * MulOpposite.unop b) ⊗ₜ[F]
            MulOpposite.unop a =
        -((MulOpposite.unop c * MulOpposite.unop b) ⊗ₜ[F]
            MulOpposite.unop a -
          MulOpposite.unop c ⊗ₜ[F]
            (MulOpposite.unop b * MulOpposite.unop a)) := by
      rw [neg_sub]
    rw [hneg]
    exact Submodule.neg_mem _ h0
  have himg : opTensorEquiv (F := F) ((a * b) ⊗ₜ[F] c - a ⊗ₜ[F] (b * c)) ∈
      Submodule.map (swapEquiv (F := F)).toLinearMap (Z2Algebra (K := F) (A := A)) := by
    refine ⟨swapEquiv (F := F)
      (opTensorEquiv (F := F) ((a * b) ⊗ₜ[F] c - a ⊗ₜ[F] (b * c))),
      hswap_mem, ?_⟩
    exact swapEquiv_apply_apply (F := F) _
  have hspan : opTensorEquiv (F := F)
      ((a * b) ⊗ₜ[F] c - a ⊗ₜ[F] (b * c)) ∈
      Submodule.span F
        {t : A ⊗[F] A | ∃ x y : A, y * x = 0 ∧ t = x ⊗ₜ[F] y} := by
    rw [← map_swapEquiv_Z2Algebra (F := F)]
    exact himg
  have hmemOp : opTensorEquiv (F := F)
      ((a * b) ⊗ₜ[F] c - a ⊗ₜ[F] (b * c)) ∈
      Submodule.map (opTensorEquiv (F := F)).toLinearMap
        (Z2Algebra (K := F) (A := MulOpposite A)) := by
    rw [map_opTensorEquiv_Z2Algebra (F := F)]
    exact hspan
  rcases Submodule.mem_map.mp hmemOp with ⟨u, hu, heq⟩
  have hEq : u = (a * b) ⊗ₜ[F] c - a ⊗ₜ[F] (b * c) := by
    apply opTensorEquiv.injective
    exact heq
  rw [← hEq]
  exact hu
/-- Zero-product balancedness is invariant under passing to the opposite
algebra. -/
theorem isZeroProductBalanced_opposite_iff :
    IsZeroProductBalanced (K := F) (A := MulOpposite A) ↔
      IsZeroProductBalanced (K := F) (A := A) := by
  constructor
  · -- zpb of `Aᵒᵖ` implies zpb of `A` via double opposite
    intro h
    have h2 : IsZeroProductBalanced (K := F)
        (A := MulOpposite (MulOpposite A)) :=
      isZeroProductBalanced_op (F := F) (A := MulOpposite A) h
    let e : MulOpposite (MulOpposite A) ≃ₐ[F] A :=
      AlgEquiv.ofLinearEquiv (doubleOpLinearEquiv (F := F))
        (doubleOpLinearEquiv_mul (F := F))
    exact (isZeroProductBalanced_congr_algEquiv (F := F) e).mp h2
  · exact isZeroProductBalanced_op (F := F) (A := A)

end Opposite

/-! ## Part 4: transpose/opposite isomorphism for Munn algebras -/

section MunnTranspose

variable {F : Type*} [Field F]
variable {κ : Type*} [Fintype κ] [DecidableEq κ]
variable {A : Type*} [Ring A] [Algebra F A]

/-- The transpose of a sandwich matrix, with entries viewed in the opposite
ring. -/
def transposeP (P : Matrix κ κ A) : Matrix κ κ (MulOpposite A) :=
  fun a b => MulOpposite.op (P b a)

/-- The transpose linear equivalence between a Munn algebra and the Munn
algebra of the transposed sandwich matrix over the opposite ring. -/
noncomputable def munnTransposeLinearEquiv (P : Matrix κ κ A) :
    Zpd.MunnAmp.Munn F κ A P ≃ₗ[F]
      Zpd.MunnAmp.Munn F κ (MulOpposite A) (transposeP P) where
  toFun X := ⟨fun a b => MulOpposite.op (X.mat b a)⟩
  invFun Y := ⟨fun a b => MulOpposite.unop (Y.mat b a)⟩
  map_add' X Y := by
    apply Zpd.MunnAmp.Munn.ext
    ext a b
    change MulOpposite.op ((X.mat + Y.mat) b a) =
      MulOpposite.op (X.mat b a) + MulOpposite.op (Y.mat b a)
    rw [Matrix.add_apply, MulOpposite.op_add]
  map_smul' c X := by
    apply Zpd.MunnAmp.Munn.ext
    ext a b
    change MulOpposite.op (c • X.mat b a) = c • MulOpposite.op (X.mat b a)
    rw [MulOpposite.op_smul]
  left_inv X := by
    apply Zpd.MunnAmp.Munn.ext
    ext a b
    simp only [MulOpposite.unop_op]
  right_inv Y := by
    apply Zpd.MunnAmp.Munn.ext
    ext a b
    simp only [MulOpposite.op_unop]

/-- Entry formula for the transpose linear equivalence. -/
@[simp]
lemma munnTransposeLinearEquiv_apply (P : Matrix κ κ A)
    (X : Zpd.MunnAmp.Munn F κ A P) (a b : κ) :
    (munnTransposeLinearEquiv (F := F) P X).mat a b =
      MulOpposite.op (X.mat b a) := rfl

/-- The transpose linear equivalence is anti-multiplicative. -/
lemma munnTransposeLinearEquiv_mul (P : Matrix κ κ A)
    (X Y : Zpd.MunnAmp.Munn F κ A P) :
    munnTransposeLinearEquiv (F := F) P (X * Y) =
      munnTransposeLinearEquiv (F := F) P Y *
        munnTransposeLinearEquiv (F := F) P X := by
  apply Zpd.MunnAmp.Munn.ext
  ext a b
  change MulOpposite.op ((X.mat * P * Y.mat) b a) =
    ((munnTransposeLinearEquiv (F := F) P Y).mat * transposeP P *
      (munnTransposeLinearEquiv (F := F) P X).mat) a b
  -- expand the left-hand side into a double sum in `A`
  have hL : (X.mat * P * Y.mat) b a =
      ∑ k : κ, ∑ j : κ, X.mat b j * P j k * Y.mat k a := by
    rw [Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro k _
    rw [Matrix.mul_apply, Finset.sum_mul]
  -- expand the right-hand side into a double sum in `Aᵒᵖ`
  have hR : ((munnTransposeLinearEquiv (F := F) P Y).mat * transposeP P *
      (munnTransposeLinearEquiv (F := F) P X).mat) a b =
      ∑ j : κ, ∑ k : κ,
        MulOpposite.op (X.mat b j * P j k * Y.mat k a) := by
    rw [Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro j _
    rw [Matrix.mul_apply, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k _
    -- each summand in `Aᵒᵖ` is `op (X_{bj} * P_{jk} * Y_{ka})`
    change MulOpposite.op (Y.mat k a) * MulOpposite.op (P j k) *
      MulOpposite.op (X.mat b j) =
      MulOpposite.op (X.mat b j * P j k * Y.mat k a)
    rw [← MulOpposite.op_mul, ← MulOpposite.op_mul, mul_assoc]
  rw [hL, hR]
  -- move `op` inside the double sum and commute the two sums
  have hstep : MulOpposite.op
      (∑ k : κ, ∑ j : κ, X.mat b j * P j k * Y.mat k a) =
      ∑ k : κ, MulOpposite.op
        (∑ j : κ, X.mat b j * P j k * Y.mat k a) :=
    map_sum (MulOpposite.opAddEquiv (α := A))
      (fun k : κ => ∑ j : κ, X.mat b j * P j k * Y.mat k a) Finset.univ
  rw [hstep]
  calc ∑ k : κ, MulOpposite.op
        (∑ j : κ, X.mat b j * P j k * Y.mat k a)
      = ∑ k : κ, ∑ j : κ,
          MulOpposite.op (X.mat b j * P j k * Y.mat k a) := by
        apply Finset.sum_congr rfl
        intro k _
        exact map_sum (MulOpposite.opAddEquiv (α := A))
          (fun j : κ => X.mat b j * P j k * Y.mat k a) Finset.univ
    _ = ∑ j : κ, ∑ k : κ,
          MulOpposite.op (X.mat b j * P j k * Y.mat k a) :=
        Finset.sum_comm

/-- The transpose isomorphism as an algebra equivalence between the opposite
Munn algebra and the Munn algebra of the transposed sandwich matrix. -/
noncomputable def munnTransposeAlgEquiv (P : Matrix κ κ A) :
    MulOpposite (Zpd.MunnAmp.Munn F κ A P) ≃ₐ[F]
      Zpd.MunnAmp.Munn F κ (MulOpposite A) (transposeP P) :=
  AlgEquiv.ofLinearEquiv
    { toFun := fun u => munnTransposeLinearEquiv (F := F) P (MulOpposite.unop u)
      invFun := fun Y => MulOpposite.op
        ((munnTransposeLinearEquiv (F := F) P).symm Y)
      map_add' := by
        intro u v
        simp only [MulOpposite.unop_add, map_add]
      map_smul' := by
        intro c u
        simp only [MulOpposite.unop_smul, map_smul, RingHom.id_apply]
      left_inv := by
        intro u
        simp only [LinearEquiv.symm_apply_apply, MulOpposite.op_unop]
      right_inv := by
        intro Y
        simp only [LinearEquiv.apply_symm_apply, MulOpposite.unop_op] }
    (by
      intro u v
      change munnTransposeLinearEquiv (F := F) P (MulOpposite.unop (u * v)) =
        munnTransposeLinearEquiv (F := F) P (MulOpposite.unop u) *
          munnTransposeLinearEquiv (F := F) P (MulOpposite.unop v)
      rw [MulOpposite.unop_mul, munnTransposeLinearEquiv_mul])

/-- Zero-product determinedness of a Munn algebra is invariant under
transposing the sandwich matrix into the opposite coefficient algebra. -/
theorem isZPDAlgebra_munn_transpose_iff (P : Matrix κ κ A) :
    IsZPDAlgebra (K := F) (A := Zpd.MunnAmp.Munn F κ A P) ↔
      IsZPDAlgebra (K := F)
        (A := Zpd.MunnAmp.Munn F κ (MulOpposite A) (transposeP P)) := by
  rw [← isZPDAlgebra_opposite_iff (F := F)
    (A := Zpd.MunnAmp.Munn F κ A P)]
  exact isZPDAlgebra_congr_algEquiv (F := F) (munnTransposeAlgEquiv (F := F) P)

/-- Zero-product balancedness of a Munn algebra is invariant under transposing
the sandwich matrix into the opposite coefficient algebra. -/
theorem isZeroProductBalanced_munn_transpose_iff (P : Matrix κ κ A) :
    IsZeroProductBalanced (K := F) (A := Zpd.MunnAmp.Munn F κ A P) ↔
      IsZeroProductBalanced (K := F)
        (A := Zpd.MunnAmp.Munn F κ (MulOpposite A) (transposeP P)) := by
  rw [← isZeroProductBalanced_opposite_iff (F := F)
    (A := Zpd.MunnAmp.Munn F κ A P)]
  exact isZeroProductBalanced_congr_algEquiv (F := F) (munnTransposeAlgEquiv (F := F) P)

end MunnTranspose

/-! ## Part 5: product decomposition of the paper's `MunnAlg` model -/

section MunnAlgProductEquiv

variable {F : Type*} [Field F] {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {A : ι → Type*} [∀ i, Ring (A i)] [∀ i, Algebra F (A i)]
variable {n : ℕ}

/-- The direct-product decomposition of the paper's Munn algebra model
`MunnAlg F (∀ i, A i) n P` as an algebra equivalence. -/
noncomputable def munnAlgProdAlgEquiv (P : Matrix (Fin n) (Fin n) (∀ i, A i)) :
    Zpd.MunnPaperM.MunnAlg F (∀ i, A i) n P ≃ₐ[F]
      ∀ i, Zpd.MunnPaperM.MunnAlg F (A i) n (componentP P i) :=
  (munnToMunnAlgAlgEquiv (F := F) (B := ∀ i, A i) (n := n) P).symm.trans
    ((munnProdAlgEquiv (F := F) (κ := Fin n) (A := A) P).trans
      (AlgEquiv.piCongrRight (fun i =>
        munnToMunnAlgAlgEquiv (F := F) (B := A i) (n := n) (componentP P i))))

end MunnAlgProductEquiv

section MunnAmpMatProd

variable {F : Type*} [Field F] {ι : Type*} [Fintype ι] [DecidableEq ι]
  {D : ι → Type*} [∀ i, DivisionRing (D i)] [∀ i, Algebra F (D i)] {k : ι → ℕ} {n : ℕ}

/-- The product decomposition of `Munn F (Fin n) (MatProd ι D k) P` as an
algebra equivalence to the family of component Munn algebras. -/
noncomputable def munnMatProdAlgEquiv
    (P : Matrix (Fin n) (Fin n) (Zpd.MunnPaper.MatProd ι D k)) :
    Zpd.MunnAmp.Munn F (Fin n) (Zpd.MunnPaper.MatProd ι D k) P ≃ₐ[F]
      ∀ i : ι, Zpd.MunnAmp.Munn F (Fin n)
        (Matrix (Fin (k i)) (Fin (k i)) (D i)) (componentP P i) :=
  munnProdAlgEquiv (F := F) (κ := Fin n)
    (A := fun i => Matrix (Fin (k i)) (Fin (k i)) (D i)) P

/-- The product decomposition of the paper's Munn algebra
`MunnAlg F (MatProd ι D k) n P` as an algebra equivalence to the family of
component Munn algebras (with sandwich matrices `componentP P i`, which are
definitionally `componentMatrix P i`). -/
noncomputable def munnAlgMatProdAlgEquiv
    (P : Matrix (Fin n) (Fin n) (Zpd.MunnPaper.MatProd ι D k)) :
    Zpd.MunnPaperM.MunnAlg F (Zpd.MunnPaper.MatProd ι D k) n P ≃ₐ[F]
      ∀ i : ι, Zpd.MunnPaperM.MunnAlg F (Matrix (Fin (k i)) (Fin (k i)) (D i)) n
        (componentP P i) :=
  munnAlgProdAlgEquiv (F := F)
    (A := fun i => Matrix (Fin (k i)) (Fin (k i)) (D i)) P

end MunnAmpMatProd

end MunnStruct
end Zpd