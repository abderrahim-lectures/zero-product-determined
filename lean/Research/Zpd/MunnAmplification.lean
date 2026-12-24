import Research.Zpd.Foundation

open Research.Zpd

/-!
# Amplification of Munn algebras and counterexamples (Block G)

This file formalizes Theorem `thm:amplification`, Theorem `thm:non-zpd-counterexample`,
Corollary `cor:dual-counterexample` and the reduced-defect part of
Corollary `cor:amplified-dual-criterion` of `papers/zpd-munn-algebras.tex`.
-/

open scoped TensorProduct Matrix
open LinearMap

set_option linter.unusedSectionVars false

namespace Zpd
namespace MunnAmp

/-! ## The Munn algebra as a non-unital algebra -/

section MunnDef

variable {F : Type*} [Field F]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {A : Type*} [Ring A] [Algebra F A]

/-- Underlying type synonym for the Munn algebra `M(A,P) = M_ι(A)` with
multiplication `X * Y = X P Y`. -/
@[ext]
structure Munn (F : Type*) [Field F] (ι : Type*) [Fintype ι] [DecidableEq ι]
    (A : Type*) [Ring A] [Algebra F A] (P : Matrix ι ι A) : Type _ where
  /-- The underlying matrix. -/
  mat : Matrix ι ι A

namespace Munn

variable {P : Matrix ι ι A}

/-- The linear equivalence between the Munn algebra type synonym and matrices. -/
def equivMatrix (P : Matrix ι ι A) : Munn F ι A P ≃ Matrix ι ι A where
  toFun X := X.mat
  invFun M := ⟨M⟩
  left_inv X := by cases X; rfl
  right_inv M := rfl

instance : AddCommGroup (Munn F ι A P) :=
  (equivMatrix P).addCommGroup

/-- The additive equivalence to matrices. -/
def equivMatrixAdd (P : Matrix ι ι A) :
    Munn F ι A P ≃+ Matrix ι ι A where
  toFun X := X.mat
  invFun M := ⟨M⟩
  left_inv X := by cases X; rfl
  right_inv M := rfl
  map_add' X Y := rfl

instance : Module F (Munn F ι A P) :=
  AddEquiv.module F (equivMatrixAdd P)

/-- The Munn multiplication `X * Y = X P Y`. -/
instance : Mul (Munn F ι A P) :=
  ⟨fun X Y => ⟨X.mat * P * Y.mat⟩⟩

@[simp]
lemma mul_mat (X Y : Munn F ι A P) :
    (X * Y).mat = X.mat * P * Y.mat := rfl

@[simp]
lemma add_mat (X Y : Munn F ι A P) :
    (X + Y).mat = X.mat + Y.mat := rfl

@[simp]
lemma neg_mat (X : Munn F ι A P) :
    (-X).mat = -X.mat := rfl

@[simp]
lemma sub_mat (X Y : Munn F ι A P) :
    (X - Y).mat = X.mat - Y.mat := rfl

@[simp]
lemma zero_mat : (0 : Munn F ι A P).mat = 0 := rfl

@[simp]
lemma smul_mat (c : F) (X : Munn F ι A P) :
    (c • X).mat = c • X.mat := rfl

instance : NonUnitalNonAssocRing (Munn F ι A P) where
  left_distrib X Y Z := by
    apply Munn.ext
    change X.mat * P * (Y.mat + Z.mat) =
      X.mat * P * Y.mat + X.mat * P * Z.mat
    rw [Matrix.mul_add]
  right_distrib X Y Z := by
    apply Munn.ext
    change (X.mat + Y.mat) * P * Z.mat =
      X.mat * P * Z.mat + Y.mat * P * Z.mat
    simp only [Matrix.add_mul]
  zero_mul X := by
    apply Munn.ext
    change (0 : Matrix ι ι A) * P * X.mat = 0
    rw [Matrix.zero_mul, Matrix.zero_mul]
  mul_zero X := by
    apply Munn.ext
    change X.mat * P * (0 : Matrix ι ι A) = 0
    simp only [Matrix.mul_zero]

/-- Associativity of the Munn multiplication. -/
lemma mul_assoc (X Y Z : Munn F ι A P) :
    (X * Y) * Z = X * (Y * Z) := by
  apply Munn.ext
  change (X.mat * P * Y.mat) * P * Z.mat =
    X.mat * P * (Y.mat * P * Z.mat)
  simp only [Matrix.mul_assoc]

/-- Scalar action commutes with right multiplication in the Munn algebra. -/
lemma smul_mul_assoc (c : F) (X Y : Munn F ι A P) :
    (c • X) * Y = c • (X * Y) := by
  apply Munn.ext
  change (c • X.mat) * P * Y.mat = c • (X.mat * P * Y.mat)
  simp only [Matrix.smul_mul]

/-- Scalar action commutes with left multiplication in the Munn algebra. -/
lemma mul_smul_assoc (c : F) (X Y : Munn F ι A P) :
    X * (c • Y) = c • (X * Y) := by
  apply Munn.ext
  change X.mat * P * (c • Y.mat) = c • (X.mat * P * Y.mat)
  simp only [Matrix.mul_smul]

instance : IsScalarTower F (Munn F ι A P) (Munn F ι A P) where
  smul_assoc c X Y := by
    change (c • X) * Y = c • (X * Y)
    exact smul_mul_assoc c X Y

instance : SMulCommClass F (Munn F ι A P) (Munn F ι A P) where
  smul_comm c X Y := by
    change c • (X * Y) = X * (c • Y)
    exact (mul_smul_assoc c X Y).symm


/-- The linear equivalence between the Munn algebra type synonym and matrices. -/
def equivMatrixLinear (P : Matrix ι ι A) :
    Munn F ι A P ≃ₗ[F] Matrix ι ι A where
  toFun X := X.mat
  invFun M := ⟨M⟩
  left_inv X := by cases X; rfl
  right_inv M := rfl
  map_add' X Y := rfl
  map_smul' c X := rfl

instance finite [Module.Finite F A] : Module.Finite F (Munn F ι A P) :=
  Module.Finite.equiv (equivMatrixLinear (F := F) (ι := ι) (A := A) P).symm

end Munn

end MunnDef


/-! ## Block expansion of matrices -/

section BlockExpansion

variable {F : Type*} [Field F]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {κ : Type*} [Fintype κ] [DecidableEq κ]
variable {A : Type*} [Ring A] [Algebra F A]

/-- The block expansion of a matrix of matrices into a matrix indexed by the
product index type. -/
def blockFun (X : Matrix ι ι (Matrix κ κ A)) : Matrix (ι × κ) (ι × κ) A :=
  Matrix.of fun p q => X p.1 q.1 p.2 q.2

/-- The inverse of `blockFun`, grouping entries into blocks. -/
def unblockFun (M : Matrix (ι × κ) (ι × κ) A) : Matrix ι ι (Matrix κ κ A) :=
  Matrix.of fun i j => Matrix.of fun a b => M (i, a) (j, b)

/-- Entry formula for the block expansion. -/
@[simp]
lemma blockFun_apply (X : Matrix ι ι (Matrix κ κ A)) (i j : ι) (a b : κ) :
    blockFun X (i, a) (j, b) = X i j a b := rfl

/-- Entry formula for the inverse block expansion. -/
@[simp]
lemma unblockFun_apply (M : Matrix (ι × κ) (ι × κ) A) (i j : ι) (a b : κ) :
    unblockFun M i j a b = M (i, a) (j, b) := rfl

/-- `blockFun` and `unblockFun` are mutually inverse. -/
lemma blockFun_unblockFun (M : Matrix (ι × κ) (ι × κ) A) :
    blockFun (unblockFun M) = M := by
  apply Matrix.ext
  rintro ⟨i, a⟩ ⟨j, b⟩
  rfl

/-- `unblockFun` and `blockFun` are mutually inverse. -/
lemma unblockFun_blockFun (X : Matrix ι ι (Matrix κ κ A)) :
    unblockFun (blockFun X) = X := by
  apply Matrix.ext
  intro i j
  apply Matrix.ext
  intro a b
  rfl

/-- The linear equivalence between block matrices and expanded matrices. -/
def blockLinearEquiv :
    Matrix ι ι (Matrix κ κ A) ≃ₗ[F] Matrix (ι × κ) (ι × κ) A where
  toFun := blockFun
  invFun := unblockFun
  left_inv := unblockFun_blockFun
  right_inv := blockFun_unblockFun
  map_add' X Y := by
    apply Matrix.ext
    rintro ⟨i, a⟩ ⟨j, b⟩
    rfl
  map_smul' c X := by
    apply Matrix.ext
    rintro ⟨i, a⟩ ⟨j, b⟩
    rfl

/-- Block expansion is multiplicative for ordinary matrix multiplication. -/
lemma blockFun_mul (M N : Matrix ι ι (Matrix κ κ A)) :
    blockFun (M * N) = blockFun M * blockFun N := by
  apply Matrix.ext
  rintro ⟨i, a⟩ ⟨l, c⟩
  simp only [blockFun_apply, Matrix.mul_apply, Matrix.sum_apply]
  rw [Fintype.sum_prod_type (fun p : ι × κ => blockFun M (i, a) p * blockFun N p (l, c))]
  rfl

/-- The block expansion of a sandwich matrix. -/
def blockP (P : Matrix ι ι (Matrix κ κ A)) : Matrix (ι × κ) (ι × κ) A :=
  blockFun P

/-- The block algebra identification `M_n(M_r(A)) ≃ M_{nr}(A)` as a linear
equivalence of Munn algebras. -/
def munnBlockLinearEquiv (P : Matrix ι ι (Matrix κ κ A)) :
    Munn F ι (Matrix κ κ A) P ≃ₗ[F] Munn F (ι × κ) A (blockP P) :=
  (Munn.equivMatrixLinear P).trans
    ((blockLinearEquiv (F := F) (ι := ι) (κ := κ) (A := A)).trans
      (Munn.equivMatrixLinear (blockP P)).symm)

/-- Underlying matrix of the block Munn-algebra identification. -/
@[simp]
lemma munnBlockLinearEquiv_mat_eq (P : Matrix ι ι (Matrix κ κ A))
    (X : Munn F ι (Matrix κ κ A) P) :
    (munnBlockLinearEquiv P X).mat = blockFun X.mat := rfl

/-- Entry formula for the block Munn-algebra identification. -/
@[simp]
lemma munnBlockLinearEquiv_mat (P : Matrix ι ι (Matrix κ κ A))
    (X : Munn F ι (Matrix κ κ A) P) (i j : ι) (a b : κ) :
    (munnBlockLinearEquiv P X).mat (i, a) (j, b) = X.mat i j a b := rfl

/-- The block identification preserves the Munn product. -/
lemma munnBlockLinearEquiv_mul (P : Matrix ι ι (Matrix κ κ A))
    (X Y : Munn F ι (Matrix κ κ A) P) :
    munnBlockLinearEquiv P (X * Y) =
      munnBlockLinearEquiv P X * munnBlockLinearEquiv P Y := by
  apply Munn.ext
  rw [munnBlockLinearEquiv_mat_eq, Munn.mul_mat, Munn.mul_mat,
    munnBlockLinearEquiv_mat_eq, munnBlockLinearEquiv_mat_eq]
  change blockFun (X.mat * P * Y.mat) =
    blockFun X.mat * blockFun P * blockFun Y.mat
  rw [blockFun_mul, blockFun_mul]

/-- The inverse block identification also preserves the Munn product. -/
lemma munnBlockLinearEquiv_symm_mul (P : Matrix ι ι (Matrix κ κ A))
    (X Y : Munn F (ι × κ) A (blockP P)) :
    (munnBlockLinearEquiv P).symm (X * Y) =
      (munnBlockLinearEquiv P).symm X * (munnBlockLinearEquiv P).symm Y := by
  apply (munnBlockLinearEquiv P).injective
  rw [munnBlockLinearEquiv_mul]
  simp only [LinearEquiv.apply_symm_apply]

/-- The Munn algebra `M(M_r(A), P)` is isomorphic, as a (non-unital) `F`-algebra,
to `M(A, blockP P)`. -/
theorem amplification_iso (P : Matrix ι ι (Matrix κ κ A)) :
    ∃ e : Munn F ι (Matrix κ κ A) P ≃ₗ[F] Munn F (ι × κ) A (blockP P),
      (∀ X Y, e (X * Y) = e X * e Y) :=
  ⟨munnBlockLinearEquiv P, munnBlockLinearEquiv_mul P⟩

end BlockExpansion


/-! ## The reduced sandwich bilinear map `F_P` -/

section Sandwich

variable {F : Type*} [Field F]
variable {ι : Type*} [Fintype ι]
variable {B : Type*} [Ring B] [Algebra F B]

/-- The row vector space `V = B^ι`. -/
abbrev Row (ι : Type*) (B : Type*) := ι → B

/-- The sandwich bilinear map `F_P(x,y) = ∑_{j,k} x_j p_{jk} y_k`. -/
def sandwichBilin (P : Matrix ι ι B) :
    Row ι B →ₗ[F] Row ι B →ₗ[F] B :=
  LinearMap.mk₂ F
    (fun x y => ∑ j : ι, ∑ k : ι, x j * P j k * y k)
    (fun x₁ x₂ y => by
      simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib])
    (fun c x y => by
      simp only [Pi.smul_apply, Algebra.smul_def, Finset.mul_sum, mul_assoc])
    (fun x y₁ y₂ => by
      simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib])
    (fun c x y => by
      -- move the central scalar from the right factor to the left of the sum
      have hc : ∀ j k : ι,
          x j * P j k * (c • y k) =
            algebraMap F B c * (x j * P j k * y k) := by
        intro j k
        rw [Algebra.smul_def]
        calc
          x j * P j k * (algebraMap F B c * y k) =
              (x j * P j k * algebraMap F B c) * y k :=
            (mul_assoc (x j * P j k) (algebraMap F B c) (y k)).symm
          _ = (algebraMap F B c * (x j * P j k)) * y k := by
                rw [(Algebra.commutes c (x j * P j k)).symm]
          _ = algebraMap F B c * (x j * P j k * y k) :=
            mul_assoc (algebraMap F B c) (x j * P j k) (y k)
      change (∑ j : ι, ∑ k : ι, x j * P j k * (c • y k)) =
        c • (∑ j : ι, ∑ k : ι, x j * P j k * y k)
      rw [Algebra.smul_def, Finset.mul_sum]
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro k _
      exact hc j k)

@[simp]
lemma sandwichBilin_apply (P : Matrix ι ι B) (x y : Row ι B) :
    sandwichBilin (F := F) P x y = ∑ j : ι, ∑ k : ι, x j * P j k * y k := rfl

/-- The linearization `\widetilde F_P : V ⊗_F V → B`. -/
noncomputable def sandwichTensor (P : Matrix ι ι B) :
    (Row ι B) ⊗[F] (Row ι B) →ₗ[F] B :=
  TensorProduct.lift (sandwichBilin P)

@[simp]
lemma sandwichTensor_tmul (P : Matrix ι ι B) (x y : Row ι B) :
    sandwichTensor (F := F) P (x ⊗ₜ[F] y) = sandwichBilin (F := F) P x y := rfl

/-- The zero-product tensor span `Z₂(F_P)`. -/
noncomputable def sandwichZ2 (P : Matrix ι ι B) :
    Submodule F ((Row ι B) ⊗[F] (Row ι B)) :=
  Submodule.span F {t | ∃ x y : Row ι B, sandwichBilin (F := F) P x y = 0 ∧
    t = x ⊗ₜ[F] y}

/-- The kernel `ker \widetilde F_P`. -/
noncomputable def sandwichKernel (P : Matrix ι ι B) :
    Submodule F ((Row ι B) ⊗[F] (Row ι B)) :=
  LinearMap.ker (sandwichTensor (F := F) P)

lemma sandwichZ2_le_kernel (P : Matrix ι ι B) :
    sandwichZ2 (F := F) P ≤ sandwichKernel (F := F) P := by
  unfold sandwichZ2
  rw [Submodule.span_le]
  rintro t ⟨x, y, hxy, rfl⟩
  unfold sandwichKernel
  simp only [SetLike.mem_coe, LinearMap.mem_ker, sandwichTensor_tmul, hxy]

lemma tmul_mem_sandwichZ2 {P : Matrix ι ι B} {x y : Row ι B}
    (h : sandwichBilin (F := F) P x y = 0) :
    x ⊗ₜ[F] y ∈ sandwichZ2 (F := F) P :=
  Submodule.subset_span ⟨x, y, h, rfl⟩

/-- The reduced defect `δ(B,P) = dim ker F_P - dim Z₂(F_P)` for a
finite-dimensional coefficient algebra `B`. -/
noncomputable def sandwichDefect [Module.Finite F B] (P : Matrix ι ι B) : ℕ :=
  Module.finrank F (sandwichKernel (F := F) P) -
    Module.finrank F (sandwichZ2 (F := F) P)

end Sandwich


/-! ## Scaling of the reduced kernel and zero-product space under amplification -/

section Scaling

variable {F : Type*} [Field F]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {κ : Type*} [Fintype κ] [DecidableEq κ]
variable {A : Type*} [Ring A] [Algebra F A]

/-- The row-slice linear equivalence `(M_r(A))^n ≃ (A^{nr})^r`. -/
def rowSliceEquiv (κ : Type*) [Fintype κ] [DecidableEq κ] :
    Row ι (Matrix κ κ A) ≃ₗ[F] (κ → Row (ι × κ) A) where
  toFun x a := fun p => x p.1 a p.2
  invFun f := fun j => Matrix.of fun a b => f a (j, b)
  map_add' x y := by
    apply funext; intro a; apply funext; intro p
    rfl
  map_smul' c x := by
    apply funext; intro a; apply funext; intro p
    rfl
  left_inv x := by
    apply funext; intro j; apply Matrix.ext; intro a b
    rfl
  right_inv f := by
    apply funext; intro a; apply funext; intro p
    rcases p with ⟨j, b⟩
    rfl

/-- The column-slice linear equivalence `(M_r(A))^n ≃ (A^{nr})^r`. -/
def colSliceEquiv (κ : Type*) [Fintype κ] [DecidableEq κ] :
    Row ι (Matrix κ κ A) ≃ₗ[F] (κ → Row (ι × κ) A) where
  toFun y b := fun p => y p.1 p.2 b
  invFun g := fun k => Matrix.of fun d b => g b (k, d)
  map_add' x y := by
    apply funext; intro b; apply funext; intro p
    rfl
  map_smul' c x := by
    apply funext; intro b; apply funext; intro p
    rfl
  left_inv y := by
    apply funext; intro k; apply Matrix.ext; intro d b
    rfl
  right_inv g := by
    apply funext; intro b; apply funext; intro p
    rcases p with ⟨k, d⟩
    rfl

/-- Component formula for `F_P` under block expansion: the `(a,b)`-entry of
`F_P(x,y)` is `F_{\widehat P}` of the `a`-th row slice of `x` and the
`b`-th column slice of `y`. -/
lemma sandwichBilin_block_entry (P : Matrix ι ι (Matrix κ κ A))
    (x y : Row ι (Matrix κ κ A)) (a b : κ) :
    sandwichBilin (F := F) P x y a b =
      sandwichBilin (F := F) (blockP P)
        (rowSliceEquiv (F := F) (ι := ι) (A := A) κ x a)
        (colSliceEquiv (F := F) (ι := ι) (A := A) κ y b) := by
  simp only [sandwichBilin_apply, blockP, blockFun_apply, rowSliceEquiv,
    colSliceEquiv, LinearEquiv.coe_mk, Matrix.sum_apply, Matrix.mul_apply,
    Finset.sum_mul, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro j _
  calc
    ∑ k : ι, ∑ c : κ, ∑ d : κ, x j a d * P j k d c * y k c b
      = ∑ k : ι, ∑ d : κ, ∑ c : κ, x j a d * P j k d c * y k c b := by
          apply Finset.sum_congr rfl
          intro k _
          rw [Finset.sum_comm]
    _ = ∑ d : κ, ∑ k : ι, ∑ c : κ, x j a d * P j k d c * y k c b := by
          rw [Finset.sum_comm]

/-- Tensor product of finite products: `(κ→W) ⊗ (κ→W) ≃ κ→κ→(W⊗W)`. -/
noncomputable def tensorMatrixEquiv :
    (κ → Row (ι × κ) A) ⊗[F] (κ → Row (ι × κ) A) ≃ₗ[F]
      (κ → κ → (Row (ι × κ) A) ⊗[F] (Row (ι × κ) A)) :=
  (TensorProduct.piLeft F (κ → Row (ι × κ) A) (fun _ : κ => Row (ι × κ) A)).trans
    (LinearEquiv.piCongrRight fun _ : κ =>
      TensorProduct.piRight F F (Row (ι × κ) A) (fun _ : κ => Row (ι × κ) A))

/-- The total tensor slice equivalence `(B^n ⊗ B^n) ≃ M_r(V' ⊗ V')`. -/
noncomputable def tensorSliceEquiv :
    (Row ι (Matrix κ κ A)) ⊗[F] (Row ι (Matrix κ κ A)) ≃ₗ[F]
      (κ → κ → (Row (ι × κ) A) ⊗[F] (Row (ι × κ) A)) :=
  (TensorProduct.congr
      (rowSliceEquiv (F := F) (ι := ι) (A := A) κ)
      (colSliceEquiv (F := F) (ι := ι) (A := A) κ)).trans
    tensorMatrixEquiv

@[simp]
lemma tensorSliceEquiv_tmul (x y : Row ι (Matrix κ κ A)) (a b : κ) :
    tensorSliceEquiv (F := F) (ι := ι) (κ := κ) (A := A) (x ⊗ₜ[F] y) a b =
      rowSliceEquiv (F := F) (ι := ι) (A := A) κ x a ⊗ₜ[F]
        colSliceEquiv (F := F) (ι := ι) (A := A) κ y b := by
  simp only [tensorSliceEquiv, tensorMatrixEquiv, LinearEquiv.trans_apply,
    TensorProduct.congr_tmul, LinearEquiv.piCongrRight_apply,
    TensorProduct.piLeft, TensorProduct.piRight_apply,
    TensorProduct.piRightHom_tmul, TensorProduct.comm_tmul]

/-- Entrywise formula for the linearization of `F_P` under `tensorSliceEquiv`. -/
lemma sandwichTensor_block_entry (P : Matrix ι ι (Matrix κ κ A))
    (z : (Row ι (Matrix κ κ A)) ⊗[F] (Row ι (Matrix κ κ A))) (a b : κ) :
    sandwichTensor (F := F) P z a b =
      sandwichTensor (F := F) (blockP P)
        (tensorSliceEquiv (F := F) (ι := ι) (κ := κ) (A := A) z a b) := by
  induction z using TensorProduct.inductionOn with
  | tmul x y =>
    simp only [sandwichTensor_tmul, tensorSliceEquiv_tmul]
    exact sandwichBilin_block_entry P x y a b
  | add z₁ z₂ ih₁ ih₂ =>
    simp only [map_add, Pi.add_apply, Matrix.add_apply, ih₁, ih₂]


/-- The vector with row slice equal to `u` at row `a` and zero elsewhere. -/
def rowVecAt (a : κ) (u : Row (ι × κ) A) : Row ι (Matrix κ κ A) :=
  fun j => Matrix.of fun a' b' => if a' = a then u (j, b') else 0

/-- The vector with column slice equal to `v` at column `b` and zero elsewhere. -/
def colVecAt (b : κ) (v : Row (ι × κ) A) : Row ι (Matrix κ κ A) :=
  fun k => Matrix.of fun d b' => if b' = b then v (k, d) else 0

@[simp]
lemma rowSliceEquiv_rowVecAt (a a' : κ) (u : Row (ι × κ) A) :
    rowSliceEquiv (F := F) (ι := ι) (A := A) κ (rowVecAt a u) a' =
      if a' = a then u else 0 := by
  funext p
  rcases p with ⟨j, b'⟩
  change rowVecAt a u j a' b' = (if a' = a then u else 0) (j, b')
  unfold rowVecAt
  by_cases h : a' = a <;>
    simp only [h, ite_true, ite_false, Matrix.of_apply, Pi.zero_apply]

@[simp]
lemma colSliceEquiv_colVecAt (b b' : κ) (v : Row (ι × κ) A) :
    colSliceEquiv (F := F) (ι := ι) (A := A) κ (colVecAt b v) b' =
      if b' = b then v else 0 := by
  funext p
  rcases p with ⟨k, d⟩
  change colVecAt b v k d b' = (if b' = b then v else 0) (k, d)
  unfold colVecAt
  by_cases h : b' = b <;>
    simp only [h, ite_true, ite_false, Matrix.of_apply, Pi.zero_apply]

lemma sandwichBilin_rowVecAt_colVecAt (P : Matrix ι ι (Matrix κ κ A))
    (a b : κ) (u v : Row (ι × κ) A) (a' b' : κ) :
    sandwichBilin (F := F) P (rowVecAt a u) (colVecAt b v) a' b' =
      if a' = a ∧ b' = b then sandwichBilin (F := F) (blockP P) u v else 0 := by
  rw [sandwichBilin_block_entry]
  simp only [rowSliceEquiv_rowVecAt, colSliceEquiv_colVecAt]
  by_cases ha : a' = a <;> by_cases hb : b' = b <;>
    simp only [ha, hb, ite_true, ite_false, and_self, and_false, false_and,
      map_zero, LinearMap.zero_apply]

/-- The matrix with a single nonzero entry `t` at position `(a,b)`. -/
def singleEntry (a b : κ) (t : (Row (ι × κ) A) ⊗[F] (Row (ι × κ) A)) :
    κ → κ → (Row (ι × κ) A) ⊗[F] (Row (ι × κ) A) :=
  fun a' b' => if a' = a ∧ b' = b then t else 0

@[simp]
lemma singleEntry_self (a b : κ) (t : (Row (ι × κ) A) ⊗[F] (Row (ι × κ) A)) :
    singleEntry a b t a b = t := by
  change (if a = a ∧ b = b then t else 0) = t
  rw [if_pos ⟨rfl, rfl⟩]

/-- Single-entry insertion as a linear map. -/
def singleEntryLinear (a b : κ) :
    ((Row (ι × κ) A) ⊗[F] (Row (ι × κ) A)) →ₗ[F]
      (κ → κ → (Row (ι × κ) A) ⊗[F] (Row (ι × κ) A)) where
  toFun := singleEntry a b
  map_add' s t := by
    funext a' b'
    by_cases h : a' = a ∧ b' = b <;>
      simp only [singleEntry, h, ite_true, ite_false, and_self, Pi.add_apply,
        add_zero]
  map_smul' c s := by
    funext a' b'
    by_cases h : a' = a ∧ b' = b <;>
      simp only [singleEntry, h, ite_true, ite_false, and_self, Pi.smul_apply,
        smul_zero, RingHom.id_apply]

lemma matrix_eq_sum_singleEntry
    (M : κ → κ → (Row (ι × κ) A) ⊗[F] (Row (ι × κ) A)) :
    M = ∑ a : κ, ∑ b : κ, singleEntry (F := F) (ι := ι) (A := A) a b (M a b) := by
  funext a₀ b₀
  simp only [Finset.sum_apply, singleEntry]
  rw [Finset.sum_eq_single a₀]
  · rw [Finset.sum_eq_single b₀]
    · simp only [and_self, ite_true]
    · intro b _ hb
      have h : ¬ (a₀ = a₀ ∧ b₀ = b) := fun hc => hb hc.2.symm
      rw [if_neg h]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro a _ ha
    apply Finset.sum_eq_zero
    intro b _
    have h : ¬ (a₀ = a ∧ b₀ = b) := by
      intro hcon; exact ha hcon.1.symm
    rw [if_neg h]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- The preimage under `tensorSliceEquiv` of a single-entry matrix `u⊗v` is a
zero-product tensor of `F_P` whenever `F_{\widehat P}(u,v) = 0`. -/
lemma preimage_singleEntry_tmul_mem (P : Matrix ι ι (Matrix κ κ A))
    (a b : κ) (u v : Row (ι × κ) A)
    (huv : sandwichBilin (F := F) (blockP P) u v = 0) :
    (tensorSliceEquiv (F := F) (ι := ι) (κ := κ) (A := A)).symm
      (singleEntry (F := F) (ι := ι) (A := A) a b (u ⊗ₜ[F] v)) ∈
        sandwichZ2 (F := F) P := by
  have heval : tensorSliceEquiv (F := F) (ι := ι) (κ := κ) (A := A)
      (rowVecAt a u ⊗ₜ[F] colVecAt b v) =
      singleEntry (F := F) (ι := ι) (A := A) a b (u ⊗ₜ[F] v) := by
    funext a' b'
    simp only [tensorSliceEquiv_tmul, rowSliceEquiv_rowVecAt,
      colSliceEquiv_colVecAt, singleEntry]
    by_cases ha : a' = a <;> by_cases hb : b' = b <;>
      simp only [ha, hb, ite_true, ite_false, and_self, and_false, false_and,
        Pi.zero_apply, TensorProduct.zero_tmul, TensorProduct.tmul_zero]
  have hzero : sandwichBilin (F := F) P (rowVecAt a u) (colVecAt b v) = 0 := by
    apply Matrix.ext
    intro a' b'
    rw [Matrix.zero_apply, sandwichBilin_rowVecAt_colVecAt]
    by_cases h : a' = a ∧ b' = b
    · rcases h with ⟨rfl, rfl⟩
      rw [if_pos ⟨rfl, rfl⟩]
      exact huv
    · rw [if_neg h]
  have hmem : rowVecAt a u ⊗ₜ[F] colVecAt b v ∈ sandwichZ2 (F := F) P :=
    tmul_mem_sandwichZ2 hzero
  rw [← heval]
  rw [LinearEquiv.symm_apply_apply]
  exact hmem

/-- Forward direction of the `Z₂` comparison under `tensorSliceEquiv`. -/
lemma tensorSlice_mem_sandwichZ2_forward (P : Matrix ι ι (Matrix κ κ A))
    {z : (Row ι (Matrix κ κ A)) ⊗[F] (Row ι (Matrix κ κ A))}
    (hz : z ∈ sandwichZ2 (F := F) P) (a b : κ) :
    tensorSliceEquiv (F := F) (ι := ι) (κ := κ) (A := A) z a b ∈
      sandwichZ2 (F := F) (blockP P) := by
  change z ∈ Submodule.span F
    {t | ∃ x y : Row ι (Matrix κ κ A), sandwichBilin (F := F) P x y = 0 ∧
      t = x ⊗ₜ[F] y} at hz
  induction hz using Submodule.span_induction with
  | mem t ht =>
      rcases ht with ⟨x, y, hxy, rfl⟩
      simp only [tensorSliceEquiv_tmul]
      apply Submodule.subset_span
      refine ⟨rowSliceEquiv (F := F) (ι := ι) (A := A) κ x a,
        colSliceEquiv (F := F) (ι := ι) (A := A) κ y b, ?_, rfl⟩
      have h := sandwichBilin_block_entry (F := F) P x y a b
      rw [hxy] at h
      exact h.symm
  | zero =>
      simp only [map_zero, Pi.zero_apply, Matrix.zero_apply]
      exact Submodule.zero_mem _
  | add x y hx hy ihx ihy =>
      simp only [map_add, Pi.add_apply]
      exact Submodule.add_mem _ ihx ihy
  | smul c x hx ih =>
      simp only [map_smul, Pi.smul_apply]
      exact Submodule.smul_mem _ c ih

/-- Preimage of a single-entry matrix with entry in `Z₂(F_{\widehat P})`
lies in `Z₂(F_P)`. -/
lemma preimage_singleEntry_mem (P : Matrix ι ι (Matrix κ κ A))
    (a b : κ) {t : (Row (ι × κ) A) ⊗[F] (Row (ι × κ) A)}
    (ht : t ∈ sandwichZ2 (F := F) (blockP P)) :
    (tensorSliceEquiv (F := F) (ι := ι) (κ := κ) (A := A)).symm
      (singleEntry (F := F) (ι := ι) (A := A) a b t) ∈
        sandwichZ2 (F := F) P := by
  change t ∈ Submodule.span F
    {s | ∃ u v : Row (ι × κ) A,
      sandwichBilin (F := F) (blockP P) u v = 0 ∧ s = u ⊗ₜ[F] v} at ht
  induction ht using Submodule.span_induction with
  | mem t ht =>
      rcases ht with ⟨u, v, huv, rfl⟩
      exact preimage_singleEntry_tmul_mem (F := F) P a b u v huv
  | zero =>
      have h0 : singleEntry (F := F) (ι := ι) (A := A) a b
          (0 : (Row (ι × κ) A) ⊗[F] (Row (ι × κ) A)) = 0 := by
        funext a' b'
        by_cases h : a' = a ∧ b' = b <;>
          simp only [singleEntry, h, ite_true, ite_false, and_self, Pi.zero_apply]
      rw [h0]
      simp only [map_zero]
      exact Submodule.zero_mem _
  | add s t hs ht ihs iht =>
      have hadd : singleEntry (F := F) (ι := ι) (A := A) a b (s + t) =
          singleEntry (F := F) (ι := ι) (A := A) a b s +
            singleEntry (F := F) (ι := ι) (A := A) a b t := by
        funext a' b'
        by_cases h : a' = a ∧ b' = b <;>
          simp only [singleEntry, h, ite_true, ite_false, and_self, Pi.add_apply,
            add_zero, zero_add]
      rw [hadd, map_add]
      exact Submodule.add_mem _ ihs iht
  | smul c s hs ih =>
      have hsmul : singleEntry (F := F) (ι := ι) (A := A) a b (c • s) =
          c • singleEntry (F := F) (ι := ι) (A := A) a b s := by
        funext a' b'
        by_cases h : a' = a ∧ b' = b <;>
          simp only [singleEntry, h, ite_true, ite_false, and_self, Pi.smul_apply,
            smul_zero]
      rw [hsmul, map_smul]
      exact Submodule.smul_mem _ c ih

/-- Backward direction of the `Z₂` comparison under `tensorSliceEquiv`. -/
lemma tensorSlice_mem_sandwichZ2_backward (P : Matrix ι ι (Matrix κ κ A))
    {z : (Row ι (Matrix κ κ A)) ⊗[F] (Row ι (Matrix κ κ A))}
    (hz : ∀ a b : κ,
      tensorSliceEquiv (F := F) (ι := ι) (κ := κ) (A := A) z a b ∈
        sandwichZ2 (F := F) (blockP P)) :
    z ∈ sandwichZ2 (F := F) P := by
  set e := tensorSliceEquiv (F := F) (ι := ι) (κ := κ) (A := A)
  have hdecomp := matrix_eq_sum_singleEntry (F := F) (ι := ι) (A := A) (e z)
  have hsum_mem :
      (∑ a : κ, ∑ b : κ, e.symm
        (singleEntry (F := F) (ι := ι) (A := A) a b (e z a b))) ∈
        sandwichZ2 (F := F) P := by
    apply Submodule.sum_mem
    intro a _
    apply Submodule.sum_mem
    intro b _
    exact preimage_singleEntry_mem P a b (hz a b)
  have heq : z = ∑ a : κ, ∑ b : κ, e.symm
      (singleEntry (F := F) (ι := ι) (A := A) a b (e z a b)) := by
    calc
      z = e.symm (e z) := (LinearEquiv.symm_apply_apply e z).symm
      _ = e.symm (∑ a : κ, ∑ b : κ,
            singleEntry (F := F) (ι := ι) (A := A) a b (e z a b)) :=
            congrArg e.symm hdecomp
      _ = ∑ a : κ, ∑ b : κ, e.symm
            (singleEntry (F := F) (ι := ι) (A := A) a b (e z a b)) := by
          simp only [map_sum]
  rw [heq]
  exact hsum_mem

/-- Membership criterion for `Z₂(F_P)` under the tensor slice equivalence. -/
theorem mem_sandwichZ2_iff (P : Matrix ι ι (Matrix κ κ A))
    (z : (Row ι (Matrix κ κ A)) ⊗[F] (Row ι (Matrix κ κ A))) :
    z ∈ sandwichZ2 (F := F) P ↔
      ∀ a b : κ,
        tensorSliceEquiv (F := F) (ι := ι) (κ := κ) (A := A) z a b ∈
          sandwichZ2 (F := F) (blockP P) :=
  ⟨fun hz a b => tensorSlice_mem_sandwichZ2_forward P hz a b,
    fun hz => tensorSlice_mem_sandwichZ2_backward P hz⟩

/-- Generic slice equivalence for a submodule `S` of `V⊗V` compared with a
submodule `T` of `V'⊗V'` entrywise. -/
noncomputable def submoduleSliceEquiv
    (S : Submodule F ((Row ι (Matrix κ κ A)) ⊗[F] (Row ι (Matrix κ κ A))))
    (T : Submodule F ((Row (ι × κ) A) ⊗[F] (Row (ι × κ) A)))
    (hST : ∀ z, z ∈ S ↔
      ∀ a b : κ,
        tensorSliceEquiv (F := F) (ι := ι) (κ := κ) (A := A) z a b ∈ T) :
    S ≃ₗ[F] (κ → κ → T) := by
  set e := tensorSliceEquiv (F := F) (ι := ι) (κ := κ) (A := A)
  have hmk : ∀ M : κ → κ → T,
      e.symm (fun a b => (M a b).1) ∈ S := by
    intro M
    apply (hST _).mpr
    intro a b
    have h := congrFun (congrFun
      (LinearEquiv.apply_symm_apply e (fun a b => (M a b).1)) a) b
    change e (e.symm (fun a b => (M a b).1)) a b ∈ T
    rw [h]
    exact (M a b).2
  refine
    { toFun := fun z a b => ⟨e z.1 a b, (hST z.1).mp z.2 a b⟩
      invFun := fun M => ⟨e.symm (fun a b => (M a b).1), hmk M⟩
      map_add' := ?_
      map_smul' := ?_
      left_inv := ?_
      right_inv := ?_ }
  · intro z w
    funext a b
    apply Subtype.ext
    change e (z.1 + w.1) a b = e z.1 a b + e w.1 a b
    rw [map_add]
    simp only [Pi.add_apply]
  · intro c z
    funext a b
    apply Subtype.ext
    change e (c • z.1) a b = c • e z.1 a b
    rw [map_smul]
    simp only [Pi.smul_apply]
  · intro z
    apply Subtype.ext
    change e.symm (e z.1) = z.1
    exact LinearEquiv.symm_apply_apply e z.1
  · intro M
    funext a b
    apply Subtype.ext
    change e (e.symm (fun a b => (M a b).1)) a b = (M a b).1
    exact congrFun (congrFun
      (LinearEquiv.apply_symm_apply e (fun a b => (M a b).1)) a) b

/-- Membership criterion for `ker \widetilde F_P` under the tensor slice
equivalence. -/
lemma mem_sandwichKernel_iff (P : Matrix ι ι (Matrix κ κ A))
    (z : (Row ι (Matrix κ κ A)) ⊗[F] (Row ι (Matrix κ κ A))) :
    z ∈ sandwichKernel (F := F) P ↔
      ∀ a b : κ,
        tensorSliceEquiv (F := F) (ι := ι) (κ := κ) (A := A) z a b ∈
          sandwichKernel (F := F) (blockP P) := by
  constructor
  · intro hz a b
    change sandwichTensor (F := F) P z = 0 at hz
    change sandwichTensor (F := F) (blockP P)
      (tensorSliceEquiv (F := F) (ι := ι) (κ := κ) (A := A) z a b) = 0
    have h := sandwichTensor_block_entry (F := F) P z a b
    rw [hz, Matrix.zero_apply] at h
    exact h.symm
  · intro hz
    change sandwichTensor (F := F) P z = 0
    apply Matrix.ext
    intro a b
    rw [Matrix.zero_apply, sandwichTensor_block_entry (F := F) P z a b]
    have hb := hz a b
    change sandwichTensor (F := F) (blockP P)
      (tensorSliceEquiv (F := F) (ι := ι) (κ := κ) (A := A) z a b) = 0 at hb
    exact hb

/-- The kernel `ker \widetilde F_P` is a matrix of `r×r` copies of the kernel
of `\widetilde F_{\widehat P}`. -/
noncomputable def kernelSliceEquiv (P : Matrix ι ι (Matrix κ κ A)) :
    sandwichKernel (F := F) P ≃ₗ[F]
      (κ → κ → sandwichKernel (F := F) (blockP P)) :=
  submoduleSliceEquiv (sandwichKernel (F := F) P)
    (sandwichKernel (F := F) (blockP P)) (mem_sandwichKernel_iff P)

/-- The zero-product space `Z₂(F_P)` is a matrix of `r×r` copies of
`Z₂(F_{\widehat P})`. -/
noncomputable def z2SliceEquiv (P : Matrix ι ι (Matrix κ κ A)) :
    sandwichZ2 (F := F) P ≃ₗ[F]
      (κ → κ → sandwichZ2 (F := F) (blockP P)) :=
  submoduleSliceEquiv (sandwichZ2 (F := F) P)
    (sandwichZ2 (F := F) (blockP P)) (mem_sandwichZ2_iff P)

/-- Finrank of a double function space. -/
lemma finrank_pi_pi (K : Type*) [AddCommGroup K] [Module F K] [Module.Finite F K] :
    Module.finrank F (κ → κ → K) =
      Fintype.card κ * Fintype.card κ * Module.finrank F K := by
  change Module.finrank F (Matrix κ κ K) = _
  rw [Module.finrank_matrix]

/-- Scaling of the reduced kernel dimension under amplification. -/
theorem finrank_sandwichKernel_amplification [Module.Finite F A]
    (P : Matrix ι ι (Matrix κ κ A)) :
    Module.finrank F (sandwichKernel (F := F) P) =
      Fintype.card κ * Fintype.card κ *
        Module.finrank F (sandwichKernel (F := F) (blockP P)) := by
  rw [LinearEquiv.finrank_eq (kernelSliceEquiv P)]
  exact finrank_pi_pi (sandwichKernel (F := F) (blockP P))

/-- Scaling of the reduced zero-product space dimension under amplification. -/
theorem finrank_sandwichZ2_amplification [Module.Finite F A]
    (P : Matrix ι ι (Matrix κ κ A)) :
    Module.finrank F (sandwichZ2 (F := F) P) =
      Fintype.card κ * Fintype.card κ *
        Module.finrank F (sandwichZ2 (F := F) (blockP P)) := by
  rw [LinearEquiv.finrank_eq (z2SliceEquiv P)]
  exact finrank_pi_pi (sandwichZ2 (F := F) (blockP P))

/-- Scaling of the reduced defect under amplification by `r = |κ|`. -/
theorem sandwichDefect_amplification [Module.Finite F A]
    (P : Matrix ι ι (Matrix κ κ A)) :
    sandwichDefect (F := F) (B := Matrix κ κ A) P =
      Fintype.card κ * Fintype.card κ *
        sandwichDefect (F := F) (B := A) (blockP P) := by
  unfold sandwichDefect
  rw [finrank_sandwichKernel_amplification, finrank_sandwichZ2_amplification]
  rw [← Nat.mul_sub_left_distrib]
/-- Theorem `thm:amplification`: block identification of Munn algebras and
scaling of the reduced kernel, zero-product space and defect by `r^2`. -/
theorem paper_thm_amplification [Module.Finite F A]
    (hκ : 2 ≤ Fintype.card κ) (P : Matrix ι ι (Matrix κ κ A)) :
    (∃ e : Munn F ι (Matrix κ κ A) P ≃ₗ[F] Munn F (ι × κ) A (blockP P),
      (∀ X Y, e (X * Y) = e X * e Y) ∧
      (∀ X Y, e.symm (X * Y) = e.symm X * e.symm Y)) ∧
    Module.finrank F (sandwichKernel (F := F) P) =
      (Fintype.card κ * Fintype.card κ) *
        Module.finrank F (sandwichKernel (F := F) (blockP P)) ∧
    Module.finrank F (sandwichZ2 (F := F) P) =
      (Fintype.card κ * Fintype.card κ) *
        Module.finrank F (sandwichZ2 (F := F) (blockP P)) ∧
    sandwichDefect (F := F) (B := Matrix κ κ A) P =
      (Fintype.card κ * Fintype.card κ) *
        sandwichDefect (F := F) (B := A) (blockP P) :=
  ⟨⟨munnBlockLinearEquiv (F := F) P, munnBlockLinearEquiv_mul (F := F) P,
      munnBlockLinearEquiv_symm_mul (F := F) P⟩,
    finrank_sandwichKernel_amplification (F := F) P,
    finrank_sandwichZ2_amplification (F := F) P,
    sandwichDefect_amplification (F := F) P⟩

end Scaling


/-! ## Matrix algebras are generated by idempotents (for at least two indices) -/

section MatrixIdempotents

variable {F : Type*} [Field F]
variable {κ : Type*} [Fintype κ] [DecidableEq κ]
variable {A : Type*} [Ring A] [Algebra F A]

/-- Decomposition of a matrix as a sum of matrix units. -/
lemma matrix_eq_sum_single (M : Matrix κ κ A) :
    M = ∑ i : κ, ∑ j : κ, Matrix.single i j (M i j) := by
  apply Matrix.ext
  intro p q
  rw [Matrix.sum_apply p q Finset.univ
    (fun i : κ => (∑ j : κ, Matrix.single i j (M i j)))]
  have hinner : ∀ i : κ,
      (∑ j : κ, Matrix.single i j (M i j)) p q =
        ∑ j : κ, (if i = p ∧ j = q then M i j else 0) := by
    intro i
    rw [Matrix.sum_apply p q Finset.univ
      (fun j : κ => Matrix.single i j (M i j))]
    apply Finset.sum_congr rfl
    intro j _
    rw [Matrix.single_apply]
  simp only [hinner]
  rw [Finset.sum_eq_single p]
  · rw [Finset.sum_eq_single q]
    · simp only [and_self, ite_true]
    · intro j _ hj
      rw [if_neg (fun hc => hj hc.2)]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro i _ hi
    apply Finset.sum_eq_zero
    intro j _
    rw [if_neg (fun hc => hi hc.1)]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Matrix units with a diagonal entry `1` are idempotent. -/
lemma isIdempotent_single_diag_one (i : κ) :
    IsIdempotentElem (Matrix.single i i (1 : A)) := by
  rw [IsIdempotentElem]
  rw [Matrix.single_mul_single_same, mul_one]

/-- `E_ii + a E_ij` is idempotent for `i ≠ j`. -/
lemma isIdempotent_single_diag_add_single_off (i j : κ) (hij : i ≠ j) (a : A) :
    IsIdempotentElem
      (Matrix.single i i (1 : A) + Matrix.single i j a) := by
  rw [IsIdempotentElem]
  calc
    (Matrix.single i i (1 : A) + Matrix.single i j a) *
        (Matrix.single i i (1 : A) + Matrix.single i j a) =
        Matrix.single i i (1 : A) * Matrix.single i i (1 : A) +
          Matrix.single i i (1 : A) * Matrix.single i j a +
          Matrix.single i j a * Matrix.single i i (1 : A) +
          Matrix.single i j a * Matrix.single i j a := by
            noncomm_ring
    _ = Matrix.single i i (1 : A) + Matrix.single i j a := by
          rw [Matrix.single_mul_single_same,
            Matrix.single_mul_single_same,
            Matrix.single_mul_single_of_ne a i j i hij.symm 1,
            Matrix.single_mul_single_of_ne a i j i hij.symm a,
            mul_one, one_mul, add_zero, add_zero]

/-- For at least two indices, every matrix algebra over a unital algebra is
generated by its idempotents. -/
theorem matrix_generatedByIdempotents (hcard : 2 ≤ Fintype.card κ) :
    GeneratedByIdempotents (K := F) (A := Matrix κ κ A) := by
  let S := Algebra.adjoin F {e : Matrix κ κ A | IsIdempotentElem e}
  have hidem : ∀ e : Matrix κ κ A, IsIdempotentElem e → e ∈ S := by
    intro e he
    exact Algebra.subset_adjoin he
  have hdiag : ∀ i : κ, Matrix.single i i (1 : A) ∈ S := by
    intro i
    exact hidem _ (isIdempotent_single_diag_one i)
  have hexists : ∀ i : κ, ∃ j : κ, j ≠ i := by
    intro i
    by_contra h
    have hall : ∀ j : κ, j = i := by
      intro j
      by_contra hj
      exact h ⟨j, hj⟩
    have hsub : Subsingleton κ := ⟨fun a b => by
      rw [hall a, hall b]⟩
    have h1 : Fintype.card κ ≤ 1 := Fintype.card_le_one_iff_subsingleton.mpr hsub
    exact (not_le_of_gt (lt_of_lt_of_le Nat.one_lt_two hcard)) h1
  have hsingle_off : ∀ i j : κ, i ≠ j → ∀ a : A,
      Matrix.single i j a ∈ S := by
    intro i j hij a
    have h1 : Matrix.single i i (1 : A) + Matrix.single i j a ∈ S :=
      hidem _ (isIdempotent_single_diag_add_single_off i j hij a)
    have h2 : Matrix.single i i (1 : A) ∈ S := hdiag i
    have hsub := Subalgebra.sub_mem S h1 h2
    rw [add_sub_cancel_left] at hsub
    exact hsub
  have hsingle : ∀ i j : κ, ∀ a : A, Matrix.single i j a ∈ S := by
    intro i j a
    by_cases hij : i = j
    · subst hij
      obtain ⟨k, hki⟩ := hexists i
      have hik : i ≠ k := hki.symm
      have h1 : Matrix.single i k a ∈ S := hsingle_off i k hik a
      have h2 : Matrix.single k i (1 : A) ∈ S := hsingle_off k i hki 1
      have hmul := Subalgebra.mul_mem S h1 h2
      rw [Matrix.single_mul_single_same, mul_one] at hmul
      exact hmul
    · exact hsingle_off i j hij a
  have htop : S = ⊤ := by
    apply Subalgebra.ext
    intro M
    constructor
    · intro _
      trivial
    · intro _
      change M ∈ S
      rw [matrix_eq_sum_single (M := M)]
      apply Subalgebra.sum_mem S
      intro i _
      apply Subalgebra.sum_mem S
      intro j _
      exact hsingle i j (M i j)
  simpa only [GeneratedByIdempotents, S] using htop

/-- For at least two indices, a full matrix algebra over a unital algebra is
zero product determined. -/
theorem matrix_isZPDAlgebra (hcard : 2 ≤ Fintype.card κ) :
    IsZPDAlgebra (K := F) (A := Matrix κ κ A) :=
  isZPD_of_generatedByIdempotents (matrix_generatedByIdempotents hcard)

end MatrixIdempotents


/-! ## The matrix-unit sandwich map `F_{E_{e₀e₀}}` over a general coefficient algebra -/

section MatrixUnitSandwich

variable {F : Type*} [Field F]
variable {η : Type*} [Fintype η] [DecidableEq η]
variable {B : Type*} [Ring B] [Algebra F B]
variable (e0 : η)

/-- Evaluation at a fixed coordinate of a row vector. -/
def evalAt : Row η B →ₗ[F] B where
  toFun x := x e0
  map_add' x y := rfl
  map_smul' c x := rfl

/-- Insertion of a scalar in a fixed coordinate of a row vector. -/
def singleAt : B →ₗ[F] Row η B where
  toFun b := Pi.single e0 b
  map_add' a b := by
    funext j
    by_cases h : j = e0
    · subst h
      simp only [Pi.single_eq_same, Pi.add_apply]
    · simp only [Pi.single_eq_of_ne h, Pi.add_apply, zero_add]
  map_smul' c b := by
    funext j
    by_cases h : j = e0
    · subst h
      simp only [Pi.single_eq_same, Pi.smul_apply, RingHom.id_apply]
    · simp only [Pi.single_eq_of_ne h, Pi.smul_apply, smul_zero]

/-- The subspace of row vectors vanishing at the distinguished coordinate. -/
abbrev Vanish (F : Type*) [Field F] (η : Type*) [Fintype η] [DecidableEq η]
    (B : Type*) [Ring B] [Algebra F B] (e0 : η) : Submodule F (Row η B) :=
  LinearMap.ker (evalAt (F := F) (B := B) e0)

/-- Splitting a row vector as its `e0`-coordinate plus a vector vanishing there. -/
noncomputable def splitRow : Row η B ≃ₗ[F] B ×
    Vanish F η B e0 where
  toFun x := (x e0, ⟨x - singleAt (F := F) (B := B) e0 (x e0), by
    show (x - singleAt (F := F) (B := B) e0 (x e0)) e0 = 0
    simp only [Pi.sub_apply, singleAt, LinearMap.coe_mk, AddHom.coe_mk,
      Pi.single_eq_same, sub_self]⟩)
  invFun p := singleAt (F := F) (B := B) e0 p.1 + p.2.1
  map_add' x y := by
    apply Prod.ext
    · rfl
    · apply Subtype.ext
      change x + y - singleAt (F := F) (B := B) e0 ((x + y) e0) =
        (x - singleAt (F := F) (B := B) e0 (x e0)) +
          (y - singleAt (F := F) (B := B) e0 (y e0))
      simp only [Pi.add_apply, map_add]
      abel
  map_smul' c x := by
    apply Prod.ext
    · rfl
    · apply Subtype.ext
      change c • x - singleAt (F := F) (B := B) e0 ((c • x) e0) =
        c • (x - singleAt (F := F) (B := B) e0 (x e0))
      simp only [Pi.smul_apply, map_smul, smul_sub]
  left_inv x := by
    show singleAt (F := F) (B := B) e0 (x e0) +
      (x - singleAt (F := F) (B := B) e0 (x e0)) = x
    abel
  right_inv p := by
    rcases p with ⟨b, u⟩
    apply Prod.ext
    · have hu : u.1 e0 = 0 := u.2
      show (singleAt (F := F) (B := B) e0 b + u.1) e0 = b
      simp only [Pi.add_apply, singleAt, LinearMap.coe_mk, AddHom.coe_mk,
        Pi.single_eq_same, hu, add_zero]
    · apply Subtype.ext
      have hu : u.1 e0 = 0 := u.2
      show (singleAt (F := F) (B := B) e0 b + u.1) -
        singleAt (F := F) (B := B) e0
          ((singleAt (F := F) (B := B) e0 b + u.1) e0) = u.1
      simp only [Pi.add_apply, singleAt, LinearMap.coe_mk, AddHom.coe_mk,
        Pi.single_eq_same, hu, add_zero, add_sub_cancel_left]

/-- The tensor-square splitting induced by `splitRow`. -/
noncomputable def tensorSplitRow (F : Type*) [Field F] (η : Type*) [Fintype η]
    [DecidableEq η] (B : Type*) [Ring B] [Algebra F B] (e0 : η) :
    (Row η B) ⊗[F] (Row η B) ≃ₗ[F]
      ((B ⊗[F] B) × (B ⊗[F]
        Vanish F η B e0)) ×
        ((Vanish F η B e0 ⊗[F] B) ×
          (Vanish F η B e0 ⊗[F]
            Vanish F η B e0)) :=
  (TensorProduct.congr (splitRow (F := F) (B := B) e0) (splitRow (F := F) (B := B) e0)).trans
    ((TensorProduct.prodLeft F F B
        (Vanish F η B e0)
        (B × Vanish F η B e0)).trans
      (LinearEquiv.prodCongr
        (TensorProduct.prodRight F F B B
          (Vanish F η B e0))
        (TensorProduct.prodRight F F
          (Vanish F η B e0) B
          (Vanish F η B e0))))

@[simp]
lemma tensorSplitRow_tmul (x y : Row η B) :
    tensorSplitRow F η B e0 (x ⊗ₜ[F] y) =
      (((x e0) ⊗ₜ[F] (y e0),
        (x e0) ⊗ₜ[F] (splitRow (F := F) (B := B) e0 y).2),
       ((splitRow (F := F) (B := B) e0 x).2 ⊗ₜ[F] (y e0),
        (splitRow (F := F) (B := B) e0 x).2 ⊗ₜ[F]
          (splitRow (F := F) (B := B) e0 y).2)) := by
  simp only [tensorSplitRow, LinearEquiv.trans_apply, TensorProduct.congr_tmul,
    LinearEquiv.prodCongr_apply, Prod.map_apply, TensorProduct.prodLeft_tmul,
    TensorProduct.prodRight_tmul]
  rfl


/-- The second and third tensor components off the active block. -/
abbrev OffTarget (F : Type*) [Field F] (η : Type*) [Fintype η] [DecidableEq η]
    (B : Type*) [Ring B] [Algebra F B] (e0 : η) :=
  (B ⊗[F] Vanish F η B e0) ×
    ((Vanish F η B e0 ⊗[F] B) × (Vanish F η B e0 ⊗[F] Vanish F η B e0))

/-- The active block projection of the split tensor square. -/
noncomputable def activeTensor (F : Type*) [Field F] (η : Type*) [Fintype η]
    [DecidableEq η] (B : Type*) [Ring B] [Algebra F B] (e0 : η) :
    (Row η B) ⊗[F] (Row η B) →ₗ[F] (B ⊗[F] B) :=
  (LinearMap.fst F (B ⊗[F] B) (B ⊗[F] Vanish F η B e0)).comp
    ((LinearMap.fst F
      ((B ⊗[F] B) × (B ⊗[F] Vanish F η B e0))
      ((Vanish F η B e0 ⊗[F] B) ×
        (Vanish F η B e0 ⊗[F] Vanish F η B e0))).comp
      (tensorSplitRow F η B e0).toLinearMap)

@[simp]
lemma activeTensor_apply (z : (Row η B) ⊗[F] (Row η B)) :
    activeTensor F η B e0 z =
      (tensorSplitRow F η B e0 z).1.1 := rfl

@[simp]
lemma activeTensor_tmul (x y : Row η B) :
    activeTensor F η B e0 (x ⊗ₜ[F] y) =
      (x e0) ⊗ₜ[F] (y e0) := by
  simp only [activeTensor_apply, tensorSplitRow_tmul]

/-- The sandwich bilinear map of the matrix unit `E_{e₀e₀}` is
`(x,y) ↦ x_{e₀} y_{e₀}`. -/
lemma sandwichBilin_single (x y : Row η B) :
    sandwichBilin (F := F) (Matrix.single e0 e0 (1 : B)) x y =
      x e0 * y e0 := by
  simp only [sandwichBilin_apply]
  rw [Finset.sum_eq_single e0]
  · rw [Finset.sum_eq_single e0]
    · simp only [Matrix.single_apply_same, mul_one]
    · intro k _ hk
      have h : ¬ (e0 = e0 ∧ e0 = k) := fun hc => hk hc.2.symm
      rw [Matrix.single_apply, if_neg h, mul_zero, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro j _ hj
    apply Finset.sum_eq_zero
    intro k _
    have h : ¬ (e0 = j ∧ e0 = k) := fun hc => hj hc.1.symm
    rw [Matrix.single_apply, if_neg h, mul_zero, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- The linearization of `F_{E_{e₀e₀}}` factors as the active-block projection
followed by the multiplication map of `B`. -/
lemma sandwichTensor_single_eq (z : (Row η B) ⊗[F] (Row η B)) :
    sandwichTensor (F := F) (Matrix.single e0 e0 (1 : B)) z =
      LinearMap.mul' F B (activeTensor F η B e0 z) := by
  induction z using TensorProduct.inductionOn with
  | tmul x y =>
      simp only [sandwichTensor_tmul, sandwichBilin_single, activeTensor_tmul]
      rfl
  | add z w ihz ihw =>
      simp only [map_add, ihz, ihw]

lemma mem_sandwichKernel_single_iff
    (z : (Row η B) ⊗[F] (Row η B)) :
    z ∈ sandwichKernel (F := F) (Matrix.single e0 e0 (1 : B)) ↔
      activeTensor F η B e0 z ∈
        LinearMap.ker (LinearMap.mul' F B) := by
  change sandwichTensor (F := F) (Matrix.single e0 e0 (1 : B)) z = 0 ↔
    LinearMap.mul' F B (activeTensor F η B e0 z) = 0
  rw [sandwichTensor_single_eq]


@[simp]
lemma splitRow_singleAt (b : B) :
    splitRow (F := F) (B := B) e0 (singleAt (F := F) (B := B) e0 b) = (b, 0) := by
  apply Prod.ext
  · show singleAt (F := F) (B := B) e0 b e0 = b
    simp only [singleAt, LinearMap.coe_mk, AddHom.coe_mk, Pi.single_eq_same]
  · apply Subtype.ext
    show singleAt (F := F) (B := B) e0 b -
      singleAt (F := F) (B := B) e0
        (singleAt (F := F) (B := B) e0 b e0) = 0
    simp only [singleAt, LinearMap.coe_mk, AddHom.coe_mk, Pi.single_eq_same,
      sub_self]

@[simp]
lemma splitRow_of_mem_vanish (u : Row η B) (hu : u e0 = 0) :
    splitRow (F := F) (B := B) e0 u =
      (0, ⟨u, by change u e0 = 0; exact hu⟩) := by
  apply Prod.ext
  · exact hu
  · apply Subtype.ext
    show u - singleAt (F := F) (B := B) e0 (u e0) = u
    rw [hu, map_zero, sub_zero]

@[simp]
lemma Vanish_apply_zero (u : Vanish F η B e0) :
    (u : Row η B) e0 = 0 := u.2

@[simp]
lemma singleAt_self (b : B) :
    singleAt (F := F) (B := B) e0 b e0 = b := by
  simp only [singleAt, LinearMap.coe_mk, AddHom.coe_mk, Pi.single_eq_same]

@[simp]
lemma splitRow_vanish (u : Vanish F η B e0) :
    splitRow (F := F) (B := B) e0 (u : Row η B) = (0, u) := by
  apply Prod.ext
  · exact u.2
  · apply Subtype.ext
    show u.1 - singleAt (F := F) (B := B) e0 (u.1 e0) = u.1
    have hu : u.1 e0 = 0 := u.2
    rw [hu, map_zero, sub_zero]

/-- Tensors whose first factor vanishes at `e0`. -/
noncomputable def leftVanishZ2 (F : Type*) [Field F] (η : Type*) [Fintype η]
    [DecidableEq η] (B : Type*) [Ring B] [Algebra F B] (e0 : η) :
    Submodule F ((Row η B) ⊗[F] (Row η B)) :=
  Submodule.span F {t | ∃ u y : Row η B, u ∈ Vanish F η B e0 ∧
    t = u ⊗ₜ[F] y}

/-- Tensors whose second factor vanishes at `e0`. -/
noncomputable def rightVanishZ2 (F : Type*) [Field F] (η : Type*) [Fintype η]
    [DecidableEq η] (B : Type*) [Ring B] [Algebra F B] (e0 : η) :
    Submodule F ((Row η B) ⊗[F] (Row η B)) :=
  Submodule.span F {t | ∃ x v : Row η B, v ∈ Vanish F η B e0 ∧
    t = x ⊗ₜ[F] v}

lemma leftVanishZ2_le_sandwichZ2 :
    leftVanishZ2 F η B e0 ≤
      sandwichZ2 (F := F) (Matrix.single e0 e0 (1 : B)) := by
  unfold leftVanishZ2
  rw [Submodule.span_le]
  rintro t ⟨u, y, hu, rfl⟩
  apply tmul_mem_sandwichZ2
  rw [sandwichBilin_single]
  have hu0 : u e0 = 0 := hu
  rw [hu0, zero_mul]

lemma rightVanishZ2_le_sandwichZ2 :
    rightVanishZ2 F η B e0 ≤
      sandwichZ2 (F := F) (Matrix.single e0 e0 (1 : B)) := by
  unfold rightVanishZ2
  rw [Submodule.span_le]
  rintro t ⟨x, v, hv, rfl⟩
  apply tmul_mem_sandwichZ2
  rw [sandwichBilin_single]
  have hv0 : v e0 = 0 := hv
  rw [hv0, mul_zero]

/-- The sum of the two vanish subspaces lies in `Z₂(F_{E_{e₀e₀}})`. -/
lemma sup_vanishZ2_le_sandwichZ2 :
    leftVanishZ2 F η B e0 ⊔ rightVanishZ2 F η B e0 ≤
      sandwichZ2 (F := F) (Matrix.single e0 e0 (1 : B)) :=
  sup_le (leftVanishZ2_le_sandwichZ2 (e0 := e0)) (rightVanishZ2_le_sandwichZ2 (e0 := e0))

/-- Linear embedding of the active block `B⊗B` into the split tensor square. -/
def activeEmbedding :
    (B ⊗[F] B) →ₗ[F]
      ((B ⊗[F] B) × (B ⊗[F] Vanish F η B e0)) ×
        ((Vanish F η B e0 ⊗[F] B) ×
          (Vanish F η B e0 ⊗[F] Vanish F η B e0)) where
  toFun a := ((a, 0), (0, 0))
  map_add' a b := by
    apply Prod.ext
    · apply Prod.ext <;> simp only [Prod.fst_add, Prod.snd_add, add_zero]
    · rfl
  map_smul' c a := by
    apply Prod.ext
    · apply Prod.ext <;>
        simp only [Prod.smul_fst, Prod.smul_snd, smul_zero, RingHom.id_apply]
    · rfl

@[simp]
lemma activeEmbedding_apply (a : B ⊗[F] B) :
    activeEmbedding (F := F) (η := η) (B := B) (e0 := e0) a =
      ((a, 0), (0, 0)) := rfl

/-- Linear embedding of the off-active blocks into the split tensor square. -/
def zeroActiveEmbedding :
    OffTarget F η B e0 →ₗ[F]
      ((B ⊗[F] B) × (B ⊗[F] Vanish F η B e0)) ×
        ((Vanish F η B e0 ⊗[F] B) ×
          (Vanish F η B e0 ⊗[F] Vanish F η B e0)) where
  toFun off := ((0, off.1), off.2)
  map_add' a b := by
    apply Prod.ext
    · apply Prod.ext <;> simp only [Prod.fst_add, Prod.snd_add, zero_add]
    · rfl
  map_smul' c a := by
    apply Prod.ext
    · apply Prod.ext <;>
        simp only [Prod.smul_fst, Prod.smul_snd, smul_zero, RingHom.id_apply]
    · rfl

@[simp]
lemma zeroActiveEmbedding_apply (off : OffTarget F η B e0) :
    zeroActiveEmbedding (F := F) (η := η) (B := B) (e0 := e0) off =
      ((0, off.1), off.2) := rfl

@[simp]
lemma tensorSplitRow_apply_full (z : (Row η B) ⊗[F] (Row η B)) :
    tensorSplitRow F η B e0 z =
      (((tensorSplitRow F η B e0 z).1.1, (tensorSplitRow F η B e0 z).1.2),
        ((tensorSplitRow F η B e0 z).2.1, (tensorSplitRow F η B e0 z).2.2)) := by
  rcases tensorSplitRow F η B e0 z with ⟨⟨a, b⟩, ⟨c, d⟩⟩
  rfl

/-- Lifting a pure tensor `b ⊗ u` with `u ∈ ker e0` from the off block. -/
lemma lift_BU_tmul_mem (b : B) (u : Vanish F η B e0) :
    (tensorSplitRow F η B e0).symm
      (((0 : B ⊗[F] B), b ⊗ₜ[F] u), (0, 0)) ∈
        leftVanishZ2 F η B e0 ⊔ rightVanishZ2 F η B e0 := by
  let x : Row η B := singleAt (F := F) (B := B) e0 b
  let y : Row η B := u.1
  have hmem : x ⊗ₜ[F] y ∈ rightVanishZ2 F η B e0 := by
    unfold rightVanishZ2
    apply Submodule.subset_span
    exact ⟨x, y, u.2, rfl⟩
  have hmem' : x ⊗ₜ[F] y ∈ leftVanishZ2 F η B e0 ⊔ rightVanishZ2 F η B e0 :=
    Submodule.mem_sup_right hmem
  have hrow : tensorSplitRow F η B e0 (x ⊗ₜ[F] y) =
      (((0 : B ⊗[F] B), b ⊗ₜ[F] u), (0, 0)) := by
    rw [tensorSplitRow_tmul]
    simp only [x, y, singleAt_self, splitRow_singleAt, splitRow_vanish,
      Vanish_apply_zero, TensorProduct.tmul_zero, TensorProduct.zero_tmul]
  rw [← hrow, LinearEquiv.symm_apply_apply]
  exact hmem'

/-- Lifting a pure tensor `u ⊗ b` with `u ∈ ker e0` from the off block. -/
lemma lift_UB_tmul_mem (u : Vanish F η B e0) (b : B) :
    (tensorSplitRow F η B e0).symm
      (((0 : B ⊗[F] B), 0), (u ⊗ₜ[F] b, 0)) ∈
        leftVanishZ2 F η B e0 ⊔ rightVanishZ2 F η B e0 := by
  let x : Row η B := u.1
  let y : Row η B := singleAt (F := F) (B := B) e0 b
  have hmem : x ⊗ₜ[F] y ∈ leftVanishZ2 F η B e0 := by
    unfold leftVanishZ2
    apply Submodule.subset_span
    exact ⟨x, y, u.2, rfl⟩
  have hmem' : x ⊗ₜ[F] y ∈ leftVanishZ2 F η B e0 ⊔ rightVanishZ2 F η B e0 :=
    Submodule.mem_sup_left hmem
  have hrow : tensorSplitRow F η B e0 (x ⊗ₜ[F] y) =
      (((0 : B ⊗[F] B), 0), (u ⊗ₜ[F] b, 0)) := by
    rw [tensorSplitRow_tmul]
    simp only [x, y, singleAt_self, splitRow_singleAt, splitRow_vanish,
      Vanish_apply_zero, TensorProduct.tmul_zero, TensorProduct.zero_tmul]
  rw [← hrow, LinearEquiv.symm_apply_apply]
  exact hmem'

/-- Lifting a pure tensor `u ⊗ v` with `u, v ∈ ker e0` from the off block. -/
lemma lift_UU_tmul_mem (u v : Vanish F η B e0) :
    (tensorSplitRow F η B e0).symm
      (((0 : B ⊗[F] B), 0), (0, u ⊗ₜ[F] v)) ∈
        leftVanishZ2 F η B e0 ⊔ rightVanishZ2 F η B e0 := by
  let x : Row η B := u.1
  let y : Row η B := v.1
  have hmem : x ⊗ₜ[F] y ∈ leftVanishZ2 F η B e0 := by
    unfold leftVanishZ2
    apply Submodule.subset_span
    exact ⟨x, y, u.2, rfl⟩
  have hmem' : x ⊗ₜ[F] y ∈ leftVanishZ2 F η B e0 ⊔ rightVanishZ2 F η B e0 :=
    Submodule.mem_sup_left hmem
  have hrow : tensorSplitRow F η B e0 (x ⊗ₜ[F] y) =
      (((0 : B ⊗[F] B), 0), (0, u ⊗ₜ[F] v)) := by
    rw [tensorSplitRow_tmul]
    simp only [x, y, singleAt_self, splitRow_singleAt, splitRow_vanish,
      Vanish_apply_zero, TensorProduct.tmul_zero, TensorProduct.zero_tmul]
  rw [← hrow, LinearEquiv.symm_apply_apply]
  exact hmem'


/-- The full split-tensor target type. -/
abbrev TensorSplitTarget (F : Type*) [Field F] (η : Type*) [Fintype η] [DecidableEq η]
    (B : Type*) [Ring B] [Algebra F B] (e0 : η) :=
  ((B ⊗[F] B) × (B ⊗[F] Vanish F η B e0)) ×
    ((Vanish F η B e0 ⊗[F] B) × (Vanish F η B e0 ⊗[F] Vanish F η B e0))

/-- Embedding of the `B⊗U` off block. -/
def embedBU :
    (B ⊗[F] Vanish F η B e0) →ₗ[F] TensorSplitTarget F η B e0 where
  toFun t := ((0, t), (0, 0))
  map_add' t s := by
    apply Prod.ext
    · apply Prod.ext <;> simp only [Prod.fst_add, Prod.snd_add, add_zero, zero_add]
    · rfl
  map_smul' c t := by
    apply Prod.ext
    · apply Prod.ext <;>
        simp only [Prod.smul_fst, Prod.smul_snd, smul_zero, RingHom.id_apply]
    · rfl

/-- Embedding of the `U⊗B` off block. -/
def embedUB :
    (Vanish F η B e0 ⊗[F] B) →ₗ[F] TensorSplitTarget F η B e0 where
  toFun t := ((0, 0), (t, 0))
  map_add' t s := by
    apply Prod.ext
    · rfl
    · apply Prod.ext <;> simp only [Prod.fst_add, Prod.snd_add, add_zero, zero_add]
  map_smul' c t := by
    apply Prod.ext
    · rfl
    · apply Prod.ext <;>
        simp only [Prod.smul_fst, Prod.smul_snd, smul_zero, RingHom.id_apply]

/-- Embedding of the `U⊗U` off block. -/
def embedUU :
    (Vanish F η B e0 ⊗[F] Vanish F η B e0) →ₗ[F] TensorSplitTarget F η B e0 where
  toFun t := ((0, 0), (0, t))
  map_add' t s := by
    apply Prod.ext
    · rfl
    · apply Prod.ext <;> simp only [Prod.fst_add, Prod.snd_add, add_zero, zero_add]
  map_smul' c t := by
    apply Prod.ext
    · rfl
    · apply Prod.ext <;>
        simp only [Prod.smul_fst, Prod.smul_snd, smul_zero, RingHom.id_apply]

/-- Lift of the `B⊗U` block into `V⊗V`. -/
noncomputable def liftBU :
    (B ⊗[F] Vanish F η B e0) →ₗ[F] (Row η B) ⊗[F] (Row η B) :=
  (tensorSplitRow F η B e0).symm.toLinearMap.comp
    (embedBU (F := F) (η := η) (B := B) (e0 := e0))

/-- Lift of the `U⊗B` block into `V⊗V`. -/
noncomputable def liftUB :
    (Vanish F η B e0 ⊗[F] B) →ₗ[F] (Row η B) ⊗[F] (Row η B) :=
  (tensorSplitRow F η B e0).symm.toLinearMap.comp
    (embedUB (F := F) (η := η) (B := B) (e0 := e0))

/-- Lift of the `U⊗U` block into `V⊗V`. -/
noncomputable def liftUU :
    (Vanish F η B e0 ⊗[F] Vanish F η B e0) →ₗ[F]
      (Row η B) ⊗[F] (Row η B) :=
  (tensorSplitRow F η B e0).symm.toLinearMap.comp
    (embedUU (F := F) (η := η) (B := B) (e0 := e0))

/-- Lift of the off-active blocks into `V⊗V`. -/
noncomputable def liftOff :
    OffTarget F η B e0 →ₗ[F] (Row η B) ⊗[F] (Row η B) :=
  (tensorSplitRow F η B e0).symm.toLinearMap.comp
    (zeroActiveEmbedding (F := F) (η := η) (B := B) (e0 := e0))

@[simp]
lemma liftBU_tmul_mem' (b : B) (u : Vanish F η B e0) :
    liftBU (F := F) (η := η) (B := B) (e0 := e0) (b ⊗ₜ[F] u) ∈
      leftVanishZ2 F η B e0 ⊔ rightVanishZ2 F η B e0 :=
  lift_BU_tmul_mem (F := F) (η := η) (B := B) (e0 := e0) b u

lemma liftBU_mem (t : B ⊗[F] Vanish F η B e0) :
    liftBU (F := F) (η := η) (B := B) (e0 := e0) t ∈
      leftVanishZ2 F η B e0 ⊔ rightVanishZ2 F η B e0 := by
  induction t using TensorProduct.inductionOn with
  | tmul b u => exact lift_BU_tmul_mem (F := F) (η := η) (B := B) (e0 := e0) b u
  | add t s iht ihs =>
      rw [map_add]
      exact Submodule.add_mem _ iht ihs

lemma liftUB_tmul_mem' (u : Vanish F η B e0) (b : B) :
    liftUB (F := F) (η := η) (B := B) (e0 := e0) (u ⊗ₜ[F] b) ∈
      leftVanishZ2 F η B e0 ⊔ rightVanishZ2 F η B e0 :=
  lift_UB_tmul_mem (F := F) (η := η) (B := B) (e0 := e0) u b

lemma liftUB_mem (t : Vanish F η B e0 ⊗[F] B) :
    liftUB (F := F) (η := η) (B := B) (e0 := e0) t ∈
      leftVanishZ2 F η B e0 ⊔ rightVanishZ2 F η B e0 := by
  induction t using TensorProduct.inductionOn with
  | tmul u b => exact lift_UB_tmul_mem (F := F) (η := η) (B := B) (e0 := e0) u b
  | add t s iht ihs =>
      rw [map_add]
      exact Submodule.add_mem _ iht ihs

lemma liftUU_tmul_mem' (u v : Vanish F η B e0) :
    liftUU (F := F) (η := η) (B := B) (e0 := e0) (u ⊗ₜ[F] v) ∈
      leftVanishZ2 F η B e0 ⊔ rightVanishZ2 F η B e0 :=
  lift_UU_tmul_mem (F := F) (η := η) (B := B) (e0 := e0) u v

lemma liftUU_mem (t : Vanish F η B e0 ⊗[F] Vanish F η B e0) :
    liftUU (F := F) (η := η) (B := B) (e0 := e0) t ∈
      leftVanishZ2 F η B e0 ⊔ rightVanishZ2 F η B e0 := by
  induction t using TensorProduct.inductionOn with
  | tmul u v => exact lift_UU_tmul_mem (F := F) (η := η) (B := B) (e0 := e0) u v
  | add t s iht ihs =>
      rw [map_add]
      exact Submodule.add_mem _ iht ihs

lemma liftOff_mem (off : OffTarget F η B e0) :
    liftOff (F := F) (η := η) (B := B) (e0 := e0) off ∈
      leftVanishZ2 F η B e0 ⊔ rightVanishZ2 F η B e0 := by
  rcases off with ⟨bu, ub, uu⟩
  have hdecomp : ((bu, ub, uu) : OffTarget F η B e0) =
      (bu, ((0 : Vanish F η B e0 ⊗[F] B), (0 : Vanish F η B e0 ⊗[F] Vanish F η B e0))) +
      ((0 : B ⊗[F] Vanish F η B e0), (ub, (0 : Vanish F η B e0 ⊗[F] Vanish F η B e0))) +
      ((0 : B ⊗[F] Vanish F η B e0), ((0 : Vanish F η B e0 ⊗[F] B), uu)) := by
    apply Prod.ext
    · simp only [Prod.fst_add, Prod.snd_add, add_zero, zero_add]
    · apply Prod.ext <;>
        simp only [Prod.fst_add, Prod.snd_add, add_zero, zero_add]
  rw [hdecomp]
  have h1 : liftOff (F := F) (η := η) (B := B) (e0 := e0)
      (bu, ((0 : Vanish F η B e0 ⊗[F] B),
        (0 : Vanish F η B e0 ⊗[F] Vanish F η B e0))) =
      liftBU (F := F) (η := η) (B := B) (e0 := e0) bu := rfl
  have h2 : liftOff (F := F) (η := η) (B := B) (e0 := e0)
      ((0 : B ⊗[F] Vanish F η B e0),
        (ub, (0 : Vanish F η B e0 ⊗[F] Vanish F η B e0))) =
      liftUB (F := F) (η := η) (B := B) (e0 := e0) ub := rfl
  have h3 : liftOff (F := F) (η := η) (B := B) (e0 := e0)
      ((0 : B ⊗[F] Vanish F η B e0),
        ((0 : Vanish F η B e0 ⊗[F] B), uu)) =
      liftUU (F := F) (η := η) (B := B) (e0 := e0) uu := rfl
  simp only [map_add, h1, h2, h3]
  exact Submodule.add_mem _
    (Submodule.add_mem _
      (liftBU_mem (F := F) (η := η) (B := B) (e0 := e0) bu)
      (liftUB_mem (F := F) (η := η) (B := B) (e0 := e0) ub))
    (liftUU_mem (F := F) (η := η) (B := B) (e0 := e0) uu)


/-- Lift of the active block `B⊗B` into `V⊗V`. -/
noncomputable def activeLift :
    (B ⊗[F] B) →ₗ[F] (Row η B) ⊗[F] (Row η B) :=
  (tensorSplitRow F η B e0).symm.toLinearMap.comp
    (activeEmbedding (F := F) (η := η) (B := B) (e0 := e0))

lemma activeLift_tmul_mem {b c : B} (hbc : b * c = 0) :
    activeLift (F := F) (η := η) (B := B) (e0 := e0) (b ⊗ₜ[F] c) ∈
      sandwichZ2 (F := F) (Matrix.single e0 e0 (1 : B)) := by
  let x : Row η B := singleAt (F := F) (B := B) e0 b
  let y : Row η B := singleAt (F := F) (B := B) e0 c
  have hzero : sandwichBilin (F := F) (Matrix.single e0 e0 (1 : B)) x y = 0 := by
    rw [sandwichBilin_single]
    simp only [x, y, singleAt_self]
    exact hbc
  have hmem : x ⊗ₜ[F] y ∈ sandwichZ2 (F := F) (Matrix.single e0 e0 (1 : B)) :=
    tmul_mem_sandwichZ2 hzero
  have hrow : tensorSplitRow F η B e0 (x ⊗ₜ[F] y) =
      activeEmbedding (F := F) (η := η) (B := B) (e0 := e0) (b ⊗ₜ[F] c) := by
    rw [tensorSplitRow_tmul]
    simp only [x, y, singleAt_self, splitRow_singleAt,
      TensorProduct.tmul_zero, TensorProduct.zero_tmul]
    rfl
  have hl : activeLift (F := F) (η := η) (B := B) (e0 := e0) (b ⊗ₜ[F] c) =
      (tensorSplitRow F η B e0).symm
        (activeEmbedding (F := F) (η := η) (B := B) (e0 := e0) (b ⊗ₜ[F] c)) := rfl
  rw [hl, ← hrow, LinearEquiv.symm_apply_apply]
  exact hmem

lemma activeLift_mem {t : B ⊗[F] B}
    (ht : t ∈ Z2Algebra (K := F) (A := B)) :
    activeLift (F := F) (η := η) (B := B) (e0 := e0) t ∈
      sandwichZ2 (F := F) (Matrix.single e0 e0 (1 : B)) := by
  rw [Z2Algebra_eq_span] at ht
  refine Submodule.span_induction
    (p := fun x _ => activeLift (F := F) (η := η) (B := B) (e0 := e0) x ∈
      sandwichZ2 (F := F) (Matrix.single e0 e0 (1 : B)))
    ?_ ?_ ?_ ?_ ht
  · intro x hx
    rcases hx with ⟨b, c, hbc, rfl⟩
    exact activeLift_tmul_mem (F := F) (η := η) (B := B) (e0 := e0) hbc
  · simp only [map_zero]
    exact Submodule.zero_mem _
  · intro x y hx hy ihx ihy
    rw [map_add]
    exact Submodule.add_mem _ ihx ihy
  · intro a x hx ihx
    rw [map_smul]
    exact Submodule.smul_mem _ a ihx

/-- Forward direction: `Z₂(F_{E_{e₀e₀}})` maps into `Z₂(B)` on the active
block. -/
lemma sandwichZ2_single_active_mem {z : (Row η B) ⊗[F] (Row η B)}
    (hz : z ∈ sandwichZ2 (F := F) (Matrix.single e0 e0 (1 : B))) :
    activeTensor F η B e0 z ∈ Z2Algebra (K := F) (A := B) := by
  change z ∈ Submodule.span F
    {t | ∃ x y : Row η B,
      sandwichBilin (F := F) (Matrix.single e0 e0 (1 : B)) x y = 0 ∧
        t = x ⊗ₜ[F] y} at hz
  rw [Z2Algebra_eq_span]
  refine Submodule.span_induction
    (p := fun x _ => activeTensor F η B e0 x ∈
      Submodule.span F {t : B ⊗[F] B | ∃ a b : B, a * b = 0 ∧ t = a ⊗ₜ[F] b})
    ?_ ?_ ?_ ?_ hz
  · intro t ht
    rcases ht with ⟨x, y, hxy, rfl⟩
    simp only [activeTensor_tmul]
    apply Submodule.subset_span
    refine ⟨x e0, y e0, ?_, rfl⟩
    rw [← sandwichBilin_single (F := F) (B := B) (e0 := e0) x y]
    exact hxy
  · simp only [map_zero]
    exact Submodule.zero_mem _
  · intro x y hx hy ihx ihy
    simp only [map_add]
    exact Submodule.add_mem _ ihx ihy
  · intro c x hx ihx
    simp only [map_smul]
    exact Submodule.smul_mem _ c ihx

/-- Backward direction: if the active block of `z` lies in `Z₂(B)`, then
`z` lies in `Z₂(F_{E_{e₀e₀}})`. -/
lemma active_mem_sandwichZ2_single {z : (Row η B) ⊗[F] (Row η B)}
    (hz : activeTensor F η B e0 z ∈ Z2Algebra (K := F) (A := B)) :
    z ∈ sandwichZ2 (F := F) (Matrix.single e0 e0 (1 : B)) := by
  let e := tensorSplitRow F η B e0
  let off : OffTarget F η B e0 :=
    ((e z).1.2, ((e z).2.1, (e z).2.2))
  have hsum : activeEmbedding (F := F) (η := η) (B := B) (e0 := e0)
      (activeTensor F η B e0 z) +
      zeroActiveEmbedding (F := F) (η := η) (B := B) (e0 := e0) off = e z := by
    rcases h : e z with ⟨⟨a, b⟩, ⟨c, d⟩⟩
    have hoff : off = (b, (c, d)) := by
      simp only [off, h]
    have ha : activeTensor F η B e0 z = a := by
      rw [activeTensor_apply, h]
    rw [ha, hoff]
    simp only [activeEmbedding_apply, zeroActiveEmbedding_apply]
    apply Prod.ext
    · apply Prod.ext <;>
        simp only [Prod.fst_add, Prod.snd_add, add_zero, zero_add]
    · apply Prod.ext <;>
        simp only [Prod.fst_add, Prod.snd_add, add_zero, zero_add]
  have hzdecomp : z = activeLift (F := F) (η := η) (B := B) (e0 := e0)
      (activeTensor F η B e0 z) +
      liftOff (F := F) (η := η) (B := B) (e0 := e0) off := by
    calc
      z = e.symm (e z) := (LinearEquiv.symm_apply_apply e z).symm
      _ = e.symm (activeEmbedding (F := F) (η := η) (B := B) (e0 := e0)
            (activeTensor F η B e0 z) +
            zeroActiveEmbedding (F := F) (η := η) (B := B) (e0 := e0) off) :=
            congrArg e.symm hsum.symm
      _ = activeLift (F := F) (η := η) (B := B) (e0 := e0)
            (activeTensor F η B e0 z) +
          liftOff (F := F) (η := η) (B := B) (e0 := e0) off := by
            rw [map_add]
            rfl
  rw [hzdecomp]
  exact Submodule.add_mem _
    (activeLift_mem (F := F) (η := η) (B := B) (e0 := e0) hz)
    (sup_vanishZ2_le_sandwichZ2 (F := F) (η := η) (B := B) (e0 := e0)
      (liftOff_mem (F := F) (η := η) (B := B) (e0 := e0) off))

/-- Membership criterion for `Z₂(F_{E_{e₀e₀}})`. -/
theorem mem_sandwichZ2_single_iff (z : (Row η B) ⊗[F] (Row η B)) :
    z ∈ sandwichZ2 (F := F) (Matrix.single e0 e0 (1 : B)) ↔
      activeTensor F η B e0 z ∈ Z2Algebra (K := F) (A := B) :=
  ⟨sandwichZ2_single_active_mem (F := F) (η := η) (B := B) (e0 := e0),
    active_mem_sandwichZ2_single (F := F) (η := η) (B := B) (e0 := e0)⟩


/-- Generic equivalence: a submodule cut out by the active-block condition is
the product of the corresponding submodule of `B⊗B` with the off blocks. -/
noncomputable def preimageActiveEquiv
    (S : Submodule F ((Row η B) ⊗[F] (Row η B)))
    (T : Submodule F (B ⊗[F] B))
    (hST : ∀ z, z ∈ S ↔ activeTensor F η B e0 z ∈ T) :
    S ≃ₗ[F] T × OffTarget F η B e0 := by
  let e := tensorSplitRow F η B e0
  let toFun : S → T × OffTarget F η B e0 := fun z =>
    (⟨activeTensor F η B e0 z.1, (hST z.1).mp z.2⟩,
      ((e z.1).1.2, ((e z.1).2.1, (e z.1).2.2)))
  have hmk : ∀ p : T × OffTarget F η B e0,
      e.symm ((((p.1 : B ⊗[F] B), p.2.1), p.2.2)) ∈ S := by
    intro p
    apply (hST _).mpr
    have h := LinearEquiv.apply_symm_apply e
      ((((p.1 : B ⊗[F] B), p.2.1), p.2.2))
    have hact : activeTensor F η B e0
        (e.symm ((((p.1 : B ⊗[F] B), p.2.1), p.2.2))) =
          (p.1 : B ⊗[F] B) := by
      rw [activeTensor_apply, h]
    rw [hact]
    exact p.1.2
  let invFun : T × OffTarget F η B e0 → S := fun p =>
    ⟨e.symm ((((p.1 : B ⊗[F] B), p.2.1), p.2.2)), hmk p⟩
  refine
    { toFun := toFun
      invFun := invFun
      map_add' := ?_
      map_smul' := ?_
      left_inv := ?_
      right_inv := ?_ }
  · intro z w
    change toFun (z + w) = toFun z + toFun w
    apply Prod.ext
    · apply Subtype.ext
      change activeTensor F η B e0 (z.1 + w.1) =
        activeTensor F η B e0 z.1 + activeTensor F η B e0 w.1
      rw [map_add]
    · apply Prod.ext
      · change (e (z.1 + w.1)).1.2 = (e z.1).1.2 + (e w.1).1.2
        rw [map_add]
        rfl
      · apply Prod.ext
        · change (e (z.1 + w.1)).2.1 = (e z.1).2.1 + (e w.1).2.1
          rw [map_add]
          rfl
        · change (e (z.1 + w.1)).2.2 = (e z.1).2.2 + (e w.1).2.2
          rw [map_add]
          rfl
  · intro c z
    change toFun (c • z) = c • toFun z
    apply Prod.ext
    · apply Subtype.ext
      change activeTensor F η B e0 (c • z.1) =
        c • activeTensor F η B e0 z.1
      rw [map_smul]
    · apply Prod.ext
      · change (e (c • z.1)).1.2 = c • (e z.1).1.2
        rw [map_smul]
        rfl
      · apply Prod.ext
        · change (e (c • z.1)).2.1 = c • (e z.1).2.1
          rw [map_smul]
          rfl
        · change (e (c • z.1)).2.2 = c • (e z.1).2.2
          rw [map_smul]
          rfl
  · intro z
    apply Subtype.ext
    change e.symm ((((activeTensor F η B e0 z.1), (e z.1).1.2),
      ((e z.1).2.1, (e z.1).2.2))) = z.1
    rcases h : e z.1 with ⟨⟨a, b⟩, ⟨c, d⟩⟩
    have ha : activeTensor F η B e0 z.1 = a := by
      rw [activeTensor_apply, h]
    rw [ha]
    change e.symm ((a, b), (c, d)) = z.1
    rw [← h, LinearEquiv.symm_apply_apply]
  · intro p
    change toFun (invFun p) = p
    rcases p with ⟨t, bu, ub, uu⟩
    apply Prod.ext
    · apply Subtype.ext
      change activeTensor F η B e0
        (e.symm ((((t : B ⊗[F] B), bu), (ub, uu)))) = (t : B ⊗[F] B)
      rw [activeTensor_apply, LinearEquiv.apply_symm_apply]
    · apply Prod.ext
      · change (e (e.symm ((((t : B ⊗[F] B), bu), (ub, uu))))).1.2 = bu
        rw [LinearEquiv.apply_symm_apply]
      · apply Prod.ext
        · change (e (e.symm ((((t : B ⊗[F] B), bu), (ub, uu))))).2.1 = ub
          rw [LinearEquiv.apply_symm_apply]
        · change (e (e.symm ((((t : B ⊗[F] B), bu), (ub, uu))))).2.2 = uu
          rw [LinearEquiv.apply_symm_apply]

/-- The kernel of `\widetilde F_{E_{e₀e₀}}` is `ker μ_B × off blocks`. -/
noncomputable def kernelSingleEquiv :
    sandwichKernel (F := F) (Matrix.single e0 e0 (1 : B)) ≃ₗ[F]
      (LinearMap.ker (LinearMap.mul' F B)) × OffTarget F η B e0 :=
  preimageActiveEquiv (F := F) (η := η) (B := B) (e0 := e0)
    (sandwichKernel (F := F) (Matrix.single e0 e0 (1 : B)))
    (LinearMap.ker (LinearMap.mul' F B))
    (fun z => mem_sandwichKernel_single_iff (F := F) (η := η) (B := B) (e0 := e0) z)

/-- The zero-product space `Z₂(F_{E_{e₀e₀}})` is `Z₂(B) × off blocks`. -/
noncomputable def z2SingleEquiv :
    sandwichZ2 (F := F) (Matrix.single e0 e0 (1 : B)) ≃ₗ[F]
      (Z2Algebra (K := F) (A := B)) × OffTarget F η B e0 :=
  preimageActiveEquiv (F := F) (η := η) (B := B) (e0 := e0)
    (sandwichZ2 (F := F) (Matrix.single e0 e0 (1 : B)))
    (Z2Algebra (K := F) (A := B))
    (fun z => mem_sandwichZ2_single_iff (F := F) (η := η) (B := B) (e0 := e0) z)

/-- The defect of the matrix-unit sandwich map equals the defect of the
multiplication map of the coefficient algebra. -/
theorem sandwichDefect_single [Module.Finite F B] :
    sandwichDefect (F := F) (Matrix.single e0 e0 (1 : B)) =
      Module.finrank F (LinearMap.ker (LinearMap.mul' F B)) -
        Module.finrank F (Z2Algebra (K := F) (A := B)) := by
  haveI hfreeKer : Module.Free F (LinearMap.ker (LinearMap.mul' F B)) :=
    Module.Free.of_divisionRing F (LinearMap.ker (LinearMap.mul' F B))
  haveI hfreeZ2 : Module.Free F (Z2Algebra (K := F) (A := B)) :=
    Module.Free.of_divisionRing F (Z2Algebra (K := F) (A := B))
  haveI hfreeOff : Module.Free F (OffTarget F η B e0) :=
    Module.Free.of_divisionRing F (OffTarget F η B e0)
  unfold sandwichDefect
  rw [LinearEquiv.finrank_eq (kernelSingleEquiv (F := F) (η := η) (B := B) (e0 := e0)),
    LinearEquiv.finrank_eq (z2SingleEquiv (F := F) (η := η) (B := B) (e0 := e0))]
  have hk : Module.finrank F ((LinearMap.ker (LinearMap.mul' F B)) ×
      OffTarget F η B e0) =
      Module.finrank F (LinearMap.ker (LinearMap.mul' F B)) +
        Module.finrank F (OffTarget F η B e0) := Module.finrank_prod
  have hz : Module.finrank F ((Z2Algebra (K := F) (A := B)) ×
      OffTarget F η B e0) =
      Module.finrank F (Z2Algebra (K := F) (A := B)) +
        Module.finrank F (OffTarget F η B e0) := Module.finrank_prod
  rw [hk, hz]
  exact Nat.add_sub_add_right _ _ _

/-- Finrank of the row-vector space. -/
lemma finrank_row [Module.Finite F B] :
    Module.finrank F (Row η B) = Fintype.card η * Module.finrank F B := by
  rw [Module.finrank_pi_fintype]
  rw [Finset.sum_const, Finset.card_univ]
  exact nsmul_eq_mul _ _

/-- Finrank of the tensor square of the row-vector space. -/
lemma finrank_row_tensor [Module.Finite F B] :
    Module.finrank F ((Row η B) ⊗[F] (Row η B)) =
      (Fintype.card η * Module.finrank F B) *
        (Fintype.card η * Module.finrank F B) := by
  rw [Module.finrank_tensorProduct, finrank_row]

lemma sandwichTensor_single_surjective :
    Function.Surjective (sandwichTensor (F := F)
      (Matrix.single e0 e0 (1 : B))) := by
  intro b
  refine ⟨Pi.single e0 (1 : B) ⊗ₜ[F] Pi.single e0 b, ?_⟩
  rw [sandwichTensor_tmul, sandwichBilin_single]
  simp only [Pi.single_eq_same, one_mul]

/-- Exact dimension of the kernel of `\widetilde F_{E_{e₀e₀}}`. -/
theorem finrank_sandwichKernel_single [Module.Finite F B] :
    Module.finrank F (sandwichKernel (F := F)
      (Matrix.single e0 e0 (1 : B))) =
      Fintype.card η * Module.finrank F B *
        (Fintype.card η * Module.finrank F B) - Module.finrank F B := by
  have hrank := LinearMap.finrank_range_add_finrank_ker
    (sandwichTensor (F := F) (Matrix.single e0 e0 (1 : B)))
  have hrange : LinearMap.range (sandwichTensor (F := F)
      (Matrix.single e0 e0 (1 : B))) = ⊤ :=
    LinearMap.range_eq_top.mpr (sandwichTensor_single_surjective (F := F) (η := η) (B := B) (e0 := e0))
  rw [hrange, finrank_top, finrank_row_tensor] at hrank
  exact Nat.eq_sub_of_add_eq' hrank

lemma finrank_sandwichZ2_single [Module.Finite F B] (e0 : η) :
    Module.finrank F (sandwichZ2 (F := F)
      (Matrix.single e0 e0 (1 : B))) =
      Module.finrank F (sandwichKernel (F := F)
        (Matrix.single e0 e0 (1 : B))) -
      sandwichDefect (F := F) (Matrix.single e0 e0 (1 : B)) := by
  unfold sandwichDefect
  have hle : Module.finrank F (sandwichZ2 (F := F)
      (Matrix.single e0 e0 (1 : B))) ≤
      Module.finrank F (sandwichKernel (F := F)
        (Matrix.single e0 e0 (1 : B))) :=
    Submodule.finrank_mono (sandwichZ2_le_kernel (F := F)
      (Matrix.single e0 e0 (1 : B)))
  exact (Nat.sub_sub_self hle).symm

end MatrixUnitSandwich


/-! ## The single-entry Munn algebra `M(A, E_{e₀e₀})` and non-zpd transfer -/

section MunnSingle

variable {F : Type*} [Field F]
variable {η : Type*} [Fintype η] [DecidableEq η]
variable {A : Type*} [Ring A] [Algebra F A]

/-- The matrix unit `E_{e₀e₀}(1)` over `A`. -/
def matUnitOne (A : Type*) [Ring A] (e0 : η) : Matrix η η A :=
  Matrix.single e0 e0 (1 : A)

/-- Extraction of the `(e₀,e₀)` entry of an element of the Munn algebra
`M(A, E_{e₀e₀})`. -/
def munnEntry (e0 : η) :
    Munn F η A (matUnitOne A e0) →ₗ[F] A where
  toFun X := X.mat e0 e0
  map_add' X Y := rfl
  map_smul' c X := rfl

/-- Embedding of `A` into `M(A, E_{e₀e₀})` as matrices supported at `(e₀,e₀)`. -/
def munnEmbed (e0 : η) : A →ₗ[F] Munn F η A (matUnitOne A e0) where
  toFun a := ⟨Matrix.single e0 e0 a⟩
  map_add' a b := by
    apply Munn.ext
    simp only [Munn.add_mat, Matrix.single_add]
  map_smul' c a := by
    apply Munn.ext
    simp only [Munn.smul_mat, Matrix.smul_single, smul_eq_mul, RingHom.id_apply]

@[simp]
lemma munnEntry_apply (e0 : η) (X : Munn F η A (matUnitOne A e0)) :
    munnEntry (F := F) (A := A) e0 X = X.mat e0 e0 := rfl

@[simp]
lemma munnEmbed_apply (e0 : η) (a : A) :
    (munnEmbed (F := F) (A := A) e0 a).mat = Matrix.single e0 e0 a := rfl

lemma munnEntry_embed (e0 : η) (a : A) :
    munnEntry (F := F) (A := A) e0 (munnEmbed (F := F) (A := A) e0 a) = a := by
  simp only [munnEntry_apply, munnEmbed_apply, Matrix.single_apply_same]

/-- The `(e₀,e₀)` entry of `M * E_{e₀e₀}(1) * N` factors. -/
lemma mul_matUnitOne_mul_entry (M N : Matrix η η A) (e0 : η) :
    (M * matUnitOne A e0 * N) e0 e0 = M e0 e0 * N e0 e0 := by
  change (M * Matrix.single e0 e0 (1 : A) * N) e0 e0 = M e0 e0 * N e0 e0
  rw [Matrix.mul_apply]
  rw [Finset.sum_eq_single e0]
  · rw [Matrix.mul_single_apply_same]
    simp only [mul_one]
  · intro j _ hj
    rw [Matrix.mul_single_apply_of_ne (1 : A) e0 e0 e0 j hj]
    simp only [zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma munnEntry_mul (e0 : η)
    (X Y : Munn F η A (matUnitOne A e0)) :
    munnEntry (F := F) (A := A) e0 (X * Y) =
      munnEntry (F := F) (A := A) e0 X * munnEntry (F := F) (A := A) e0 Y := by
  change (X.mat * matUnitOne A e0 * Y.mat) e0 e0 =
    X.mat e0 e0 * Y.mat e0 e0
  exact mul_matUnitOne_mul_entry X.mat Y.mat e0

lemma munnEmbed_mul (e0 : η) (a b : A) :
    munnEmbed (F := F) (A := A) e0 (a * b) =
      munnEmbed (F := F) (A := A) e0 a * munnEmbed (F := F) (A := A) e0 b := by
  apply Munn.ext
  change Matrix.single e0 e0 (a * b) =
    Matrix.single e0 e0 a * Matrix.single e0 e0 (1 : A) * Matrix.single e0 e0 b
  rw [Matrix.single_mul_single_same, Matrix.single_mul_single_same]
  simp only [mul_one]

/-- If `M(A, E_{e₀e₀})` is zpd, then `A` is zpd. -/
theorem isZPDAlgebra_of_munn_single
    (e0 : η)
    (hX : IsZPDAlgebra (K := F) (A := Munn F η A (matUnitOne A e0))) :
    IsZPDAlgebra (K := F) (A := A) := by
  intro φA hφA
  let φX : Munn F η A (matUnitOne A e0) →ₗ[F]
      Munn F η A (matUnitOne A e0) →ₗ[F] F :=
    LinearMap.mk₂ F
      (fun X Y => φA (munnEntry (F := F) (A := A) e0 X)
        (munnEntry (F := F) (A := A) e0 Y))
      (by
        intro X1 X2 Y
        simp only [map_add, LinearMap.add_apply])
      (by
        intro c X Y
        simp only [map_smul, LinearMap.smul_apply, smul_eq_mul])
      (by
        intro X Y1 Y2
        simp only [map_add, LinearMap.add_apply])
      (by
        intro c X Y
        simp only [map_smul, LinearMap.smul_apply, smul_eq_mul])
  have hzero : ∀ X Y : Munn F η A (matUnitOne A e0), X * Y = 0 → φX X Y = 0 := by
    intro X Y hXY
    change φA (munnEntry (F := F) (A := A) e0 X)
      (munnEntry (F := F) (A := A) e0 Y) = 0
    apply hφA
    have hmulzero : munnEntry (F := F) (A := A) e0 X *
        munnEntry (F := F) (A := A) e0 Y = 0 := by
      rw [← munnEntry_mul (F := F) (A := A) e0 X Y, hXY]
      exact map_zero _
    exact hmulzero
  obtain ⟨τX, hτX⟩ := hX φX hzero
  let τA : A →ₗ[F] F :=
    τX.comp (munnEmbed (F := F) (A := A) e0)
  have hmain : ∀ a b : A, φA a b = τA (mulBilin (K := F) (A := A) a b) := by
    intro a b
    have h := hτX (munnEmbed (F := F) (A := A) e0 a)
      (munnEmbed (F := F) (A := A) e0 b)
    have h1 : φX (munnEmbed (F := F) (A := A) e0 a)
        (munnEmbed (F := F) (A := A) e0 b) = φA a b := by
      change φA (munnEntry (F := F) (A := A) e0
          (munnEmbed (F := F) (A := A) e0 a))
        (munnEntry (F := F) (A := A) e0
          (munnEmbed (F := F) (A := A) e0 b)) = φA a b
      rw [munnEntry_embed, munnEntry_embed]
    have h2 : munnEmbed (F := F) (A := A) e0 a *
        munnEmbed (F := F) (A := A) e0 b =
        munnEmbed (F := F) (A := A) e0 (a * b) :=
      (munnEmbed_mul (F := F) (A := A) e0 a b).symm
    change φX (munnEmbed (F := F) (A := A) e0 a)
        (munnEmbed (F := F) (A := A) e0 b) =
      τX (munnEmbed (F := F) (A := A) e0 a *
        munnEmbed (F := F) (A := A) e0 b) at h
    rw [h1, h2] at h
    change φA a b = τX (munnEmbed (F := F) (A := A) e0 (a * b))
    exact h
  exact ⟨τA, hmain⟩

/-- Transfer of zpd along an invertible multiplicative linear map. -/
theorem isZPDAlgebra_of_mulEquiv {X Y : Type*}
    [NonUnitalNonAssocRing X] [Module F X] [IsScalarTower F X X]
    [SMulCommClass F X X]
    [NonUnitalNonAssocRing Y] [Module F Y] [IsScalarTower F Y Y]
    [SMulCommClass F Y Y]
    (e : X ≃ₗ[F] Y) (hmul : ∀ x y : X, e (x * y) = e x * e y)
    (hX : IsZPDAlgebra (K := F) (A := X)) : IsZPDAlgebra (K := F) (A := Y) := by
  intro φY hφY
  have hmul_symm : ∀ y z : Y, e.symm (y * z) = e.symm y * e.symm z := by
    intro y z
    apply e.injective
    rw [hmul, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply,
      LinearEquiv.apply_symm_apply]
  let φX : X →ₗ[F] X →ₗ[F] F :=
    LinearMap.mk₂ F (fun x y => φY (e x) (e y))
      (by intro x1 x2 y; simp only [map_add, LinearMap.add_apply])
      (by intro c x y; simp only [map_smul, LinearMap.smul_apply, smul_eq_mul])
      (by intro x y1 y2; simp only [map_add, LinearMap.add_apply])
      (by intro c x y; simp only [map_smul, LinearMap.smul_apply, smul_eq_mul])
  have hzero : ∀ x y : X, x * y = 0 → φX x y = 0 := by
    intro x y hxy
    change φY (e x) (e y) = 0
    apply hφY
    have hmulzero : e x * e y = 0 := by
      rw [← hmul x y, hxy]
      exact map_zero _
    exact hmulzero
  obtain ⟨τX, hτX⟩ := hX φX hzero
  refine ⟨τX.comp e.symm.toLinearMap, ?_⟩
  intro y z
  have h := hτX (e.symm y) (e.symm z)
  change φX (e.symm y) (e.symm z) = τX (e.symm y * e.symm z) at h
  have h1 : φX (e.symm y) (e.symm z) = φY y z := by
    change φY (e (e.symm y)) (e (e.symm z)) = φY y z
    rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  rw [h1, ← hmul_symm y z] at h
  exact h

theorem munn_single_not_isZPD (e0 : η)
    (hA : ¬ IsZPDAlgebra (K := F) (A := A)) :
    ¬ IsZPDAlgebra (K := F) (A := Munn F η A (matUnitOne A e0)) := fun hX =>
  hA (isZPDAlgebra_of_munn_single (F := F) (A := A) e0 hX)

end MunnSingle


/-! ## The non-zpd counterexample from a non-zpd coefficient algebra -/

section NonZPDCounterexample

variable {F : Type*} [Field F]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {κ : Type*} [Fintype κ] [DecidableEq κ]
variable {A : Type*} [Ring A] [Algebra F A]

/-- The corner matrix unit `p = E_{a₀a₀}^{(r)} ∈ M_r(A)`. -/
def pBlock (a0 : κ) : Matrix κ κ A :=
  Matrix.single a0 a0 (1 : A)

/-- The sandwich matrix `P = p E_{i₀i₀}^{(n)} ∈ M_n(M_r(A))`. -/
def PBlock (i0 : ι) (a0 : κ) : Matrix ι ι (Matrix κ κ A) :=
  Matrix.single i0 i0 (pBlock a0)

lemma blockP_PBlock (i0 : ι) (a0 : κ) :
    blockP (PBlock i0 a0) =
      Matrix.single (i0, a0) (i0, a0) (1 : A) := by
  apply Matrix.ext
  rintro ⟨i, a⟩ ⟨j, b⟩
  change (Matrix.single i0 i0 (Matrix.single a0 a0 (1 : A)) i j) a b =
    Matrix.single (i0, a0) (i0, a0) (1 : A) (i, a) (j, b)
  rw [Matrix.single_apply, Matrix.single_apply]
  by_cases h : i0 = i ∧ i0 = j
  · rw [if_pos h, Matrix.single_apply]
    by_cases h2 : a0 = a ∧ a0 = b
    · have hpair : (i0, a0) = (i, a) ∧ (i0, a0) = (j, b) :=
        ⟨Prod.ext h.1 h2.1, Prod.ext h.2 h2.2⟩
      rw [if_pos h2, if_pos hpair]
    · have hpair : ¬ ((i0, a0) = (i, a) ∧ (i0, a0) = (j, b)) := by
        intro hp
        exact h2 ⟨congrArg Prod.snd hp.1, congrArg Prod.snd hp.2⟩
      rw [if_neg h2, if_neg hpair]
  · have hpair : ¬ ((i0, a0) = (i, a) ∧ (i0, a0) = (j, b)) := by
      intro hp
      exact h ⟨congrArg Prod.fst hp.1, congrArg Prod.fst hp.2⟩
    rw [if_neg h, if_neg hpair, Matrix.zero_apply]

theorem munn_counterexample_not_isZPD
    (hA : ¬ IsZPDAlgebra (K := F) (A := A)) (i0 : ι) (a0 : κ) :
    ¬ IsZPDAlgebra (K := F) (A := Munn F ι (Matrix κ κ A)
      (PBlock i0 a0)) := by
  intro hBig
  have hSmall : IsZPDAlgebra (K := F) (A := Munn F (ι × κ) A
      (blockP (PBlock i0 a0))) :=
    isZPDAlgebra_of_mulEquiv (F := F)
      (munnBlockLinearEquiv (F := F) (ι := ι) (κ := κ) (A := A)
        (PBlock i0 a0))
      (munnBlockLinearEquiv_mul (F := F) (ι := ι) (κ := κ) (A := A)
        (PBlock i0 a0)) hBig
  rw [blockP_PBlock i0 a0] at hSmall
  exact munn_single_not_isZPD (F := F) (A := A) (i0, a0) hA hSmall

theorem sandwichDefect_PBlock [Module.Finite F A] (i0 : ι) (a0 : κ) :
    sandwichDefect (F := F) (B := Matrix κ κ A)
        (PBlock i0 a0) =
      (Fintype.card κ * Fintype.card κ) *
        (Module.finrank F (LinearMap.ker (LinearMap.mul' F A)) -
          Module.finrank F (Z2Algebra (K := F) (A := A))) := by
  rw [sandwichDefect_amplification (F := F) (ι := ι) (κ := κ) (A := A)
    (PBlock i0 a0)]
  congr 1
  rw [blockP_PBlock i0 a0]
  exact sandwichDefect_single (F := F) (η := ι × κ) (B := A) (e0 := (i0, a0))

/-- Theorem `thm:non-zpd-counterexample`. -/
theorem paper_thm_non_zpd_counterexample [Module.Finite F A]
    (hA : ¬ IsZPDAlgebra (K := F) (A := A))
    (hκ : 2 ≤ Fintype.card κ) (i0 : ι) (a0 : κ) :
    IsZPDAlgebra (K := F) (A := Matrix κ κ A) ∧
    (¬ IsZPDAlgebra (K := F) (A := Munn F ι (Matrix κ κ A)
      (PBlock i0 a0))) ∧
    sandwichDefect (F := F) (B := Matrix κ κ A)
        (PBlock i0 a0) =
      (Fintype.card κ * Fintype.card κ) *
        (Module.finrank F (LinearMap.ker (LinearMap.mul' F A)) -
          Module.finrank F (Z2Algebra (K := F) (A := A))) :=
  ⟨matrix_isZPDAlgebra (F := F) (κ := κ) (A := A) hκ,
    munn_counterexample_not_isZPD hA i0 a0,
    sandwichDefect_PBlock i0 a0⟩

end NonZPDCounterexample


/-! ## Tensor-square decomposition of a Munn algebra -/

section MunnTensorScaling

variable {F : Type*} [Field F]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {B : Type*} [Ring B] [Algebra F B]

/-- Generic tensor-square decomposition `(κ→W) ⊗ (κ→W) ≃ κ→κ→(W⊗W)`. -/
noncomputable def tensorPiMatrixEquiv (F : Type*) [Field F] (κ : Type*)
    [Fintype κ] [DecidableEq κ] (W : Type*) [AddCommGroup W] [Module F W] :
    (κ → W) ⊗[F] (κ → W) ≃ₗ[F] (κ → κ → W ⊗[F] W) :=
  (TensorProduct.piLeft F (κ → W) (fun _ : κ => W)).trans
    (LinearEquiv.piCongrRight fun _ : κ =>
      TensorProduct.piRight F F W (fun _ : κ => W))

lemma tensorPiMatrixEquiv_tmul (κ : Type*) [Fintype κ] [DecidableEq κ]
    (W : Type*) [AddCommGroup W] [Module F W] (u v : κ → W) (i j : κ) :
    tensorPiMatrixEquiv F κ W (u ⊗ₜ[F] v) i j = u i ⊗ₜ[F] v j := by
  simp only [tensorPiMatrixEquiv, LinearEquiv.trans_apply,
    LinearEquiv.piCongrRight_apply, TensorProduct.piLeft,
    TensorProduct.piRight_apply, TensorProduct.piRightHom_tmul,
    TensorProduct.comm_tmul]

/-- Row-slice linear equivalence for a Munn algebra. -/
noncomputable def munnRowEquiv (P : Matrix ι ι B) :
    Munn F ι B P ≃ₗ[F] (ι → Row ι B) where
  toFun X := fun i j => X.mat i j
  invFun f := ⟨Matrix.of fun i j => f i j⟩
  map_add' X Y := by funext i j; rfl
  map_smul' c X := by funext i j; rfl
  left_inv X := by apply Munn.ext; apply Matrix.ext; intro i j; rfl
  right_inv f := by funext i j; rfl

/-- Column-slice linear equivalence for a Munn algebra. -/
noncomputable def munnColEquiv (P : Matrix ι ι B) :
    Munn F ι B P ≃ₗ[F] (ι → Row ι B) where
  toFun Y := fun l k => Y.mat k l
  invFun g := ⟨Matrix.of fun k l => g l k⟩
  map_add' X Y := by funext l k; rfl
  map_smul' c X := by funext l k; rfl
  left_inv Y := by apply Munn.ext; apply Matrix.ext; intro k l; rfl
  right_inv g := by funext l k; rfl

noncomputable def munnTensorEquiv (P : Matrix ι ι B) :
    (Munn F ι B P) ⊗[F] (Munn F ι B P) ≃ₗ[F]
      (ι → ι → (Row ι B) ⊗[F] (Row ι B)) :=
  (TensorProduct.congr (munnRowEquiv (F := F) P) (munnColEquiv (F := F) P)).trans
    (tensorPiMatrixEquiv F ι (Row ι B))

@[simp]
lemma munnTensorEquiv_tmul (P : Matrix ι ι B)
    (X Y : Munn F ι B P) (i l : ι) :
    munnTensorEquiv (F := F) P (X ⊗ₜ[F] Y) i l =
      (fun j => X.mat i j) ⊗ₜ[F] (fun k => Y.mat k l) := by
  simp only [munnTensorEquiv, LinearEquiv.trans_apply, TensorProduct.congr_tmul,
    tensorPiMatrixEquiv_tmul]
  rfl

lemma munn_mul_mat_entry (P : Matrix ι ι B)
    (X Y : Munn F ι B P) (i l : ι) :
    (X * Y).mat i l =
      sandwichBilin (F := F) P (fun j => X.mat i j) (fun k => Y.mat k l) := by
  rw [Munn.mul_mat]
  change (X.mat * P * Y.mat) i l = _
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_apply, Finset.sum_mul]
  rw [sandwichBilin_apply]
  rw [Finset.sum_comm]

lemma tensorMul_munn_entry (P : Matrix ι ι B)
    (z : (Munn F ι B P) ⊗[F] (Munn F ι B P)) (i l : ι) :
    (tensorMul (mulBilin (K := F) (A := Munn F ι B P)) z).mat i l =
      sandwichTensor (F := F) P (munnTensorEquiv (F := F) P z i l) := by
  induction z using TensorProduct.inductionOn with
  | tmul X Y =>
      rw [tensorMul_tmul]
      rw [munnTensorEquiv_tmul, sandwichTensor_tmul]
      exact munn_mul_mat_entry P X Y i l
  | add z w ihz ihw =>
      rw [map_add]
      change ((tensorMul (mulBilin (K := F) (A := Munn F ι B P)) z).mat +
        (tensorMul (mulBilin (K := F) (A := Munn F ι B P)) w).mat) i l = _
      rw [Matrix.add_apply, ihz, ihw]
      rw [map_add, Pi.add_apply, Pi.add_apply, map_add]


/-- Single-entry matrix in `ι → ι → W`. -/
def singleEntryPi {W : Type*} [Zero W] (i l : ι) (t : W) : ι → ι → W :=
  fun i' l' => if i' = i ∧ l' = l then t else 0

@[simp]
lemma singleEntryPi_self {W : Type*} [Zero W] (i l : ι) (t : W) :
    singleEntryPi i l t i l = t := by
  change (if i = i ∧ l = l then t else 0) = t
  rw [if_pos ⟨rfl, rfl⟩]

lemma matrixPi_eq_sum_singleEntryPi {W : Type*} [AddCommMonoid W]
    (M : ι → ι → W) :
    M = ∑ i : ι, ∑ l : ι, singleEntryPi i l (M i l) := by
  funext i₀ l₀
  simp only [Finset.sum_apply, singleEntryPi]
  rw [Finset.sum_eq_single i₀]
  · rw [Finset.sum_eq_single l₀]
    · simp only [and_self, ite_true]
    · intro l _ hl
      have h : ¬ (i₀ = i₀ ∧ l₀ = l) := fun hc => hl hc.2.symm
      rw [if_neg h]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro i _ hi
    apply Finset.sum_eq_zero
    intro l _
    have h : ¬ (i₀ = i ∧ l₀ = l) := fun hc => hi hc.1.symm
    rw [if_neg h]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma mem_munnMulKernel_iff (P : Matrix ι ι B)
    (z : (Munn F ι B P) ⊗[F] (Munn F ι B P)) :
    z ∈ LinearMap.ker (tensorMul (mulBilin (K := F) (A := Munn F ι B P))) ↔
      ∀ i l : ι, munnTensorEquiv (F := F) P z i l ∈
        sandwichKernel (F := F) P := by
  change tensorMul (mulBilin (K := F) (A := Munn F ι B P)) z = 0 ↔ _
  constructor
  · intro hz i l
    change sandwichTensor (F := F) P (munnTensorEquiv (F := F) P z i l) = 0
    rw [← tensorMul_munn_entry P z i l, hz]
    exact rfl
  · intro hz
    apply Munn.ext
    apply Matrix.ext
    intro i l
    rw [Munn.zero_mat, Matrix.zero_apply, tensorMul_munn_entry P z i l]
    exact hz i l

lemma munnZ2_forward (P : Matrix ι ι B)
    {z : (Munn F ι B P) ⊗[F] (Munn F ι B P)}
    (hz : z ∈ Z2Algebra (K := F) (A := Munn F ι B P)) (i l : ι) :
    munnTensorEquiv (F := F) P z i l ∈ sandwichZ2 (F := F) P := by
  rw [Z2Algebra_eq_span] at hz
  refine Submodule.span_induction
    (p := fun x _ => munnTensorEquiv (F := F) P x i l ∈ sandwichZ2 (F := F) P)
    ?_ ?_ ?_ ?_ hz
  · intro t ht
    rcases ht with ⟨X, Y, hXY, rfl⟩
    rw [munnTensorEquiv_tmul]
    apply tmul_mem_sandwichZ2
    have h := munn_mul_mat_entry P X Y i l
    rw [hXY] at h
    rw [Munn.zero_mat, Matrix.zero_apply] at h
    exact h.symm
  · change munnTensorEquiv (F := F) P 0 i l ∈ sandwichZ2 (F := F) P
    rw [map_zero]
    simp only [Pi.zero_apply]
    exact Submodule.zero_mem _
  · intro x y hx hy ihx ihy
    have hlin : munnTensorEquiv (F := F) P (x + y) i l =
        munnTensorEquiv (F := F) P x i l + munnTensorEquiv (F := F) P y i l := by
      rw [map_add]
      simp only [Pi.add_apply]
    rw [hlin]
    exact Submodule.add_mem _ ihx ihy
  · intro c x hx ihx
    have hlin : munnTensorEquiv (F := F) P (c • x) i l =
        c • munnTensorEquiv (F := F) P x i l := by
      rw [map_smul]
      simp only [Pi.smul_apply]
    rw [hlin]
    exact Submodule.smul_mem _ c ihx

/-- Row-vector matrix with only row `i` equal to `u`. -/
def munnRowAt (P : Matrix ι ι B) (i : ι) (u : Row ι B) : Munn F ι B P :=
  ⟨Matrix.of fun i' j => if i' = i then u j else 0⟩

/-- Column-vector matrix with only column `l` equal to `v`. -/
def munnColAt (P : Matrix ι ι B) (l : ι) (v : Row ι B) : Munn F ι B P :=
  ⟨Matrix.of fun k l' => if l' = l then v k else 0⟩

@[simp]
lemma munnRowAt_apply (P : Matrix ι ι B) (i i' : ι) (u : Row ι B) (j : ι) :
    (munnRowAt (F := F) P i u).mat i' j = if i' = i then u j else 0 := rfl

@[simp]
lemma munnColAt_apply (P : Matrix ι ι B) (l l' : ι) (v : Row ι B) (k : ι) :
    (munnColAt (F := F) P l v).mat k l' = if l' = l then v k else 0 := rfl

lemma munnRowAt_rowSlice (P : Matrix ι ι B) (i : ι) (u : Row ι B) (i' : ι) :
    (fun j => (munnRowAt (F := F) P i u).mat i' j) =
      if i' = i then u else 0 := by
  funext j
  rw [munnRowAt_apply]
  by_cases h : i' = i <;> simp only [h, ite_true, ite_false, Pi.zero_apply]

lemma munnColAt_colSlice (P : Matrix ι ι B) (l : ι) (v : Row ι B) (l' : ι) :
    (fun k => (munnColAt (F := F) P l v).mat k l') =
      if l' = l then v else 0 := by
  funext k
  rw [munnColAt_apply]
  by_cases h : l' = l <;> simp only [h, ite_true, ite_false, Pi.zero_apply]

lemma munnRowAt_colAt_mul_eq_zero (P : Matrix ι ι B) (i l : ι)
    (u v : Row ι B) (huv : sandwichBilin (F := F) P u v = 0) :
    munnRowAt (F := F) P i u * munnColAt (F := F) P l v = 0 := by
  apply Munn.ext
  apply Matrix.ext
  intro i' l'
  rw [Munn.zero_mat, Matrix.zero_apply, munn_mul_mat_entry (F := F) P
    (munnRowAt (F := F) P i u) (munnColAt (F := F) P l v) i' l']
  rw [munnRowAt_rowSlice, munnColAt_colSlice]
  by_cases hi : i' = i <;> by_cases hl : l' = l
  · rw [if_pos hi, if_pos hl]
    exact huv
  · rw [if_pos hi, if_neg hl]
    simp only [sandwichBilin_apply]
    apply Finset.sum_eq_zero
    intro j _
    apply Finset.sum_eq_zero
    intro k _
    simp only [Pi.zero_apply, mul_zero]
  · rw [if_neg hi, if_pos hl]
    simp only [sandwichBilin_apply]
    apply Finset.sum_eq_zero
    intro j _
    apply Finset.sum_eq_zero
    intro k _
    simp only [Pi.zero_apply, zero_mul]
  · rw [if_neg hi, if_neg hl]
    simp only [sandwichBilin_apply]
    apply Finset.sum_eq_zero
    intro j _
    apply Finset.sum_eq_zero
    intro k _
    simp only [Pi.zero_apply, zero_mul]

lemma munnTensor_rowAt_colAt (P : Matrix ι ι B) (i l : ι) (u v : Row ι B) :
    munnTensorEquiv (F := F) P (munnRowAt (F := F) P i u ⊗ₜ[F] munnColAt (F := F) P l v) =
      singleEntryPi i l (u ⊗ₜ[F] v) := by
  funext i' l'
  rw [munnTensorEquiv_tmul, singleEntryPi, munnRowAt_rowSlice, munnColAt_colSlice]
  by_cases hi : i' = i <;> by_cases hl : l' = l
  · rw [if_pos hi, if_pos hl, if_pos (show i' = i ∧ l' = l from ⟨hi, hl⟩)]
  · rw [if_pos hi, if_neg hl, if_neg (fun hc => hl hc.2)]
    exact TensorProduct.tmul_zero (Row ι B) u
  · rw [if_neg hi, if_pos hl, if_neg (fun hc => hi hc.1)]
    exact TensorProduct.zero_tmul (Row ι B) v
  · rw [if_neg hi, if_neg hl, if_neg (fun hc => hi hc.1)]
    exact TensorProduct.zero_tmul (Row ι B) (0 : Row ι B)


lemma munnZ2_singleEntry_preimage_mem (P : Matrix ι ι B) (i l : ι)
    {t : (Row ι B) ⊗[F] (Row ι B)}
    (ht : t ∈ sandwichZ2 (F := F) P) :
    (munnTensorEquiv (F := F) P).symm
      (singleEntryPi i l t) ∈
        Z2Algebra (K := F) (A := Munn F ι B P) := by
  rw [Z2Algebra_eq_span]
  refine Submodule.span_induction
    (p := fun x _ => (munnTensorEquiv (F := F) P).symm
      (singleEntryPi i l x) ∈
        Submodule.span F {s : (Munn F ι B P) ⊗[F] (Munn F ι B P) |
          ∃ X Y : Munn F ι B P, X * Y = 0 ∧ s = X ⊗ₜ[F] Y})
    ?_ ?_ ?_ ?_ ht
  · intro t ht
    rcases ht with ⟨u, v, huv, rfl⟩
    have hmul : munnRowAt (F := F) P i u * munnColAt (F := F) P l v = 0 :=
      munnRowAt_colAt_mul_eq_zero P i l u v huv
    have hmem : munnRowAt (F := F) P i u ⊗ₜ[F]
        munnColAt (F := F) P l v ∈
        Submodule.span F {s : (Munn F ι B P) ⊗[F] (Munn F ι B P) |
          ∃ X Y : Munn F ι B P, X * Y = 0 ∧ s = X ⊗ₜ[F] Y} :=
      Submodule.subset_span
        ⟨munnRowAt (F := F) P i u, munnColAt (F := F) P l v, hmul, rfl⟩
    have heq := munnTensor_rowAt_colAt (F := F) P i l u v
    rw [← heq, LinearEquiv.symm_apply_apply]
    exact hmem
  · have h0 : singleEntryPi (ι := ι) i l
        (0 : (Row ι B) ⊗[F] (Row ι B)) = 0 := by
      funext i' l'
      by_cases h : i' = i ∧ l' = l <;>
        simp only [singleEntryPi, h, and_self, ite_true, ite_false, Pi.zero_apply]
    rw [h0, map_zero]
    exact Submodule.zero_mem _
  · intro s t hs ht ihs iht
    have hadd : singleEntryPi (ι := ι) i l (s + t) =
        singleEntryPi (ι := ι) i l s + singleEntryPi (ι := ι) i l t := by
      funext i' l'
      by_cases h : i' = i ∧ l' = l <;>
        simp only [singleEntryPi, h, and_self, ite_true, ite_false, Pi.add_apply,
          add_zero, zero_add]
    rw [hadd, map_add]
    exact Submodule.add_mem _ ihs iht
  · intro c s hs ihs
    have hsmul : singleEntryPi (ι := ι) i l (c • s) =
        c • singleEntryPi (ι := ι) i l s := by
      funext i' l'
      by_cases h : i' = i ∧ l' = l <;>
        simp only [singleEntryPi, h, and_self, ite_true, ite_false, Pi.smul_apply,
          smul_zero]
    rw [hsmul, map_smul]
    exact Submodule.smul_mem _ c ihs

lemma munnZ2_backward (P : Matrix ι ι B)
    {z : (Munn F ι B P) ⊗[F] (Munn F ι B P)}
    (hz : ∀ i l : ι,
      munnTensorEquiv (F := F) P z i l ∈ sandwichZ2 (F := F) P) :
    z ∈ Z2Algebra (K := F) (A := Munn F ι B P) := by
  let e := munnTensorEquiv (F := F) P
  have hdecomp := matrixPi_eq_sum_singleEntryPi (e z)
  have hsum_mem :
      (∑ i : ι, ∑ l : ι, e.symm (singleEntryPi i l (e z i l))) ∈
        Z2Algebra (K := F) (A := Munn F ι B P) := by
    apply Submodule.sum_mem
    intro i _
    apply Submodule.sum_mem
    intro l _
    exact munnZ2_singleEntry_preimage_mem P i l (hz i l)
  have heq : z = ∑ i : ι, ∑ l : ι,
      e.symm (singleEntryPi i l (e z i l)) := by
    calc
      z = e.symm (e z) := (LinearEquiv.symm_apply_apply e z).symm
      _ = e.symm (∑ i : ι, ∑ l : ι, singleEntryPi i l (e z i l)) :=
            congrArg e.symm hdecomp
      _ = ∑ i : ι, ∑ l : ι, e.symm (singleEntryPi i l (e z i l)) := by
            simp only [map_sum]
  rw [heq]
  exact hsum_mem

theorem mem_munnZ2_iff (P : Matrix ι ι B)
    (z : (Munn F ι B P) ⊗[F] (Munn F ι B P)) :
    z ∈ Z2Algebra (K := F) (A := Munn F ι B P) ↔
      ∀ i l : ι,
        munnTensorEquiv (F := F) P z i l ∈ sandwichZ2 (F := F) P :=
  ⟨fun hz i l => munnZ2_forward P hz i l, fun hz => munnZ2_backward P hz⟩

noncomputable def munnSubmoduleSliceEquiv (P : Matrix ι ι B)
    (S : Submodule F ((Munn F ι B P) ⊗[F] (Munn F ι B P)))
    (T : Submodule F ((Row ι B) ⊗[F] (Row ι B)))
    (hST : ∀ z, z ∈ S ↔
      ∀ i l : ι, munnTensorEquiv (F := F) P z i l ∈ T) :
    S ≃ₗ[F] (ι → ι → T) := by
  let e := munnTensorEquiv (F := F) P
  let toFun : S → (ι → ι → T) := fun z i l =>
    ⟨e z.1 i l, (hST z.1).mp z.2 i l⟩
  have hmk : ∀ M : ι → ι → T,
      e.symm (fun i l => (M i l).1) ∈ S := by
    intro M
    apply (hST _).mpr
    intro i l
    have h := congrFun (congrFun
      (LinearEquiv.apply_symm_apply e (fun i l => (M i l).1)) i) l
    change e (e.symm (fun i l => (M i l).1)) i l ∈ T
    rw [h]
    exact (M i l).2
  let invFun : (ι → ι → T) → S := fun M =>
    ⟨e.symm (fun i l => (M i l).1), hmk M⟩
  refine
    { toFun := toFun
      invFun := invFun
      map_add' := ?_
      map_smul' := ?_
      left_inv := ?_
      right_inv := ?_ }
  · intro z w
    change toFun (z + w) = toFun z + toFun w
    funext i l
    apply Subtype.ext
    change e (z.1 + w.1) i l = e z.1 i l + e w.1 i l
    rw [map_add]
    simp only [Pi.add_apply]
  · intro c z
    change toFun (c • z) = c • toFun z
    funext i l
    apply Subtype.ext
    change e (c • z.1) i l = c • e z.1 i l
    rw [map_smul]
    simp only [Pi.smul_apply]
  · intro z
    apply Subtype.ext
    change e.symm (e z.1) = z.1
    exact LinearEquiv.symm_apply_apply e z.1
  · intro M
    funext i l
    apply Subtype.ext
    change e (e.symm (fun i l => (M i l).1)) i l = (M i l).1
    exact congrFun (congrFun
      (LinearEquiv.apply_symm_apply e (fun i l => (M i l).1)) i) l

noncomputable def munnKernelEquiv (P : Matrix ι ι B) :
    LinearMap.ker (tensorMul (mulBilin (K := F) (A := Munn F ι B P))) ≃ₗ[F]
      (ι → ι → sandwichKernel (F := F) P) :=
  munnSubmoduleSliceEquiv P
    (LinearMap.ker (tensorMul (mulBilin (K := F) (A := Munn F ι B P))))
    (sandwichKernel (F := F) P)
    (fun z => mem_munnMulKernel_iff P z)

noncomputable def munnZ2Equiv (P : Matrix ι ι B) :
    Z2Algebra (K := F) (A := Munn F ι B P) ≃ₗ[F]
      (ι → ι → sandwichZ2 (F := F) P) :=
  munnSubmoduleSliceEquiv P
    (Z2Algebra (K := F) (A := Munn F ι B P))
    (sandwichZ2 (F := F) P)
    (fun z => mem_munnZ2_iff P z)

lemma finrank_two_pi (K : Type*) [AddCommGroup K] [Module F K] [Module.Finite F K] :
    Module.finrank F (ι → ι → K) =
      Fintype.card ι * Fintype.card ι * Module.finrank F K := by
  change Module.finrank F (Matrix ι ι K) = _
  rw [Module.finrank_matrix]

theorem finrank_munnKernel [Module.Finite F B] (P : Matrix ι ι B) :
    Module.finrank F (LinearMap.ker
      (tensorMul (mulBilin (K := F) (A := Munn F ι B P)))) =
      Fintype.card ι * Fintype.card ι *
        Module.finrank F (sandwichKernel (F := F) P) := by
  rw [LinearEquiv.finrank_eq (munnKernelEquiv (F := F) P)]
  exact finrank_two_pi (F := F) (ι := ι) (sandwichKernel (F := F) P)

theorem finrank_munnZ2 [Module.Finite F B] (P : Matrix ι ι B) :
    Module.finrank F (Z2Algebra (K := F) (A := Munn F ι B P)) =
      Fintype.card ι * Fintype.card ι *
        Module.finrank F (sandwichZ2 (F := F) P) := by
  rw [LinearEquiv.finrank_eq (munnZ2Equiv (F := F) P)]
  exact finrank_two_pi (F := F) (ι := ι) (sandwichZ2 (F := F) P)

theorem munn_defect_formula [Module.Finite F B] (P : Matrix ι ι B) :
    Module.finrank F (LinearMap.ker
      (tensorMul (mulBilin (K := F) (A := Munn F ι B P)))) -
        Module.finrank F (Z2Algebra (K := F) (A := Munn F ι B P)) =
      Fintype.card ι * Fintype.card ι *
        (Module.finrank F (sandwichKernel (F := F) P) -
          Module.finrank F (sandwichZ2 (F := F) P)) := by
  rw [finrank_munnKernel, finrank_munnZ2, ← Nat.mul_sub_left_distrib]


/-- The Munn algebra `M(B,P)` is zero product determined exactly when its
reduced defect vanishes. -/
theorem munn_isZPDAlgebra_iff_sandwichDefect_eq_zero [Module.Finite F B]
    [Nonempty ι] (P : Matrix ι ι B) :
    IsZPDAlgebra (K := F) (A := Munn F ι B P) ↔
      sandwichDefect (F := F) P = 0 := by
  constructor
  · intro hzpd
    have hker : LinearMap.ker (tensorMul (mulBilin (K := F)
        (A := Munn F ι B P))) = Z2Algebra (K := F) (A := Munn F ι B P) :=
      (isZPD_iff_ker_eq (mulBilin (K := F) (A := Munn F ι B P))).mp hzpd
    have hfin : Module.finrank F (LinearMap.ker (tensorMul (mulBilin (K := F)
        (A := Munn F ι B P)))) =
        Module.finrank F (Z2Algebra (K := F) (A := Munn F ι B P)) := by
      rw [hker]
    have hform := munn_defect_formula (F := F) (ι := ι) (B := B) P
    rw [hfin, Nat.sub_self] at hform
    have hn : Fintype.card ι * Fintype.card ι ≠ 0 := by
      have hpos : 0 < Fintype.card ι := Fintype.card_pos
      exact Nat.mul_ne_zero (ne_of_gt hpos) (ne_of_gt hpos)
    have hzero : Fintype.card ι * Fintype.card ι *
        (Module.finrank F (sandwichKernel (F := F) P) -
          Module.finrank F (sandwichZ2 (F := F) P)) = 0 := hform.symm
    rcases Nat.mul_eq_zero.mp hzero with h | h
    · exact absurd h hn
    · unfold sandwichDefect
      exact h
  · intro hdef
    have hleP : Module.finrank F (sandwichZ2 (F := F) P) ≤
        Module.finrank F (sandwichKernel (F := F) P) :=
      Submodule.finrank_mono (sandwichZ2_le_kernel (F := F) P)
    have hfinP : Module.finrank F (sandwichKernel (F := F) P) =
        Module.finrank F (sandwichZ2 (F := F) P) := by
      unfold sandwichDefect at hdef
      exact le_antisymm (Nat.sub_eq_zero_iff_le.mp hdef) hleP
    have hkerM := finrank_munnKernel (F := F) (ι := ι) (B := B) P
    have hz2M := finrank_munnZ2 (F := F) (ι := ι) (B := B) P
    have hleX : Z2Algebra (K := F) (A := Munn F ι B P) ≤
        LinearMap.ker (tensorMul (mulBilin (K := F)
          (A := Munn F ι B P))) :=
      Z2_le_ker_tensorMul _
    have hfin_eq : Module.finrank F (Z2Algebra (K := F)
        (A := Munn F ι B P)) =
        Module.finrank F (LinearMap.ker (tensorMul (mulBilin (K := F)
          (A := Munn F ι B P)))) := by
      rw [hz2M, hkerM, hfinP]
    have hker_eq : LinearMap.ker (tensorMul (mulBilin (K := F)
        (A := Munn F ι B P))) = Z2Algebra (K := F) (A := Munn F ι B P) :=
      (Submodule.eq_of_le_of_finrank_eq hleX hfin_eq).symm
    exact (isZPD_iff_ker_eq (mulBilin (K := F) (A := Munn F ι B P))).mpr hker_eq

end MunnTensorScaling

section NonZPDAmplified

variable {F : Type*} [Field F]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {κ : Type*} [Fintype κ] [DecidableEq κ]
variable {A : Type*} [Ring A] [Algebra F A]

/-- `thm:non-zpd-counterexample` including the lifted defect formula. -/
theorem paper_thm_non_zpd_counterexample_lifted [Module.Finite F A]
    (hA : ¬ IsZPDAlgebra (K := F) (A := A))
    (hκ : 2 ≤ Fintype.card κ) (i0 : ι) (a0 : κ) :
    IsZPDAlgebra (K := F) (A := Matrix κ κ A) ∧
    (¬ IsZPDAlgebra (K := F) (A := Munn F ι (Matrix κ κ A)
      (PBlock i0 a0))) ∧
    sandwichDefect (F := F) (B := Matrix κ κ A)
        (PBlock i0 a0) =
      (Fintype.card κ * Fintype.card κ) *
        (Module.finrank F (LinearMap.ker (LinearMap.mul' F A)) -
          Module.finrank F (Z2Algebra (K := F) (A := A))) ∧
    Module.finrank F (LinearMap.ker (tensorMul (mulBilin (K := F)
      (A := Munn F ι (Matrix κ κ A) (PBlock i0 a0))))) -
        Module.finrank F (Z2Algebra (K := F)
          (A := Munn F ι (Matrix κ κ A) (PBlock i0 a0))) =
      Fintype.card ι * Fintype.card ι *
        (Fintype.card κ * Fintype.card κ *
          (Module.finrank F (LinearMap.ker (LinearMap.mul' F A)) -
            Module.finrank F (Z2Algebra (K := F) (A := A)))) := by
  have hdef := sandwichDefect_PBlock (F := F) (ι := ι) (κ := κ) (A := A) i0 a0
  unfold sandwichDefect at hdef
  have hlift := munn_defect_formula (F := F) (ι := ι)
    (B := Matrix κ κ A) (PBlock i0 a0)
  rw [hdef] at hlift
  exact ⟨matrix_isZPDAlgebra (F := F) (κ := κ) (A := A) hκ,
    munn_counterexample_not_isZPD hA i0 a0,
    sandwichDefect_PBlock i0 a0,
    hlift⟩

end NonZPDAmplified


/-! ## Dual numbers and the explicit counterexample -/

section DualCounterexample

variable {F : Type*} [Field F]

noncomputable def dualProdEquiv :
    DualNumber F ≃ₗ[F] F × F where
  toFun x := (TrivSqZeroExt.fst x, TrivSqZeroExt.snd x)
  invFun p := TrivSqZeroExt.inl p.1 + TrivSqZeroExt.inr p.2
  map_add' x y := by
    apply Prod.ext
    · change TrivSqZeroExt.fst (x + y) =
        TrivSqZeroExt.fst x + TrivSqZeroExt.fst y
      rw [TrivSqZeroExt.fst_add]
    · change TrivSqZeroExt.snd (x + y) =
        TrivSqZeroExt.snd x + TrivSqZeroExt.snd y
      rw [TrivSqZeroExt.snd_add]
  map_smul' c x := by
    apply Prod.ext
    · change TrivSqZeroExt.fst (c • x) = c • TrivSqZeroExt.fst x
      rw [TrivSqZeroExt.fst_smul]
    · change TrivSqZeroExt.snd (c • x) = c • TrivSqZeroExt.snd x
      rw [TrivSqZeroExt.snd_smul]
  left_inv x := by
    change TrivSqZeroExt.inl (TrivSqZeroExt.fst x) +
      TrivSqZeroExt.inr (TrivSqZeroExt.snd x) = x
    exact TrivSqZeroExt.inl_fst_add_inr_snd_eq x
  right_inv p := by
    rcases p with ⟨a, b⟩
    apply Prod.ext
    · change TrivSqZeroExt.fst (TrivSqZeroExt.inl a + TrivSqZeroExt.inr b) = a
      simp only [TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl,
        TrivSqZeroExt.fst_inr, add_zero]
    · change TrivSqZeroExt.snd (TrivSqZeroExt.inl a + TrivSqZeroExt.inr b) = b
      simp only [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl,
        TrivSqZeroExt.snd_inr, zero_add]

instance dualNumberFinite : Module.Finite F (DualNumber F) :=
  Module.Finite.equiv (dualProdEquiv (F := F)).symm

lemma dual_finrank : Module.finrank F (DualNumber F) = 2 := by
  haveI : Module.Finite F (DualNumber F) :=
    Module.Finite.equiv (dualProdEquiv (F := F)).symm
  rw [LinearEquiv.finrank_eq (dualProdEquiv (F := F))]
  haveI : Module.Free F F := Module.Free.of_divisionRing F F
  rw [Module.finrank_prod, Module.finrank_self]

lemma dual_eps_tmul_eps_ne_zero :
    (DualNumber.eps ⊗ₜ[F] DualNumber.eps :
      DualNumber F ⊗[F] DualNumber F) ≠ 0 := by
  let ψ : DualNumber F →ₗ[F] DualNumber F →ₗ[F] F :=
    LinearMap.mk₂ F
      (fun x y => TrivSqZeroExt.snd x * TrivSqZeroExt.snd y)
      (by intro x1 x2 y; rw [TrivSqZeroExt.snd_add, add_mul])
      (by intro c x y; rw [TrivSqZeroExt.snd_smul]; simp only [smul_eq_mul]; ring)
      (by intro x y1 y2; rw [TrivSqZeroExt.snd_add, mul_add])
      (by intro c x y; rw [TrivSqZeroExt.snd_smul]; simp only [smul_eq_mul]; ring)
  let Ψ : DualNumber F ⊗[F] DualNumber F →ₗ[F] F := TensorProduct.lift ψ
  intro hzero
  have hval : Ψ (DualNumber.eps ⊗ₜ[F] DualNumber.eps) = 1 := by
    change ψ DualNumber.eps DualNumber.eps = 1
    simp only [ψ, LinearMap.mk₂_apply]
    rw [DualNumber.snd_eps, mul_one]
  rw [hzero, map_zero] at hval
  exact zero_ne_one hval

lemma dual_Z2_finrank :
    Module.finrank F (Z2Algebra (K := F) (A := DualNumber F)) = 1 := by
  rw [dualNumber_Z2Algebra F]
  exact finrank_span_singleton (K := F)
    (v := DualNumber.eps ⊗ₜ[F] DualNumber.eps)
    (dual_eps_tmul_eps_ne_zero (F := F))

lemma dual_ker_mul_finrank :
    Module.finrank F (LinearMap.ker (LinearMap.mul' F (DualNumber F))) = 2 := by
  haveI : Module.Finite F (DualNumber F) :=
    Module.Finite.equiv (dualProdEquiv (F := F)).symm
  haveI : Module.Free F (DualNumber F) :=
    Module.Free.of_divisionRing F (DualNumber F)
  haveI : Module.Free F (DualNumber F ⊗[F] DualNumber F) :=
    Module.Free.of_divisionRing F (DualNumber F ⊗[F] DualNumber F)
  have hsurj : Function.Surjective (LinearMap.mul' F (DualNumber F)) := by
    intro z
    refine ⟨(1 : DualNumber F) ⊗ₜ[F] z, ?_⟩
    rw [LinearMap.mul'_apply, one_mul]
  have hrank := LinearMap.finrank_range_add_finrank_ker
    (LinearMap.mul' F (DualNumber F))
  have hrange : LinearMap.range (LinearMap.mul' F (DualNumber F)) = ⊤ :=
    LinearMap.range_eq_top.mpr hsurj
  rw [hrange, finrank_top] at hrank
  have hdom : Module.finrank F
      (DualNumber F ⊗[F] DualNumber F) = 4 := by
    rw [Module.finrank_tensorProduct, dual_finrank]
  rw [hdom, dual_finrank] at hrank
  simpa only [show (4 : ℕ) - 2 = 2 from rfl] using Nat.eq_sub_of_add_eq' hrank

/-- Abbreviation for the coefficient algebra `A = F[ε]/(ε²)`. -/
abbrev dualCoeff (F : Type*) [Field F] := DualNumber F

/-- The coefficient algebra `B = M₂(F[ε]/(ε²))`. -/
abbrev dualMatrixAlg (F : Type*) [Field F] :=
  Matrix (Fin 2) (Fin 2) (DualNumber F)

instance dualMatrixAlgFinite : Module.Finite F (dualMatrixAlg F) :=
  Module.Finite.matrix (R := F) (ι₁ := Fin 2) (ι₂ := Fin 2) (M := DualNumber F)

/-- The sandwich matrix `P = p E₁₁` in `M₂(M₂(F[ε]/(ε²)))`. -/
def dualCounterP (F : Type*) [Field F] :
    Matrix (Fin 2) (Fin 2) (dualMatrixAlg F) :=
  PBlock (ι := Fin 2) (κ := Fin 2) (A := DualNumber F)
    (0 : Fin 2) (0 : Fin 2)

/-- The Munn algebra `M(B,P)` of the dual-number counterexample. -/
abbrev dualCounterMunn (F : Type*) [Field F] :=
  Munn F (Fin 2) (dualMatrixAlg F) (dualCounterP F)

/-- Corollary `cor:dual-counterexample`. -/
theorem paper_cor_dual_counterexample :
    IsZPDAlgebra (K := F) (A := dualMatrixAlg F) ∧
    (¬ IsZPDAlgebra (K := F) (A := dualCounterMunn F)) ∧
    Module.finrank F (dualMatrixAlg F) = 8 ∧
    sandwichDefect (F := F) (B := dualMatrixAlg F) (dualCounterP F) = 4 ∧
    Module.finrank F (sandwichKernel (F := F) (dualCounterP F)) = 248 ∧
    Module.finrank F (sandwichZ2 (F := F) (dualCounterP F)) = 244 ∧
    Module.finrank F (LinearMap.ker (tensorMul (mulBilin (K := F)
      (A := dualCounterMunn F)))) = 992 ∧
    Module.finrank F (Z2Algebra (K := F) (A := dualCounterMunn F)) = 976 := by
  haveI hfreeDual : Module.Free F (DualNumber F) :=
    Module.Free.of_divisionRing F (DualNumber F)
  haveI hfreeB : Module.Free F (dualMatrixAlg F) :=
    Module.Free.of_divisionRing F (dualMatrixAlg F)
  have hcard2 : 2 ≤ Fintype.card (Fin 2) := by
    simp only [Fintype.card_fin]
    exact le_rfl
  have hzpdB : IsZPDAlgebra (K := F) (A := dualMatrixAlg F) :=
    matrix_isZPDAlgebra (F := F) (κ := Fin 2) (A := DualNumber F) hcard2
  have hnot : ¬ IsZPDAlgebra (K := F) (A := dualCounterMunn F) :=
    munn_counterexample_not_isZPD (F := F) (ι := Fin 2) (κ := Fin 2)
      (A := DualNumber F) (dualNumber_not_isZPDAlgebra F)
      (0 : Fin 2) (0 : Fin 2)
  have hdefect : sandwichDefect (F := F) (B := dualMatrixAlg F)
      (dualCounterP F) = 4 := by
    unfold dualCounterP
    rw [sandwichDefect_PBlock (F := F) (ι := Fin 2) (κ := Fin 2)
      (A := DualNumber F) (0 : Fin 2) (0 : Fin 2)]
    rw [dual_ker_mul_finrank, dual_Z2_finrank]
    simp only [Fintype.card_fin]
  have hblock : blockP (ι := Fin 2) (κ := Fin 2)
      (dualCounterP F) =
      Matrix.single ((0 : Fin 2), (0 : Fin 2)) ((0 : Fin 2), (0 : Fin 2))
        (1 : DualNumber F) :=
    blockP_PBlock (ι := Fin 2) (κ := Fin 2) (A := DualNumber F) 0 0
  have hkerBlock : Module.finrank F (sandwichKernel (F := F)
      (Matrix.single ((0 : Fin 2), (0 : Fin 2)) ((0 : Fin 2), (0 : Fin 2))
        (1 : DualNumber F))) = 62 := by
    rw [finrank_sandwichKernel_single (F := F) (η := Fin 2 × Fin 2)
      (B := DualNumber F) (e0 := ((0 : Fin 2), (0 : Fin 2)))]
    rw [dual_finrank]
    simp only [Fintype.card_prod, Fintype.card_fin]
  have hz2Block : Module.finrank F (sandwichZ2 (F := F)
      (Matrix.single ((0 : Fin 2), (0 : Fin 2)) ((0 : Fin 2), (0 : Fin 2))
        (1 : DualNumber F))) = 61 := by
    rw [finrank_sandwichZ2_single (F := F) (η := Fin 2 × Fin 2)
      (B := DualNumber F) (e0 := ((0 : Fin 2), (0 : Fin 2)))]
    rw [hkerBlock]
    have hdefBlock : sandwichDefect (F := F)
        (Matrix.single ((0 : Fin 2), (0 : Fin 2)) ((0 : Fin 2), (0 : Fin 2))
          (1 : DualNumber F)) = 1 := by
      rw [sandwichDefect_single (F := F) (η := Fin 2 × Fin 2)
        (B := DualNumber F) (e0 := ((0 : Fin 2), (0 : Fin 2)))]
      rw [dual_ker_mul_finrank, dual_Z2_finrank]
    rw [hdefBlock]
  have hkerP : Module.finrank F (sandwichKernel (F := F)
      (dualCounterP F)) = 248 := by
    rw [finrank_sandwichKernel_amplification (F := F) (ι := Fin 2) (κ := Fin 2)
      (A := DualNumber F) (dualCounterP F), hblock, hkerBlock]
    simp only [Fintype.card_fin]
  have hz2P : Module.finrank F (sandwichZ2 (F := F)
      (dualCounterP F)) = 244 := by
    rw [finrank_sandwichZ2_amplification (F := F) (ι := Fin 2) (κ := Fin 2)
      (A := DualNumber F) (dualCounterP F), hblock, hz2Block]
    simp only [Fintype.card_fin]
  have hdimB : Module.finrank F (dualMatrixAlg F) = 8 := by
    change Module.finrank F (Matrix (Fin 2) (Fin 2) (DualNumber F)) = 8
    rw [Module.finrank_matrix, dual_finrank]
    simp only [Fintype.card_fin]
  have hkerMunn : Module.finrank F (LinearMap.ker (tensorMul
      (mulBilin (K := F) (A := dualCounterMunn F)))) = 992 := by
    rw [finrank_munnKernel (F := F) (ι := Fin 2)
      (B := dualMatrixAlg F) (dualCounterP F), hkerP]
    simp only [Fintype.card_fin]
  have hz2Munn : Module.finrank F (Z2Algebra (K := F)
      (A := dualCounterMunn F)) = 976 := by
    rw [finrank_munnZ2 (F := F) (ι := Fin 2)
      (B := dualMatrixAlg F) (dualCounterP F), hz2P]
    simp only [Fintype.card_fin]
  exact ⟨hzpdB, hnot, hdimB, hdefect, hkerP, hz2P, hkerMunn, hz2Munn⟩

/-- Amplification part of `cor:amplified-dual-criterion`: over the dual
numbers the reduced defect is `4` times the reduced defect of the block
expansion `\widehat P ∈ M_{2n}(A)`. -/
theorem cor_amplified_dual_criterion_scaling
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : Matrix ι ι (dualMatrixAlg F)) :
    sandwichDefect (F := F) (B := dualMatrixAlg F) P =
      (Fintype.card (Fin 2) * Fintype.card (Fin 2)) *
        sandwichDefect (F := F) (B := DualNumber F)
          (blockP (ι := ι) (κ := Fin 2) P) :=
  sandwichDefect_amplification (F := F) (ι := ι) (κ := Fin 2)
    (A := DualNumber F) P

/-- In the failing dual Smith type `(1,0)`, where the reduced defect of the
block expansion equals one, the amplified reduced defect is exactly four. -/
theorem cor_amplified_dual_failing_defect
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : Matrix ι ι (dualMatrixAlg F))
    (h : sandwichDefect (F := F) (B := DualNumber F)
      (blockP (ι := ι) (κ := Fin 2) P) = 1) :
    sandwichDefect (F := F) (B := dualMatrixAlg F) P = 4 := by
  rw [cor_amplified_dual_criterion_scaling (F := F) P, h]
  simp only [Fintype.card_fin]


/-- The dual Smith type `(1,0)`: a matrix over the dual numbers that is
left-right equivalent (by invertible matrices) to a matrix unit. -/
def DualSmithTypeOneZero {m : Type*} [Fintype m] [DecidableEq m]
    (Q : Matrix m m (DualNumber F)) : Prop :=
  ∃ (i0 j0 : m) (U V : Matrix m m (DualNumber F)),
    IsUnit U.det ∧ IsUnit V.det ∧
      U * Q * V = Matrix.single i0 j0 (1 : DualNumber F)

/-- The reduced criterion for the amplified dual numbers, obtained from
amplification and the Munn defect characterization. -/
theorem cor_amplified_dual_criterion_reduced
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (P : Matrix ι ι (dualMatrixAlg F)) :
    IsZPDAlgebra (K := F) (A := Munn F ι (dualMatrixAlg F) P) ↔
      sandwichDefect (F := F) (B := DualNumber F)
        (blockP (ι := ι) (κ := Fin 2) P) = 0 := by
  rw [munn_isZPDAlgebra_iff_sandwichDefect_eq_zero (F := F) (ι := ι)
    (B := dualMatrixAlg F) P]
  rw [cor_amplified_dual_criterion_scaling (F := F) P]
  constructor
  · intro h
    rcases Nat.mul_eq_zero.mp h with h4 | hd
    · exact absurd h4 (Nat.succ_ne_zero 3)
    · exact hd
  · intro hd
    rw [hd, mul_zero]

/-- Corollary `cor:amplified-dual-criterion`, conditional on the dual Smith
classification (`prop:smith` + the truncated criterion): if the reduced
defect over the dual numbers is `1` exactly on the Smith type `(1,0)` and `0`
otherwise, then `M(B,P)` is zpd iff `\widehat P` does not have type `(1,0)`,
and in the failing case the reduced defect is `4`. -/
theorem cor_amplified_dual_criterion_of_smith
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (P : Matrix ι ι (dualMatrixAlg F))
    (hClass : ∀ (Q : Matrix (ι × Fin 2) (ι × Fin 2) (DualNumber F)),
      (DualSmithTypeOneZero Q ∧
        sandwichDefect (F := F) (B := DualNumber F) Q = 1) ∨
      (¬ DualSmithTypeOneZero Q ∧
        sandwichDefect (F := F) (B := DualNumber F) Q = 0)) :
    (IsZPDAlgebra (K := F) (A := Munn F ι (dualMatrixAlg F) P) ↔
      ¬ DualSmithTypeOneZero (blockP (ι := ι) (κ := Fin 2) P)) ∧
    (DualSmithTypeOneZero (blockP (ι := ι) (κ := Fin 2) P) →
      ¬ IsZPDAlgebra (K := F) (A := Munn F ι (dualMatrixAlg F) P) ∧
      sandwichDefect (F := F) (B := dualMatrixAlg F) P = 4) := by
  have hred := cor_amplified_dual_criterion_reduced (F := F) P
  have hblockClass := hClass (blockP (ι := ι) (κ := Fin 2) P)
  have hdef0 : sandwichDefect (F := F) (B := DualNumber F)
      (blockP (ι := ι) (κ := Fin 2) P) = 0 ↔
      ¬ DualSmithTypeOneZero (blockP (ι := ι) (κ := Fin 2) P) := by
    constructor
    · intro hd htype
      rcases hblockClass with ⟨_, h1⟩ | ⟨hnot, _⟩
      · rw [h1] at hd
        exact Nat.one_ne_zero hd
      · exact hnot htype
    · intro hnot
      rcases hblockClass with ⟨htype, h1⟩ | ⟨_, h0⟩
      · exact absurd htype hnot
      · exact h0
  have hzpd_iff : (IsZPDAlgebra (K := F)
      (A := Munn F ι (dualMatrixAlg F) P)) ↔
      ¬ DualSmithTypeOneZero (blockP (ι := ι) (κ := Fin 2) P) := by
    rw [hred, hdef0]
  refine ⟨hzpd_iff, ?_⟩
  intro htype
  have hd1 : sandwichDefect (F := F) (B := DualNumber F)
      (blockP (ι := ι) (κ := Fin 2) P) = 1 := by
    rcases hblockClass with ⟨_, h1⟩ | ⟨hnot, _⟩
    · exact h1
    · exact absurd htype hnot
  refine ⟨?_, cor_amplified_dual_failing_defect (F := F) P hd1⟩
  intro hzpd
  exact (hzpd_iff.mp hzpd) htype

end DualCounterexample

end MunnAmp
end Zpd
