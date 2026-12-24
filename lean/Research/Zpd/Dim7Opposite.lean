import Research.Zpd.Foundation

/-!
# Opposite-algebra duality for affine rank avoidance

This file develops the duality symmetry between an associative algebra `A`
and its opposite algebra `Aᵐᵒᵖ`, for the affine rank-avoidance invariant
`m(A)` associated with the multiplication kernel.

Main results:
* `Zpd.mulOpp`: the flipped multiplication on the same carrier;
* `Zpd.annL_opp`, `Zpd.annR_opp`: the annihilators are exchanged;
* `Zpd.mulKernel_flip`: transposing tensor factors identifies the kernel of
  the opposite multiplication with the kernel of the original one;
* `Zpd.mAvoid_flip`: `m` is invariant under transposition of the tensor
  factors;
* `Zpd.mAvoid_opposite`: `m(Aᵐᵒᵖ) = m(A)` for every algebra `A`;
* concrete matrix normal forms `K_A`, `K_{A'}`, `K_{A''}`, `K_B`, `K_C`
  and their behaviour under transpose.
-/

open scoped TensorProduct
open LinearMap

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Zpd

section BasicOpposite

variable {K A : Type*} [Field K] [NonUnitalNonAssocRing A] [Module K A]
  [IsScalarTower K A A] [SMulCommClass K A A]

/-- The opposite (flipped) multiplication as a bilinear map on the same carrier. -/
noncomputable def mulOpp : A →ₗ[K] A →ₗ[K] A := (LinearMap.mul K A).flip

@[simp]
lemma mulOpp_apply (a b : A) : mulOpp (K := K) a b = b * a := by
  simp [mulOpp]

/-- Associativity of the multiplication law (a property, not a typeclass here). -/
def MulAssociative (A : Type*) [Mul A] : Prop :=
  ∀ a b c : A, (a * b) * c = a * (b * c)

lemma mulOpp_assoc (hassoc : MulAssociative A) (a b c : A) :
    mulOpp (K := K) (mulOpp (K := K) a b) c =
      mulOpp (K := K) a (mulOpp (K := K) b c) := by
  simp only [mulOpp_apply]
  exact (hassoc c b a).symm

/-- Linear equivalence between `A` and its multiplicative opposite. -/
noncomputable def opLinEquiv : A ≃ₗ[K] Aᵐᵒᵖ where
  toFun := MulOpposite.op
  invFun := MulOpposite.unop
  left_inv := MulOpposite.unop_op
  right_inv := MulOpposite.op_unop
  map_add' := by intro x y; rfl
  map_smul' := by intro c x; rfl

@[simp]
lemma opLinEquiv_apply (a : A) : opLinEquiv (K := K) a = MulOpposite.op a := rfl

@[simp]
lemma opLinEquiv_symm_apply (a : Aᵐᵒᵖ) :
    (opLinEquiv (K := K)).symm a = MulOpposite.unop a := rfl

/-- The multiplication on `Aᵐᵒᵖ` transported along `opLinEquiv` is `mulOpp`. -/
lemma mulBilin_opp_op (a b : A) :
    (MulOpposite.op a) * (MulOpposite.op b) = MulOpposite.op (mulOpp (K := K) a b) := by
  simp [mulOpp_apply]

end BasicOpposite

/-! ## Instances on the opposite algebra -/

section OppInstances

variable {K A : Type*} [Field K] [NonUnitalNonAssocRing A] [Module K A]
  [IsScalarTower K A A] [SMulCommClass K A A]

instance instIsScalarTowerMulOpp : IsScalarTower K Aᵐᵒᵖ Aᵐᵒᵖ where
  smul_assoc c a b := by
    change (c • a) * b = c • (a * b)
    apply MulOpposite.unop_injective
    rw [MulOpposite.unop_mul, MulOpposite.unop_smul, MulOpposite.unop_smul,
      MulOpposite.unop_mul]
    exact mul_smul_comm c (MulOpposite.unop b) (MulOpposite.unop a)

instance instSMulCommClassMulOpp : SMulCommClass K Aᵐᵒᵖ Aᵐᵒᵖ where
  smul_comm c a b := by
    change c • (a * b) = a * (c • b)
    apply MulOpposite.unop_injective
    rw [MulOpposite.unop_mul, MulOpposite.unop_smul, MulOpposite.unop_smul,
      MulOpposite.unop_mul]
    exact (smul_mul_assoc c (MulOpposite.unop b) (MulOpposite.unop a)).symm

end OppInstances

/-! ## Annihilators and opposite algebra -/

section Annihilators

variable {K A : Type*} [Field K] [NonUnitalNonAssocRing A] [Module K A]
  [IsScalarTower K A A] [SMulCommClass K A A]

/-- Left annihilator `Ann_l(A) = {a : aA = 0}`. -/
def AnnL (K A : Type*) [Field K] [NonUnitalNonAssocRing A] [Module K A]
    [IsScalarTower K A A] [SMulCommClass K A A] : Submodule K A where
  carrier := {a | ∀ b : A, a * b = 0}
  zero_mem' := by intro b; simp
  add_mem' := by
    intro x y hx hy b
    rw [add_mul, hx b, hy b, add_zero]
  smul_mem' := by
    intro c x hx b
    rw [smul_mul_assoc, hx b, smul_zero]

/-- Right annihilator `Ann_r(A) = {a : Aa = 0}`. -/
def AnnR (K A : Type*) [Field K] [NonUnitalNonAssocRing A] [Module K A]
    [IsScalarTower K A A] [SMulCommClass K A A] : Submodule K A where
  carrier := {a | ∀ b : A, b * a = 0}
  zero_mem' := by intro b; simp
  add_mem' := by
    intro x y hx hy b
    rw [mul_add, hx b, hy b, add_zero]
  smul_mem' := by
    intro c x hx b
    rw [mul_smul_comm, hx b, smul_zero]

@[simp]
lemma mem_annL {a : A} : a ∈ AnnL K A ↔ ∀ b : A, a * b = 0 := Iff.rfl

@[simp]
lemma mem_annR {a : A} : a ∈ AnnR K A ↔ ∀ b : A, b * a = 0 := Iff.rfl

lemma mem_annL_opp (x : Aᵐᵒᵖ) :
    x ∈ AnnL K Aᵐᵒᵖ ↔ MulOpposite.unop x ∈ AnnR K A := by
  constructor
  · intro h a
    have hx := congrArg MulOpposite.unop (h (MulOpposite.op a))
    simpa using hx
  · intro h b
    apply MulOpposite.unop_injective
    rw [MulOpposite.unop_mul, MulOpposite.unop_zero]
    simpa using h (MulOpposite.unop b)

lemma mem_annR_opp (x : Aᵐᵒᵖ) :
    x ∈ AnnR K Aᵐᵒᵖ ↔ MulOpposite.unop x ∈ AnnL K A := by
  constructor
  · intro h a
    have hx := congrArg MulOpposite.unop (h (MulOpposite.op a))
    simpa using hx
  · intro h b
    apply MulOpposite.unop_injective
    rw [MulOpposite.unop_mul, MulOpposite.unop_zero]
    simpa using h (MulOpposite.unop b)

lemma map_opLinEquiv_annR :
    (AnnR K A).map (opLinEquiv (K := K)).toLinearMap = AnnL K Aᵐᵒᵖ := by
  ext x
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact (mem_annL_opp (MulOpposite.op a)).mpr (by simpa using ha)
  · intro hx
    refine ⟨MulOpposite.unop x, ?_, ?_⟩
    · exact (mem_annL_opp x).mp hx
    · simp

lemma map_opLinEquiv_annL :
    (AnnL K A).map (opLinEquiv (K := K)).toLinearMap = AnnR K Aᵐᵒᵖ := by
  ext x
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact (mem_annR_opp (MulOpposite.op a)).mpr (by simpa using ha)
  · intro hx
    refine ⟨MulOpposite.unop x, ?_, ?_⟩
    · exact (mem_annR_opp x).mp hx
    · simp

lemma finrank_annL_opp :
    Module.finrank K (AnnL K Aᵐᵒᵖ) = Module.finrank K (AnnR K A) := by
  rw [← map_opLinEquiv_annR]
  exact LinearEquiv.finrank_map_eq (opLinEquiv (K := K)) (AnnR K A)

lemma finrank_annR_opp :
    Module.finrank K (AnnR K Aᵐᵒᵖ) = Module.finrank K (AnnL K A) := by
  rw [← map_opLinEquiv_annL]
  exact LinearEquiv.finrank_map_eq (opLinEquiv (K := K)) (AnnL K A)

end Annihilators

/-! ## Rank-≤2 tensors and the multiplication kernel -/

section TensorKernel

variable {K A : Type*} [Field K] [NonUnitalNonAssocRing A] [Module K A]
  [IsScalarTower K A A] [SMulCommClass K A A]

/-- A tensor is of tensor rank at most two if it is a sum of at most two pure tensors. -/
def IsRankLE2 (z : A ⊗[K] A) : Prop :=
  ∃ a₁ a₂ b₁ b₂ : A, z = a₁ ⊗ₜ[K] b₁ + a₂ ⊗ₜ[K] b₂

/-- The kernel of the multiplication map `μ : A ⊗ A → A`. -/
noncomputable def mulKernel (μ : A →ₗ[K] A →ₗ[K] A) : Submodule K (A ⊗[K] A) :=
  LinearMap.ker (tensorMul μ)

lemma mem_mulKernel {μ : A →ₗ[K] A →ₗ[K] A} {z : A ⊗[K] A} :
    z ∈ mulKernel μ ↔ tensorMul μ z = 0 := Iff.rfl

/-- `TensorProduct.comm` preserves the property of having rank at most two. -/
lemma isRankLE2_comm_iff (z : A ⊗[K] A) :
    IsRankLE2 ((TensorProduct.comm K A A) z) ↔ IsRankLE2 z := by
  constructor
  · rintro ⟨a₁, a₂, b₁, b₂, h⟩
    refine ⟨b₁, b₂, a₁, a₂, ?_⟩
    have h' := congrArg (TensorProduct.comm K A A).symm h
    simpa using h'
  · rintro ⟨a₁, a₂, b₁, b₂, rfl⟩
    refine ⟨b₁, b₂, a₁, a₂, ?_⟩
    simp

lemma comm_comm_apply (z : A ⊗[K] A) :
    (TensorProduct.comm K A A) ((TensorProduct.comm K A A) z) = z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp
  | add x y hx hy => simp [hx, hy]

/-- For the flipped multiplication, multiplication after swapping tensor factors
equals the original multiplication. -/
lemma tensorMul_flip_eq_comp_comm (μ : A →ₗ[K] A →ₗ[K] A) :
    tensorMul (K := K) (A := A) μ.flip =
      (tensorMul (K := K) (A := A) μ).comp
        (TensorProduct.comm K A A).toLinearMap := by
  apply TensorProduct.ext'
  intro a b
  simp [LinearMap.flip_apply]

lemma mulKernel_flip (μ : A →ₗ[K] A →ₗ[K] A) :
    mulKernel (K := K) (A := A) μ.flip =
      (mulKernel (K := K) (A := A) μ).map
        (TensorProduct.comm K A A).toLinearMap := by
  ext z
  constructor
  · intro hz
    refine ⟨(TensorProduct.comm K A A) z, ?_, ?_⟩
    · change tensorMul (K := K) (A := A) μ ((TensorProduct.comm K A A) z) = 0
      have h := congrArg (fun f => f z) (tensorMul_flip_eq_comp_comm μ)
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at h
      have hz' : tensorMul (K := K) (A := A) μ.flip z = 0 := hz
      rw [h] at hz'
      exact hz' 
    · simp
  · rintro ⟨y, hy, rfl⟩
    change tensorMul (K := K) (A := A) μ.flip ((TensorProduct.comm K A A) y) = 0
    have hy' : tensorMul (K := K) (A := A) μ y = 0 := hy
    have h := congrArg (fun f => f ((TensorProduct.comm K A A) y))
      (tensorMul_flip_eq_comp_comm μ)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at h
    rw [h]
    simp [comm_comm_apply, hy']

/-- The zero-product span is also carried to its transpose. -/
lemma Z2_flip (μ : A →ₗ[K] A →ₗ[K] A) :
    Z2 (K := K) (A := A) μ.flip =
      (Z2 (K := K) (A := A) μ).map
        (TensorProduct.comm K A A).toLinearMap := by
  unfold Z2
  rw [Submodule.map_span]
  congr 1
  ext z
  constructor
  · rintro ⟨x, y, hxy, rfl⟩
    refine ⟨y ⊗ₜ[K] x, ?_, ?_⟩
    · exact ⟨y, x, by simpa [LinearMap.flip_apply] using hxy, rfl⟩
    · simp
  · rintro ⟨w, ⟨x, y, hxy, rfl⟩, rfl⟩
    refine ⟨y, x, ?_, rfl⟩
    simp [LinearMap.flip_apply, hxy]

end TensorKernel

/-! ## The affine avoidance number `m` -/

section Avoidance

variable {K A : Type*} [Field K] [NonUnitalNonAssocRing A] [Module K A]
  [IsScalarTower K A A] [SMulCommClass K A A]

/-- A coset `v + W` inside `ker μ` avoids all tensors of rank at most two. -/
def AvoidsRankLE2 (μ : A →ₗ[K] A →ₗ[K] A) (v : A ⊗[K] A)
    (W : Submodule K (A ⊗[K] A)) : Prop :=
  W ≤ mulKernel μ ∧ v ∈ mulKernel μ ∧ ∀ w ∈ W, ¬ IsRankLE2 (v + w)

/-- Set of affine dimensions attainable by rank-avoiding affine subspaces of `ker μ`. -/
noncomputable def mAvoidSet (μ : A →ₗ[K] A →ₗ[K] A) : Set ℕ :=
  { d : ℕ | ∃ (W : Submodule K (A ⊗[K] A)) (v : A ⊗[K] A),
      AvoidsRankLE2 μ v W ∧ Module.finrank K W = d }

/-- The maximal affine dimension of a subspace of `ker μ` avoiding rank ≤ 2 tensors. -/
noncomputable def mAvoid (μ : A →ₗ[K] A →ₗ[K] A) : ℕ := sSup (mAvoidSet μ)

/-- Transfer of `m` along a linear equivalence of tensor squares which preserves
kernels and rank ≤ 2 tensors. -/
theorem mAvoid_transfer {B : Type*} [NonUnitalNonAssocRing B] [Module K B]
    [IsScalarTower K B B] [SMulCommClass K B B]
    (μA : A →ₗ[K] A →ₗ[K] A) (μB : B →ₗ[K] B →ₗ[K] B)
    (e : A ⊗[K] A ≃ₗ[K] B ⊗[K] B)
    (hker : ∀ z, z ∈ mulKernel μA ↔ e z ∈ mulKernel μB)
    (hrank : ∀ z, IsRankLE2 z ↔ IsRankLE2 (e z)) :
    mAvoid μA = mAvoid μB := by
  have hset : mAvoidSet μA = mAvoidSet μB := by
    ext d
    constructor
    · rintro ⟨W, v, ⟨hW, hv, hav⟩, hdim⟩
      refine ⟨W.map (e : A ⊗[K] A →ₗ[K] B ⊗[K] B), e v, ⟨?_, ?_, ?_⟩, ?_⟩
      · intro w hw
        rw [Submodule.mem_map] at hw
        obtain ⟨w₀, hw₀, rfl⟩ := hw
        exact (hker w₀).mp (hW hw₀)
      · exact (hker v).mp hv
      · intro w hw
        rw [Submodule.mem_map] at hw
        obtain ⟨w₀, hw₀, rfl⟩ := hw
        intro h2
        have h2' : IsRankLE2 (e (v + w₀)) := by
          simpa [map_add] using h2
        exact hav w₀ hw₀ ((hrank (v + w₀)).mpr h2')
      · rw [LinearEquiv.finrank_map_eq e W, hdim]
    · rintro ⟨W, v, ⟨hW, hv, hav⟩, hdim⟩
      refine ⟨W.map (e.symm : B ⊗[K] B →ₗ[K] A ⊗[K] A), e.symm v, ⟨?_, ?_, ?_⟩, ?_⟩
      · intro w hw
        rw [Submodule.mem_map] at hw
        obtain ⟨w₀, hw₀, rfl⟩ := hw
        rw [hker]
        simpa using hW hw₀
      · rw [hker]
        simpa using hv
      · intro w hw
        rw [Submodule.mem_map] at hw
        obtain ⟨w₀, hw₀, rfl⟩ := hw
        intro h2
        have h2' : IsRankLE2 (e.symm (v + w₀)) := by
          simpa [map_add] using h2
        have h3 := (hrank (e.symm (v + w₀))).mp h2'
        have h4 : IsRankLE2 (v + w₀) := by simpa using h3
        exact hav w₀ hw₀ h4
      · rw [LinearEquiv.finrank_map_eq e.symm W, hdim]
  rw [mAvoid, mAvoid, hset]

/-- Transposition of the two tensor factors leaves `m` invariant. -/
theorem mAvoid_flip (μ : A →ₗ[K] A →ₗ[K] A) :
    mAvoid (K := K) (A := A) μ.flip = mAvoid μ := by
  apply mAvoid_transfer μ.flip μ (TensorProduct.comm K A A)
  · intro z
    rw [mem_mulKernel, mem_mulKernel]
    have h := congrArg (fun f => f z) (tensorMul_flip_eq_comp_comm μ)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at h
    rw [h]
  · intro z
    exact Iff.symm (isRankLE2_comm_iff z)

end Avoidance

/-! ## Invariance of `m` under algebra isomorphisms and anti-isomorphisms -/

section EquivInvariance

variable {K A : Type*} [Field K] [NonUnitalNonAssocRing A] [Module K A]
  [IsScalarTower K A A] [SMulCommClass K A A]

@[simp]
lemma tensorCongr_tmul {B : Type*} [NonUnitalNonAssocRing B] [Module K B]
    (e : A ≃ₗ[K] B) (a b : A) :
    TensorProduct.congr e e (a ⊗ₜ[K] b) = e a ⊗ₜ[K] e b := by
  simp [TensorProduct.congr]

@[simp]
lemma tensorCongr_symm_tmul {B : Type*} [NonUnitalNonAssocRing B] [Module K B]
    (e : A ≃ₗ[K] B) (a b : B) :
    (TensorProduct.congr e e).symm (a ⊗ₜ[K] b) = e.symm a ⊗ₜ[K] e.symm b := by
  apply (TensorProduct.congr e e).injective
  simp

lemma isRankLE2_tensorCongr_iff {B : Type*} [NonUnitalNonAssocRing B]
    [Module K B] (e : A ≃ₗ[K] B) (z : A ⊗[K] A) :
    IsRankLE2 (TensorProduct.congr e e z) ↔ IsRankLE2 z := by
  constructor
  · rintro ⟨a₁, a₂, b₁, b₂, h⟩
    refine ⟨e.symm a₁, e.symm a₂, e.symm b₁, e.symm b₂, ?_⟩
    have h2 : TensorProduct.congr e e
        (e.symm a₁ ⊗ₜ[K] e.symm b₁ + e.symm a₂ ⊗ₜ[K] e.symm b₂) =
        TensorProduct.congr e e z := by
      rw [h]
      simp
    exact (TensorProduct.congr e e).injective h2 |>.symm
  · rintro ⟨a₁, a₂, b₁, b₂, rfl⟩
    refine ⟨e a₁, e a₂, e b₁, e b₂, ?_⟩
    simp

/-- `m` is invariant under a linear equivalence intertwining two multiplications. -/
theorem mAvoid_algEquiv {B : Type*} [NonUnitalNonAssocRing B] [Module K B]
    [IsScalarTower K B B] [SMulCommClass K B B]
    (μA : A →ₗ[K] A →ₗ[K] A) (μB : B →ₗ[K] B →ₗ[K] B)
    (e : A ≃ₗ[K] B)
    (hmul : ∀ a b : A, μB (e a) (e b) = e (μA a b)) :
    mAvoid μA = mAvoid μB := by
  apply mAvoid_transfer μA μB (TensorProduct.congr e e)
  · intro z
    rw [mem_mulKernel, mem_mulKernel]
    have hcomp : (tensorMul μB).comp (TensorProduct.congr e e).toLinearMap =
        e.toLinearMap.comp (tensorMul μA) := by
      apply TensorProduct.ext'
      intro a b
      simp [hmul]
    have h1 : tensorMul μB (TensorProduct.congr e e z) = e (tensorMul μA z) := by
      have h2 := congrArg (fun f : A ⊗[K] A →ₗ[K] B => f z) hcomp
      exact h2
    rw [h1]
    constructor
    · intro h
      simp [h]
    · intro h
      have h' := congrArg (e.symm) h
      simpa using h'
  · intro z
    exact Iff.symm (isRankLE2_tensorCongr_iff e z)

/-- `m` is invariant under an anti-isomorphism (isomorphism with the opposite). -/
theorem mAvoid_algAntiEquiv {B : Type*} [NonUnitalNonAssocRing B] [Module K B]
    [IsScalarTower K B B] [SMulCommClass K B B]
    (μA : A →ₗ[K] A →ₗ[K] A) (μB : B →ₗ[K] B →ₗ[K] B)
    (e : A ≃ₗ[K] B)
    (hmul : ∀ a b : A, μB (e a) (e b) = e (μA b a)) :
    mAvoid μA = mAvoid μB := by
  calc
    mAvoid μA = mAvoid μA.flip := (mAvoid_flip μA).symm
    _ = mAvoid μB := by
      apply mAvoid_algEquiv μA.flip μB e
      intro a b
      simpa [LinearMap.flip_apply] using hmul a b

end EquivInvariance

/-! ## Opposite algebra and `m(Aᵐᵒᵖ) = m(A)` -/

section OppositeAlgebra

variable {K A : Type*} [Field K] [NonUnitalNonAssocRing A] [Module K A]
  [IsScalarTower K A A] [SMulCommClass K A A]

/-- The tensor-square equivalence induced by `a ↦ op a` on both factors. -/
noncomputable def opTensorEquiv :
    (A ⊗[K] A) ≃ₗ[K] (Aᵐᵒᵖ ⊗[K] Aᵐᵒᵖ) :=
  TensorProduct.congr (opLinEquiv (K := K)) (opLinEquiv (K := K))

@[simp]
lemma opTensorEquiv_tmul (a b : A) :
    opTensorEquiv (K := K) (a ⊗ₜ[K] b) =
      MulOpposite.op a ⊗ₜ[K] MulOpposite.op b := by
  simp [opTensorEquiv]

@[simp]
lemma opTensorEquiv_symm_tmul (a b : Aᵐᵒᵖ) :
    (opTensorEquiv (K := K)).symm (a ⊗ₜ[K] b) =
      MulOpposite.unop a ⊗ₜ[K] MulOpposite.unop b := by
  apply (opTensorEquiv (K := K)).injective
  simp

lemma isRankLE2_opTensorEquiv_iff (z : A ⊗[K] A) :
    IsRankLE2 (opTensorEquiv (K := K) z) ↔ IsRankLE2 z := by
  constructor
  · rintro ⟨a₁, a₂, b₁, b₂, h⟩
    refine ⟨MulOpposite.unop a₁, MulOpposite.unop a₂,
      MulOpposite.unop b₁, MulOpposite.unop b₂, ?_⟩
    have h' := congrArg (opTensorEquiv (K := K)).symm h
    simpa using h'
  · rintro ⟨a₁, a₂, b₁, b₂, rfl⟩
    refine ⟨MulOpposite.op a₁, MulOpposite.op a₂,
      MulOpposite.op b₁, MulOpposite.op b₂, ?_⟩
    simp

/-- Multiplication on `Aᵐᵒᵖ` corresponds to `mulOpp` on `A` under `opTensorEquiv`. -/
lemma tensorMul_opp_opTensorEquiv (z : A ⊗[K] A) :
    tensorMul (mulBilin (K := K) (A := Aᵐᵒᵖ)) (opTensorEquiv (K := K) z) =
      opLinEquiv (K := K) (tensorMul (mulOpp (K := K) (A := A)) z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
      simp [mulOpp_apply]
  | add x y hx hy =>
      simp [map_add, hx, hy]

/-- `m` is invariant under passing to the opposite algebra. -/
theorem mAvoid_opposite :
    mAvoid (K := K) (A := Aᵐᵒᵖ) (mulBilin (K := K) (A := Aᵐᵒᵖ)) =
      mAvoid (K := K) (A := A) (mulBilin (K := K) (A := A)) := by
  calc
    mAvoid (K := K) (A := Aᵐᵒᵖ) (mulBilin (K := K) (A := Aᵐᵒᵖ))
        = mAvoid (K := K) (A := A) (mulOpp (K := K) (A := A)) := by
          apply mAvoid_transfer (K := K) (A := Aᵐᵒᵖ) (B := A)
            (mulBilin (K := K) (A := Aᵐᵒᵖ)) (mulOpp (K := K) (A := A))
            (opTensorEquiv (K := K)).symm
          · intro z
            rw [mem_mulKernel, mem_mulKernel]
            have hlin := tensorMul_opp_opTensorEquiv
              ((opTensorEquiv (K := K)).symm z)
            constructor
            · intro h
              have hz : z = opTensorEquiv (K := K)
                  ((opTensorEquiv (K := K)).symm z) := by simp
              rw [hz] at h
              rw [hlin] at h
              have h' := congrArg (opLinEquiv (K := K)).symm h
              simpa using h'
            · intro h
              have hz : z = opTensorEquiv (K := K)
                  ((opTensorEquiv (K := K)).symm z) := by simp
              rw [hz, hlin]
              simp [h]
          · intro z
            have h := isRankLE2_opTensorEquiv_iff
              ((opTensorEquiv (K := K)).symm z)
            simpa using h
    _ = mAvoid (K := K) (A := A) (mulBilin (K := K) (A := A)) := by
          rw [← mAvoid_flip (K := K) (A := A) (mulBilin (K := K) (A := A))]
          rfl

end OppositeAlgebra


/-! ## Concrete kernel normal forms and transpose symmetry -/

section MatrixNormalForms

variable {K : Type*} [Field K]

/-- Transpose as a `K`-linear equivalence on `3 × 3` matrices. -/
noncomputable def transpose3 :
    Matrix (Fin 3) (Fin 3) K ≃ₗ[K] Matrix (Fin 3) (Fin 3) K :=
  Matrix.transposeLinearEquiv (Fin 3) (Fin 3) K K

@[simp]
lemma transpose3_apply (M : Matrix (Fin 3) (Fin 3) K) :
    transpose3 M = M.transpose := rfl

lemma transpose3_transpose3 (M : Matrix (Fin 3) (Fin 3) K) :
    transpose3 (transpose3 M) = M := by
  ext i j
  rfl

/-- `K_A = {[[0,0,0],[0,a,b],[0,c,d]]}`. -/
def KA : Submodule K (Matrix (Fin 3) (Fin 3) K) where
  carrier := {M | M 0 0 = 0 ∧ M 0 1 = 0 ∧ M 0 2 = 0 ∧ M 1 0 = 0 ∧ M 2 0 = 0}
  zero_mem' := by simp
  add_mem' := by
    rintro M N ⟨h1, h2, h3, h4, h5⟩ ⟨k1, k2, k3, k4, k5⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [Matrix.add_apply, *]
  smul_mem' := by
    rintro c M ⟨h1, h2, h3, h4, h5⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [Matrix.smul_apply, *]

/-- `K_{A'} = {[[0,0,a],[0,0,b],[0,c,d]]}`. -/
def KAp : Submodule K (Matrix (Fin 3) (Fin 3) K) where
  carrier := {M | M 0 0 = 0 ∧ M 0 1 = 0 ∧ M 1 0 = 0 ∧ M 1 1 = 0 ∧ M 2 0 = 0}
  zero_mem' := by simp
  add_mem' := by
    rintro M N ⟨h1, h2, h3, h4, h5⟩ ⟨k1, k2, k3, k4, k5⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [Matrix.add_apply, *]
  smul_mem' := by
    rintro c M ⟨h1, h2, h3, h4, h5⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [Matrix.smul_apply, *]

/-- `K_{A''} = K_{A'}^T`. -/
noncomputable def KApp : Submodule K (Matrix (Fin 3) (Fin 3) K) :=
  KAp.map (transpose3 (K := K)).toLinearMap

/-- `K_B = {[[0,b,c],[d,0,0],[g,0,0]]}`. -/
def KB : Submodule K (Matrix (Fin 3) (Fin 3) K) where
  carrier := {M | M 0 0 = 0 ∧ M 1 1 = 0 ∧ M 1 2 = 0 ∧ M 2 1 = 0 ∧ M 2 2 = 0}
  zero_mem' := by simp
  add_mem' := by
    rintro M N ⟨h1, h2, h3, h4, h5⟩ ⟨k1, k2, k3, k4, k5⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [Matrix.add_apply, *]
  smul_mem' := by
    rintro c M ⟨h1, h2, h3, h4, h5⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [Matrix.smul_apply, *]

/-- `K_C = {[[0,a,0],[a,b,c],[0,d,0]]}`. -/
def KC : Submodule K (Matrix (Fin 3) (Fin 3) K) where
  carrier := {M | M 0 0 = 0 ∧ M 0 2 = 0 ∧ M 2 0 = 0 ∧ M 2 2 = 0 ∧ M 0 1 = M 1 0}
  zero_mem' := by simp
  add_mem' := by
    rintro M N ⟨h1, h2, h3, h4, h5⟩ ⟨k1, k2, k3, k4, k5⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [Matrix.add_apply, *]
  smul_mem' := by
    rintro c M ⟨h1, h2, h3, h4, h5⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [Matrix.smul_apply, *]

lemma KA_transpose : KA.map (transpose3 (K := K)).toLinearMap = KA := by
  ext M
  constructor
  · rintro ⟨N, hN, rfl⟩
    rcases hN with ⟨h1, h2, h3, h4, h5⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [Matrix.transpose_apply, *]
  · intro hM
    refine ⟨transpose3 (K := K) M, ?_, ?_⟩
    · rcases hM with ⟨h1, h2, h3, h4, h5⟩
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [Matrix.transpose_apply, *]
    · exact transpose3_transpose3 (K := K) M

lemma KB_transpose : KB.map (transpose3 (K := K)).toLinearMap = KB := by
  ext M
  constructor
  · rintro ⟨N, hN, rfl⟩
    rcases hN with ⟨h1, h2, h3, h4, h5⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [Matrix.transpose_apply, *]
  · intro hM
    refine ⟨transpose3 (K := K) M, ?_, ?_⟩
    · rcases hM with ⟨h1, h2, h3, h4, h5⟩
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [Matrix.transpose_apply, *]
    · exact transpose3_transpose3 (K := K) M

lemma KC_transpose : KC.map (transpose3 (K := K)).toLinearMap = KC := by
  ext M
  constructor
  · rintro ⟨N, hN, rfl⟩
    rcases hN with ⟨h1, h2, h3, h4, h5⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [Matrix.transpose_apply, *]
  · intro hM
    refine ⟨transpose3 (K := K) M, ?_, ?_⟩
    · rcases hM with ⟨h1, h2, h3, h4, h5⟩
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [Matrix.transpose_apply, *]
    · exact transpose3_transpose3 (K := K) M

lemma KAp_transpose : KAp.map (transpose3 (K := K)).toLinearMap = KApp := rfl

lemma KApp_transpose : KApp.map (transpose3 (K := K)).toLinearMap = KAp := by
  ext M
  constructor
  · rintro ⟨N, hN, rfl⟩
    rcases hN with ⟨P, hP, hPN⟩
    change transpose3 (K := K) P = N at hPN
    have hNP : transpose3 (K := K) N = P := by
      rw [← hPN]
      exact transpose3_transpose3 (K := K) P
    change transpose3 (K := K) N ∈ KAp
    rw [hNP]
    exact hP
  · intro hM
    refine ⟨transpose3 (K := K) M, ?_, ?_⟩
    · exact ⟨M, hM, rfl⟩
    · exact transpose3_transpose3 (K := K) M

/-! ### Dimensions of the five normal forms -/

section Dimensions

variable {K : Type*} [Field K]

noncomputable def coordKA : KA (K := K) →ₗ[K] (Fin 4 → K) where
  toFun M := ![M.1 1 1, M.1 1 2, M.1 2 1, M.1 2 2]
  map_add' M N := by ext i; fin_cases i <;> simp [Matrix.add_apply]
  map_smul' c M := by ext i; fin_cases i <;> simp [Matrix.smul_apply]

lemma coordKA_bijective : Function.Bijective (coordKA (K := K)) := by
  constructor
  · intro M N h
    apply Subtype.ext
    have h0 := congrArg (fun f : Fin 4 → K => f 0) h
    have h1 := congrArg (fun f : Fin 4 → K => f 1) h
    have h2 := congrArg (fun f : Fin 4 → K => f 2) h
    have h3 := congrArg (fun f : Fin 4 → K => f 3) h
    simp [coordKA] at h0 h1 h2 h3
    have hM := M.2
    have hN := N.2
    ext i j
    fin_cases i <;> fin_cases j <;> simp_all [KA]
  · intro f
    refine ⟨⟨!![0, 0, 0; 0, f 0, f 1; 0, f 2, f 3], ?_⟩, ?_⟩
    · simp [KA]
    · ext i
      fin_cases i <;> simp [coordKA]

noncomputable def equivKA : KA (K := K) ≃ₗ[K] (Fin 4 → K) :=
  LinearEquiv.ofBijective (coordKA (K := K)) coordKA_bijective

theorem finrank_KA : Module.finrank K (KA (K := K)) = 4 := by
  calc Module.finrank K (KA (K := K)) = Module.finrank K (Fin 4 → K) :=
        LinearEquiv.finrank_eq (equivKA (K := K))
    _ = 4 := by simp

noncomputable def coordKAp : KAp (K := K) →ₗ[K] (Fin 4 → K) where
  toFun M := ![M.1 0 2, M.1 1 2, M.1 2 1, M.1 2 2]
  map_add' M N := by ext i; fin_cases i <;> simp [Matrix.add_apply]
  map_smul' c M := by ext i; fin_cases i <;> simp [Matrix.smul_apply]

lemma coordKAp_bijective : Function.Bijective (coordKAp (K := K)) := by
  constructor
  · intro M N h
    apply Subtype.ext
    have h0 := congrArg (fun f : Fin 4 → K => f 0) h
    have h1 := congrArg (fun f : Fin 4 → K => f 1) h
    have h2 := congrArg (fun f : Fin 4 → K => f 2) h
    have h3 := congrArg (fun f : Fin 4 → K => f 3) h
    simp [coordKAp] at h0 h1 h2 h3
    have hM := M.2
    have hN := N.2
    ext i j
    fin_cases i <;> fin_cases j <;> simp_all [KAp]
  · intro f
    refine ⟨⟨!![0, 0, f 0; 0, 0, f 1; 0, f 2, f 3], ?_⟩, ?_⟩
    · simp [KAp]
    · ext i
      fin_cases i <;> simp [coordKAp]

noncomputable def equivKAp : KAp (K := K) ≃ₗ[K] (Fin 4 → K) :=
  LinearEquiv.ofBijective (coordKAp (K := K)) coordKAp_bijective

theorem finrank_KAp : Module.finrank K (KAp (K := K)) = 4 := by
  calc Module.finrank K (KAp (K := K)) = Module.finrank K (Fin 4 → K) :=
        LinearEquiv.finrank_eq (equivKAp (K := K))
    _ = 4 := by simp

theorem finrank_KApp : Module.finrank K (KApp (K := K)) = 4 := by
  have hmap : KApp (K := K) = KAp.map (transpose3 (K := K)).toLinearMap := rfl
  rw [hmap]
  rw [LinearEquiv.finrank_map_eq (transpose3 (K := K)) (KAp (K := K))]
  exact finrank_KAp (K := K)

noncomputable def coordKB : KB (K := K) →ₗ[K] (Fin 4 → K) where
  toFun M := ![M.1 0 1, M.1 0 2, M.1 1 0, M.1 2 0]
  map_add' M N := by ext i; fin_cases i <;> simp [Matrix.add_apply]
  map_smul' c M := by ext i; fin_cases i <;> simp [Matrix.smul_apply]

lemma coordKB_bijective : Function.Bijective (coordKB (K := K)) := by
  constructor
  · intro M N h
    apply Subtype.ext
    have h0 := congrArg (fun f : Fin 4 → K => f 0) h
    have h1 := congrArg (fun f : Fin 4 → K => f 1) h
    have h2 := congrArg (fun f : Fin 4 → K => f 2) h
    have h3 := congrArg (fun f : Fin 4 → K => f 3) h
    simp [coordKB] at h0 h1 h2 h3
    have hM := M.2
    have hN := N.2
    ext i j
    fin_cases i <;> fin_cases j <;> simp_all [KB]
  · intro f
    refine ⟨⟨!![0, f 0, f 1; f 2, 0, 0; f 3, 0, 0], ?_⟩, ?_⟩
    · simp [KB]
    · ext i
      fin_cases i <;> simp [coordKB]

noncomputable def equivKB : KB (K := K) ≃ₗ[K] (Fin 4 → K) :=
  LinearEquiv.ofBijective (coordKB (K := K)) coordKB_bijective

theorem finrank_KB : Module.finrank K (KB (K := K)) = 4 := by
  calc Module.finrank K (KB (K := K)) = Module.finrank K (Fin 4 → K) :=
        LinearEquiv.finrank_eq (equivKB (K := K))
    _ = 4 := by simp

noncomputable def coordKC : KC (K := K) →ₗ[K] (Fin 4 → K) where
  toFun M := ![M.1 0 1, M.1 1 1, M.1 1 2, M.1 2 1]
  map_add' M N := by ext i; fin_cases i <;> simp [Matrix.add_apply]
  map_smul' c M := by ext i; fin_cases i <;> simp [Matrix.smul_apply]

lemma coordKC_bijective : Function.Bijective (coordKC (K := K)) := by
  constructor
  · intro M N h
    apply Subtype.ext
    have h0 := congrArg (fun f : Fin 4 → K => f 0) h
    have h1 := congrArg (fun f : Fin 4 → K => f 1) h
    have h2 := congrArg (fun f : Fin 4 → K => f 2) h
    have h3 := congrArg (fun f : Fin 4 → K => f 3) h
    simp [coordKC] at h0 h1 h2 h3
    have hM := M.2
    have hN := N.2
    ext i j
    fin_cases i <;> fin_cases j <;> simp_all [KC]
  · intro f
    refine ⟨⟨!![0, f 0, 0; f 0, f 1, f 2; 0, f 3, 0], ?_⟩, ?_⟩
    · simp [KC]
    · ext i
      fin_cases i <;> simp [coordKC]

noncomputable def equivKC : KC (K := K) ≃ₗ[K] (Fin 4 → K) :=
  LinearEquiv.ofBijective (coordKC (K := K)) coordKC_bijective

theorem finrank_KC : Module.finrank K (KC (K := K)) = 4 := by
  calc Module.finrank K (KC (K := K)) = Module.finrank K (Fin 4 → K) :=
        LinearEquiv.finrank_eq (equivKC (K := K))
    _ = 4 := by simp

end Dimensions


/-! ### Matrix-space affine rank avoidance and transpose invariance -/

section MatrixAvoidance

variable {K : Type*} [Field K]

lemma rank_transpose3 (M : Matrix (Fin 3) (Fin 3) K) :
    Matrix.rank (transpose3 (K := K) M) = Matrix.rank M := by
  simpa [transpose3] using Matrix.rank_transpose (R := K) M

lemma transpose3_symm_eq (M : Matrix (Fin 3) (Fin 3) K) :
    (transpose3 (K := K)).symm M = transpose3 (K := K) M := by
  apply (transpose3 (K := K)).injective
  simp [transpose3_transpose3]

lemma rank_transpose3_symm (M : Matrix (Fin 3) (Fin 3) K) :
    Matrix.rank ((transpose3 (K := K)).symm M) = Matrix.rank M := by
  rw [transpose3_symm_eq M]
  exact rank_transpose3 M

/-- A coset `v + W` in a subspace `V ≤ M₃(K)` has every matrix of rank ≥ 3. -/
def AvoidsMat (V : Submodule K (Matrix (Fin 3) (Fin 3) K))
    (v : Matrix (Fin 3) (Fin 3) K)
    (W : Submodule K (Matrix (Fin 3) (Fin 3) K)) : Prop :=
  W ≤ V ∧ v ∈ V ∧ ∀ w ∈ W, 2 < Matrix.rank (v + w)

/-- Maximal affine dimension of a rank-≥3 affine subspace of `V`. -/
noncomputable def mAvoidMat (V : Submodule K (Matrix (Fin 3) (Fin 3) K)) : ℕ :=
  sSup { d : ℕ | ∃ (W : Submodule K (Matrix (Fin 3) (Fin 3) K))
      (v : Matrix (Fin 3) (Fin 3) K),
      AvoidsMat V v W ∧ Module.finrank K W = d }

theorem mAvoidMat_transpose (V : Submodule K (Matrix (Fin 3) (Fin 3) K)) :
    mAvoidMat (V.map (transpose3 (K := K)).toLinearMap) = mAvoidMat V := by
  have hset : { d : ℕ | ∃ (W : Submodule K (Matrix (Fin 3) (Fin 3) K))
      (v : Matrix (Fin 3) (Fin 3) K),
      AvoidsMat (V.map (transpose3 (K := K)).toLinearMap) v W ∧
        Module.finrank K W = d } =
      { d : ℕ | ∃ (W : Submodule K (Matrix (Fin 3) (Fin 3) K))
      (v : Matrix (Fin 3) (Fin 3) K),
      AvoidsMat V v W ∧ Module.finrank K W = d } := by
    ext d
    constructor
    · rintro ⟨W, v, ⟨hW, hv, hav⟩, hdim⟩
      refine ⟨W.map ((transpose3 (K := K)).symm).toLinearMap,
        (transpose3 (K := K)).symm v, ⟨?_, ?_, ?_⟩, ?_⟩
      · intro w hw
        rw [Submodule.mem_map] at hw
        obtain ⟨w₀, hw₀, rfl⟩ := hw
        have hmem := hW hw₀
        rw [Submodule.mem_map] at hmem
        obtain ⟨u, hu, hru⟩ := hmem
        have hwEq : ((transpose3 (K := K)).symm.toLinearMap) w₀ = u := by
          apply (transpose3 (K := K)).injective
          simpa [transpose3] using hru.symm
        simpa [hwEq] using hu
      · have hmem := hv
        rw [Submodule.mem_map] at hmem
        obtain ⟨u, hu, hru⟩ := hmem
        have hvEq : (transpose3 (K := K)).symm v = u := by
          apply (transpose3 (K := K)).injective
          simpa [transpose3] using hru.symm
        rw [hvEq]
        exact hu
      · intro w hw
        rw [Submodule.mem_map] at hw
        obtain ⟨w₀, hw₀, rfl⟩ := hw
        change 2 < Matrix.rank
          (((transpose3 (K := K)).symm.toLinearMap) v +
            ((transpose3 (K := K)).symm.toLinearMap) w₀)
        let e := transpose3 (K := K)
        have hsum : e.symm.toLinearMap (v + w₀) =
            e.symm.toLinearMap v + e.symm.toLinearMap w₀ := map_add _ _ _
        rw [← hsum]
        rw [show Matrix.rank (e.symm.toLinearMap (v + w₀)) =
            Matrix.rank (v + w₀) from ?_]
        · exact hav w₀ hw₀
        · simpa [e, LinearEquiv.coe_toLinearMap] using
            rank_transpose3_symm (K := K) (v + w₀)
      · rw [LinearEquiv.finrank_map_eq (transpose3 (K := K)).symm W, hdim]
    · rintro ⟨W, v, ⟨hW, hv, hav⟩, hdim⟩
      refine ⟨W.map (transpose3 (K := K)).toLinearMap, transpose3 (K := K) v,
        ⟨?_, ?_, ?_⟩, ?_⟩
      · intro w hw
        rw [Submodule.mem_map] at hw
        obtain ⟨w₀, hw₀, rfl⟩ := hw
        exact Submodule.mem_map.mpr ⟨w₀, hW hw₀, rfl⟩
      · exact Submodule.mem_map.mpr ⟨v, hv, rfl⟩
      · intro w hw
        rw [Submodule.mem_map] at hw
        obtain ⟨w₀, hw₀, rfl⟩ := hw
        change 2 < Matrix.rank
          (((transpose3 (K := K)).toLinearMap) v +
            ((transpose3 (K := K)).toLinearMap) w₀)
        let e := transpose3 (K := K)
        have hsum : e.toLinearMap (v + w₀) =
            e.toLinearMap v + e.toLinearMap w₀ := map_add _ _ _
        rw [← hsum]
        rw [show Matrix.rank (e.toLinearMap (v + w₀)) =
            Matrix.rank (v + w₀) from ?_]
        · exact hav w₀ hw₀
        · simpa [e, transpose3] using Matrix.rank_transpose (R := K) (v + w₀)
      · rw [LinearEquiv.finrank_map_eq (transpose3 (K := K)) W, hdim]
  unfold mAvoidMat
  rw [hset]

end MatrixAvoidance

end MatrixNormalForms

end Zpd
