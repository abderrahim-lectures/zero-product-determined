import Mathlib
import Research.Zpd.NonunitalBase

open scoped TensorProduct
open LinearMap BigOperators
open Research.Zpd ZpdPapers

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

universe uR


/-!
# Peirce decomposition helpers

For a nonunital associative `K`-algebra `A` and an idempotent `e : A`, this
module defines the four Peirce subspaces

* `A11 e = {x | e x = x, x e = x}`,
* `A12 e = {x | e x = x, x e = 0}`,
* `A21 e = {x | e x = 0, x e = x}`,
* `A22 e = {x | e x = 0, x e = 0}`,

proves the Peirce decomposition `x = x11 + x12 + x21 + x22` with explicit
components, and proves the Peirce multiplication rule
`A_ij * A_kl ⊆ δ_{jk} A_il`.  These are the algebraic prerequisites for the
Peirce arguments in `thm:general-bounds` (item 10 of
`zpd-minimal-nonunital.tex`).  The characterizations only use multiplication
inside `A`, so no unitization is needed.
-/

namespace Zpd.PaperMinimalNonunital.Peirce

section BasicIdem

variable {A : Type*} [NonUnitalRing A]

/-- Idempotence of `e`. -/
def IsIdem (e : A) : Prop := e * e = e

lemma idem_mul_mul {e : A} (he : IsIdem e) (y : A) : e * (e * y) = e * y := by
  rw [← mul_assoc, he]

lemma mul_mul_idem {e : A} (he : IsIdem e) (y : A) : y * e * e = y * e := by
  rw [mul_assoc, he]

end BasicIdem

section PeirceSpace

variable {K A : Type*} [Field K] [NonUnitalRing A] [Module K A]
  [IsScalarTower K A A] [SMulCommClass K A A]

/-- The `(1,1)` Peirce corner `e A e`. -/
def A11 (e : A) : Submodule K A where
  carrier := {x : A | e * x = x ∧ x * e = x}
  zero_mem' := by
    change e * (0 : A) = 0 ∧ (0 : A) * e = 0
    exact ⟨mul_zero e, zero_mul e⟩
  add_mem' := by
    rintro x y ⟨hx1, hx2⟩ ⟨hy1, hy2⟩
    change e * (x + y) = x + y ∧ (x + y) * e = x + y
    exact ⟨by rw [mul_add, hx1, hy1], by rw [add_mul, hx2, hy2]⟩
  smul_mem' := by
    rintro c x ⟨hx1, hx2⟩
    change e * (c • x) = c • x ∧ (c • x) * e = c • x
    constructor
    · rw [show e * (c • x) = c • (e * x) from (SMulCommClass.smul_comm c e x).symm, hx1]
    · rw [show (c • x) * e = c • (x * e) from IsScalarTower.smul_assoc c x e, hx2]

/-- The `(1,2)` Peirce corner `e A (1-e)`. -/
def A12 (e : A) : Submodule K A where
  carrier := {x : A | e * x = x ∧ x * e = 0}
  zero_mem' := by
    change e * (0 : A) = 0 ∧ (0 : A) * e = 0
    exact ⟨mul_zero e, zero_mul e⟩
  add_mem' := by
    rintro x y ⟨hx1, hx2⟩ ⟨hy1, hy2⟩
    change e * (x + y) = x + y ∧ (x + y) * e = 0
    exact ⟨by rw [mul_add, hx1, hy1], by rw [add_mul, hx2, hy2, add_zero]⟩
  smul_mem' := by
    rintro c x ⟨hx1, hx2⟩
    change e * (c • x) = c • x ∧ (c • x) * e = 0
    constructor
    · rw [show e * (c • x) = c • (e * x) from (SMulCommClass.smul_comm c e x).symm, hx1]
    · rw [show (c • x) * e = c • (x * e) from IsScalarTower.smul_assoc c x e, hx2, smul_zero]

/-- The `(2,1)` Peirce corner `(1-e) A e`. -/
def A21 (e : A) : Submodule K A where
  carrier := {x : A | e * x = 0 ∧ x * e = x}
  zero_mem' := by
    change e * (0 : A) = 0 ∧ (0 : A) * e = 0
    exact ⟨mul_zero e, zero_mul e⟩
  add_mem' := by
    rintro x y ⟨hx1, hx2⟩ ⟨hy1, hy2⟩
    change e * (x + y) = 0 ∧ (x + y) * e = x + y
    exact ⟨by rw [mul_add, hx1, hy1, add_zero], by rw [add_mul, hx2, hy2]⟩
  smul_mem' := by
    rintro c x ⟨hx1, hx2⟩
    change e * (c • x) = 0 ∧ (c • x) * e = c • x
    constructor
    · rw [show e * (c • x) = c • (e * x) from (SMulCommClass.smul_comm c e x).symm, hx1, smul_zero]
    · rw [show (c • x) * e = c • (x * e) from IsScalarTower.smul_assoc c x e, hx2]

/-- The `(2,2)` Peirce corner `(1-e) A (1-e)`. -/
def A22 (e : A) : Submodule K A where
  carrier := {x : A | e * x = 0 ∧ x * e = 0}
  zero_mem' := by
    change e * (0 : A) = 0 ∧ (0 : A) * e = 0
    exact ⟨mul_zero e, zero_mul e⟩
  add_mem' := by
    rintro x y ⟨hx1, hx2⟩ ⟨hy1, hy2⟩
    change e * (x + y) = 0 ∧ (x + y) * e = 0
    exact ⟨by rw [mul_add, hx1, hy1, add_zero], by rw [add_mul, hx2, hy2, add_zero]⟩
  smul_mem' := by
    rintro c x ⟨hx1, hx2⟩
    change e * (c • x) = 0 ∧ (c • x) * e = 0
    constructor
    · rw [show e * (c • x) = c • (e * x) from (SMulCommClass.smul_comm c e x).symm, hx1, smul_zero]
    · rw [show (c • x) * e = c • (x * e) from IsScalarTower.smul_assoc c x e, hx2, smul_zero]

@[simp] lemma mem_A11 {e x : A} :
    x ∈ A11 (K := K) e ↔ e * x = x ∧ x * e = x := Iff.rfl

@[simp] lemma mem_A12 {e x : A} :
    x ∈ A12 (K := K) e ↔ e * x = x ∧ x * e = 0 := Iff.rfl

@[simp] lemma mem_A21 {e x : A} :
    x ∈ A21 (K := K) e ↔ e * x = 0 ∧ x * e = x := Iff.rfl

@[simp] lemma mem_A22 {e x : A} :
    x ∈ A22 (K := K) e ↔ e * x = 0 ∧ x * e = 0 := Iff.rfl

/-- Explicit `(1,1)` Peirce component of `x`. -/
def peirce11 (e x : A) : A := e * x * e
/-- Explicit `(1,2)` Peirce component of `x`. -/
def peirce12 (e x : A) : A := e * x - e * x * e
/-- Explicit `(2,1)` Peirce component of `x`. -/
def peirce21 (e x : A) : A := x * e - e * x * e
/-- Explicit `(2,2)` Peirce component of `x`. -/
def peirce22 (e x : A) : A := x - e * x - x * e + e * x * e

lemma peirce11_mem {e : A} (he : IsIdem e) (x : A) :
    peirce11 e x ∈ A11 (K := K) e := by
  rw [mem_A11 (K := K)]
  constructor
  · dsimp only [peirce11]
    simp only [mul_assoc, idem_mul_mul he]
  · dsimp only [peirce11]
    simp only [mul_assoc, mul_mul_idem he]

lemma peirce12_mem {e : A} (he : IsIdem e) (x : A) :
    peirce12 e x ∈ A12 (K := K) e := by
  rw [mem_A12 (K := K)]
  constructor
  · dsimp only [peirce12]
    simp only [mul_sub, mul_assoc, idem_mul_mul he]
  · dsimp only [peirce12]
    simp only [sub_mul, mul_assoc, mul_mul_idem he, sub_self]

lemma peirce21_mem {e : A} (he : IsIdem e) (x : A) :
    peirce21 e x ∈ A21 (K := K) e := by
  rw [mem_A21 (K := K)]
  constructor
  · dsimp only [peirce21]
    simp only [mul_sub, mul_assoc, idem_mul_mul he, sub_self]
  · dsimp only [peirce21]
    simp only [sub_mul, mul_assoc, mul_mul_idem he]

lemma peirce22_mem {e : A} (he : IsIdem e) (x : A) :
    peirce22 e x ∈ A22 (K := K) e := by
  rw [mem_A22 (K := K)]
  constructor
  · dsimp only [peirce22]
    simp only [mul_add, mul_sub, mul_assoc, idem_mul_mul he]
    noncomm_ring
  · dsimp only [peirce22]
    simp only [add_mul, sub_mul, mul_assoc, mul_mul_idem he]
    noncomm_ring

lemma peirce_decomp (e x : A) :
    x = peirce11 e x + peirce12 e x + peirce21 e x + peirce22 e x := by
  dsimp only [peirce11, peirce12, peirce21, peirce22]
  noncomm_ring

/-- Every element of `A` is a sum of four Peirce components. -/
lemma peirce_mem_sup {e : A} (he : IsIdem e) (x : A) :
    x ∈ A11 (K := K) e ⊔ A12 (K := K) e ⊔
      A21 (K := K) e ⊔ A22 (K := K) e := by
  have h := peirce_decomp e x
  rw [h]
  set S : Submodule K A := A11 (K := K) e ⊔ A12 (K := K) e ⊔
    A21 (K := K) e ⊔ A22 (K := K) e
  have h11 : peirce11 e x ∈ S :=
    Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.mem_sup_left
      (peirce11_mem (K := K) (e := e) he x)))
  have h12 : peirce12 e x ∈ S :=
    Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.mem_sup_right
      (peirce12_mem (K := K) (e := e) he x)))
  have h21 : peirce21 e x ∈ S :=
    Submodule.mem_sup_left (Submodule.mem_sup_right
      (peirce21_mem (K := K) (e := e) he x))
  have h22 : peirce22 e x ∈ S :=
    Submodule.mem_sup_right (peirce22_mem (K := K) (e := e) he x)
  exact Submodule.add_mem S
    (Submodule.add_mem S (Submodule.add_mem S h11 h12) h21) h22

lemma peirce_sup_eq_top {e : A} (he : IsIdem e) :
    A11 (K := K) e ⊔ A12 (K := K) e ⊔
      A21 (K := K) e ⊔ A22 (K := K) e = ⊤ := by
  apply eq_top_iff.mpr
  intro x _
  exact peirce_mem_sup (K := K) he x

end PeirceSpace

/-! ## Peirce multiplication -/

section PeirceMul

variable {K A : Type*} [Field K] [NonUnitalRing A] [Module K A]
  [IsScalarTower K A A] [SMulCommClass K A A]

/-- Left Peirce identity on the first factor of a product. -/
lemma mul_mem_A11_of_left_idem {e x y : A} (hx : e * x = x) (hy : y * e = y) :
    x * y ∈ A11 (K := K) e := by
  rw [mem_A11]
  exact ⟨by rw [← mul_assoc, hx], by rw [mul_assoc, hy]⟩

/-- Left Peirce identity and right Peirce zero on the product. -/
lemma mul_mem_A12_of_left_idem_right_zero {e x y : A}
    (hx : e * x = x) (hy : y * e = 0) :
    x * y ∈ A12 (K := K) e := by
  rw [mem_A12]
  exact ⟨by rw [← mul_assoc, hx], by rw [mul_assoc, hy, mul_zero]⟩

/-- Left Peirce zero and right Peirce identity on the product. -/
lemma mul_mem_A21_of_left_zero_right_idem {e x y : A}
    (hx : e * x = 0) (hy : y * e = y) :
    x * y ∈ A21 (K := K) e := by
  rw [mem_A21]
  exact ⟨by rw [← mul_assoc, hx, zero_mul], by rw [mul_assoc, hy]⟩

/-- Both Peirce actions on the product are zero. -/
lemma mul_mem_A22_of_left_zero_right_zero {e x y : A}
    (hx : e * x = 0) (hy : y * e = 0) :
    x * y ∈ A22 (K := K) e := by
  rw [mem_A22]
  exact ⟨by rw [← mul_assoc, hx, zero_mul], by rw [mul_assoc, hy, mul_zero]⟩

/-- Vanishing of the `(1, j)`–`(k, l)` product when the right index of the
first factor is `1` and the left index of the second is `2`. -/
lemma mul_eq_zero_of_right_idem_left_zero {e x y : A}
    (hx : x * e = x) (hy : e * y = 0) : x * y = 0 := by
  calc x * y = (x * e) * y := by rw [hx]
    _ = x * (e * y) := by rw [mul_assoc]
    _ = 0 := by rw [hy, mul_zero]

/-- Vanishing of a product when the right index of the first factor is `2`
and the left index of the second is `1`. -/
lemma mul_eq_zero_of_right_zero_left_idem {e x y : A}
    (hx : x * e = 0) (hy : e * y = y) : x * y = 0 := by
  calc x * y = x * (e * y) := by rw [hy]
    _ = (x * e) * y := by rw [mul_assoc]
    _ = 0 := by rw [hx, zero_mul]

lemma A11_mul_A11 {e x y : A} (hx : x ∈ A11 (K := K) e)
    (hy : y ∈ A11 (K := K) e) : x * y ∈ A11 (K := K) e := by
  rw [mem_A11] at hx hy ⊢
  exact mul_mem_A11_of_left_idem (K := K) hx.1 hy.2

lemma A11_mul_A12 {e x y : A} (hx : x ∈ A11 (K := K) e)
    (hy : y ∈ A12 (K := K) e) : x * y ∈ A12 (K := K) e := by
  rw [mem_A11] at hx
  rw [mem_A12] at hy ⊢
  exact mul_mem_A12_of_left_idem_right_zero (K := K) hx.1 hy.2

lemma A11_mul_A21 {e x y : A} (hx : x ∈ A11 (K := K) e)
    (hy : y ∈ A21 (K := K) e) : x * y = 0 := by
  rw [mem_A11] at hx
  rw [mem_A21] at hy
  exact mul_eq_zero_of_right_idem_left_zero hx.2 hy.1

lemma A11_mul_A22 {e x y : A} (hx : x ∈ A11 (K := K) e)
    (hy : y ∈ A22 (K := K) e) : x * y = 0 := by
  rw [mem_A11] at hx
  rw [mem_A22] at hy
  exact mul_eq_zero_of_right_idem_left_zero hx.2 hy.1

lemma A12_mul_A11 {e x y : A} (hx : x ∈ A12 (K := K) e)
    (hy : y ∈ A11 (K := K) e) : x * y = 0 := by
  rw [mem_A12] at hx
  rw [mem_A11] at hy
  exact mul_eq_zero_of_right_zero_left_idem hx.2 hy.1

lemma A12_mul_A12 {e x y : A} (hx : x ∈ A12 (K := K) e)
    (hy : y ∈ A12 (K := K) e) : x * y = 0 := by
  rw [mem_A12] at hx
  rw [mem_A12] at hy
  exact mul_eq_zero_of_right_zero_left_idem hx.2 hy.1

lemma A12_mul_A21 {e x y : A} (hx : x ∈ A12 (K := K) e)
    (hy : y ∈ A21 (K := K) e) : x * y ∈ A11 (K := K) e := by
  rw [mem_A12] at hx
  rw [mem_A21] at hy
  exact mul_mem_A11_of_left_idem (K := K) hx.1 hy.2

lemma A12_mul_A22 {e x y : A} (hx : x ∈ A12 (K := K) e)
    (hy : y ∈ A22 (K := K) e) : x * y ∈ A12 (K := K) e := by
  rw [mem_A12] at hx
  rw [mem_A22] at hy
  exact mul_mem_A12_of_left_idem_right_zero (K := K) hx.1 hy.2

lemma A21_mul_A11 {e x y : A} (hx : x ∈ A21 (K := K) e)
    (hy : y ∈ A11 (K := K) e) : x * y ∈ A21 (K := K) e := by
  rw [mem_A21] at hx
  rw [mem_A11] at hy
  exact mul_mem_A21_of_left_zero_right_idem (K := K) hx.1 hy.2

lemma A21_mul_A12 {e x y : A} (hx : x ∈ A21 (K := K) e)
    (hy : y ∈ A12 (K := K) e) : x * y ∈ A22 (K := K) e := by
  rw [mem_A21] at hx
  rw [mem_A12] at hy
  exact mul_mem_A22_of_left_zero_right_zero (K := K) hx.1 hy.2

lemma A21_mul_A21 {e x y : A} (hx : x ∈ A21 (K := K) e)
    (hy : y ∈ A21 (K := K) e) : x * y = 0 := by
  rw [mem_A21] at hx
  rw [mem_A21] at hy
  exact mul_eq_zero_of_right_idem_left_zero hx.2 hy.1

lemma A21_mul_A22 {e x y : A} (hx : x ∈ A21 (K := K) e)
    (hy : y ∈ A22 (K := K) e) : x * y = 0 := by
  rw [mem_A21] at hx
  rw [mem_A22] at hy
  exact mul_eq_zero_of_right_idem_left_zero hx.2 hy.1

lemma A22_mul_A11 {e x y : A} (hx : x ∈ A22 (K := K) e)
    (hy : y ∈ A11 (K := K) e) : x * y = 0 := by
  rw [mem_A22] at hx
  rw [mem_A11] at hy
  exact mul_eq_zero_of_right_zero_left_idem hx.2 hy.1

lemma A22_mul_A12 {e x y : A} (hx : x ∈ A22 (K := K) e)
    (hy : y ∈ A12 (K := K) e) : x * y = 0 := by
  rw [mem_A22] at hx
  rw [mem_A12] at hy
  exact mul_eq_zero_of_right_zero_left_idem hx.2 hy.1

lemma A22_mul_A21 {e x y : A} (hx : x ∈ A22 (K := K) e)
    (hy : y ∈ A21 (K := K) e) : x * y ∈ A21 (K := K) e := by
  rw [mem_A22] at hx
  rw [mem_A21] at hy
  exact mul_mem_A21_of_left_zero_right_idem (K := K) hx.1 hy.2

lemma A22_mul_A22 {e x y : A} (hx : x ∈ A22 (K := K) e)
    (hy : y ∈ A22 (K := K) e) : x * y ∈ A22 (K := K) e := by
  rw [mem_A22] at hx
  rw [mem_A22] at hy
  exact mul_mem_A22_of_left_zero_right_zero (K := K) hx.1 hy.2

end PeirceMul


end Zpd.PaperMinimalNonunital.Peirce


/-!
# The `R_2`-form duality

This module formalizes the elementary duality between the proper inclusion
`R_2(A) ⊊ ker m_A` and the existence of a non-factorized bilinear form
`satisfying conditions (4.3), (4.4) and (4.5) of the paper
`zpd-minimal-nonunital.tex`.  These are the two-sided forms used in the
proof of `thm:general-bounds` (item 10).
-/

open scoped TensorProduct
open LinearMap BigOperators
open Research.Zpd ZpdPapers

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Zpd.PaperMinimalNonunital.R2Form

section R2Form

variable {K A : Type*} [Field K] [NonUnitalRing A] [Module K A]
  [IsScalarTower K A A] [SMulCommClass K A A]

/-- A bilinear form satisfying the three conditions (4.3), (4.4), (4.5). -/
def IsR2Form (B : A →ₗ[K] A →ₗ[K] K) : Prop :=
  (∀ x y : A, x * y = 0 → B x y = 0) ∧
  (∀ x y u v : A, x * y + u * v = 0 → B x y + B u v = 0) ∧
  (∀ x y z : A, B (x * y) z = B x (y * z))

/-- A factorized form is of the shape `B(x,y) = η(xy)` for a linear form `η`. -/
def IsFactorized (B : A →ₗ[K] A →ₗ[K] K) : Prop :=
  ∃ η : A →ₗ[K] K, ∀ x y : A, B x y = η (x * y)

/-- The linear functional on `A ⊗ A` associated with a bilinear form `B`. -/
noncomputable abbrev Blin (B : A →ₗ[K] A →ₗ[K] K) : A ⊗[K] A →ₗ[K] K :=
  TensorProduct.lift B

@[simp] lemma Blin_tmul (B : A →ₗ[K] A →ₗ[K] K) (x y : A) :
    Blin B (x ⊗ₜ[K] y) = B x y := rfl

/-- `x ⊗ y + u ⊗ v` lies in `R_2(A)` whenever `xy + uv = 0`. -/
lemma tmul_add_tmul_mem_Rn_two {x y u v : A} (h : x * y + u * v = 0) :
    x ⊗ₜ[K] y + u ⊗ₜ[K] v ∈ Rn (K := K) (A := A) 2 := by
  have hprod : ∑ j : Fin 2, (![x, u] j) * (![y, v] j) = 0 := by
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact h
  have hsum : (∑ j : Fin 2, (![x, u] j) ⊗ₜ[K] (![y, v] j)) =
      x ⊗ₜ[K] y + u ⊗ₜ[K] v := by
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [← hsum]
  exact Submodule.subset_span ⟨2, le_rfl, ![x, u], ![y, v], hprod, rfl⟩

/-- `(xy) ⊗ z - x ⊗ (yz)` lies in `R_2(A)`. -/
lemma assoc_tensor_sub_mem_Rn_two (x y z : A) :
    (x * y) ⊗ₜ[K] z - x ⊗ₜ[K] (y * z) ∈ Rn (K := K) (A := A) 2 := by
  have h : (x * y) * z + (-x) * (y * z) = 0 := by
    rw [neg_mul, mul_assoc]
    exact add_neg_cancel (x * (y * z))
  have hmem := tmul_add_tmul_mem_Rn_two (K := K) (x := x * y) (y := z) (u := -x)
    (v := y * z) h
  rw [TensorProduct.neg_tmul] at hmem
  simpa only [sub_eq_add_neg] using hmem

/-- A form satisfying (4.3)–(4.5) vanishes on `R_2(A)`. -/
lemma IsR2Form.vanishes_Rn_two {B : A →ₗ[K] A →ₗ[K] K} (hB : IsR2Form B) :
    ∀ z ∈ Rn (K := K) (A := A) 2, Blin B z = 0 := by
  intro z hz
  rw [Rn] at hz
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
  · rintro t ⟨m, hm, a, b, hprod, rfl⟩
    have hm' : m = 0 ∨ m = 1 ∨ m = 2 := by
      rcases m with _ | _ | _ | m
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
      · exfalso
        have h1 : m + 2 ≤ 1 := Nat.succ_le_succ_iff.mp hm
        have h2 : m + 1 ≤ 0 := Nat.succ_le_succ_iff.mp h1
        exact Nat.not_succ_le_zero m h2
    rcases hm' with rfl | rfl | rfl
    · -- m = 0
      simp only [Fin.sum_univ_zero, map_zero] at hprod ⊢
    · -- m = 1
      simp only [Fin.sum_univ_one] at hprod ⊢
      rw [Blin_tmul]
      exact hB.1 (a 0) (b 0) hprod
    · -- m = 2
      simp only [Fin.sum_univ_two] at hprod ⊢
      rw [map_add, Blin_tmul, Blin_tmul]
      exact hB.2.1 (a 0) (b 0) (a 1) (b 1) hprod
  · simp only [map_zero]
  · intro x y _ _ hx hy
    rw [map_add, hx, hy, add_zero]
  · intro c x _ hx
    rw [map_smul, hx, smul_zero]

/-- Conversely, vanishing on `R_2(A)` implies conditions (4.3)–(4.5). -/
lemma isR2Form_of_vanishes_Rn_two {B : A →ₗ[K] A →ₗ[K] K}
    (h : ∀ z ∈ Rn (K := K) (A := A) 2, Blin B z = 0) : IsR2Form B := by
  refine ⟨?_, ?_, ?_⟩
  · intro x y hxy
    have hmem : x ⊗ₜ[K] y ∈ Rn (K := K) (A := A) 2 :=
      Rn_mono (K := K) (A := A) (by norm_num : 1 ≤ 2) (tmul_mem_Rn_one hxy)
    simpa only [Blin_tmul] using h _ hmem
  · intro x y u v huv
    have hmem := tmul_add_tmul_mem_Rn_two (K := K) huv
    simpa only [map_add, Blin_tmul] using h _ hmem
  · intro x y z
    have hmem := assoc_tensor_sub_mem_Rn_two (K := K) x y z
    have hz := h _ hmem
    rw [map_sub, Blin_tmul, Blin_tmul, sub_eq_zero] at hz
    exact hz

lemma isR2Form_iff_vanishes_Rn_two {B : A →ₗ[K] A →ₗ[K] K} :
    IsR2Form B ↔ ∀ z ∈ Rn (K := K) (A := A) 2, Blin B z = 0 :=
  ⟨IsR2Form.vanishes_Rn_two, isR2Form_of_vanishes_Rn_two⟩

end R2Form

section Factorized

variable {K A : Type*} [Field K] [NonUnitalRing A] [Module K A]
  [IsScalarTower K A A] [SMulCommClass K A A]

/-- A form vanishing on `ker m_A` factors through multiplication. -/
lemma factorized_of_vanishes_ker {B : A →ₗ[K] A →ₗ[K] K}
    (h : ∀ z ∈ LinearMap.ker (mulMap (K := K) (A := A)), Blin B z = 0) :
    IsFactorized B := by
  let μ : A ⊗[K] A →ₗ[K] A := mulMap (K := K) (A := A)
  have hker : LinearMap.ker μ ≤ LinearMap.ker (Blin B) := by
    intro z hz
    exact h z hz
  let f₁ : (A ⊗[K] A) ⧸ LinearMap.ker μ →ₗ[K] K :=
    (LinearMap.ker μ).liftQ (Blin B) hker
  let e : LinearMap.range μ ≃ₗ[K] (A ⊗[K] A) ⧸ LinearMap.ker μ :=
    μ.quotKerEquivRange.symm
  let f₂ : LinearMap.range μ →ₗ[K] K := f₁.comp e.toLinearMap
  obtain ⟨η, hη⟩ := LinearMap.exists_extend f₂
  refine ⟨η, ?_⟩
  intro x y
  have hmem : x * y ∈ LinearMap.range μ := by
    refine ⟨x ⊗ₜ[K] y, ?_⟩
    simp only [μ, mulMap_tmul]
  have hstep : η (x * y) = f₂ ⟨x * y, hmem⟩ := by
    have := congrArg (fun g : LinearMap.range μ →ₗ[K] K => g ⟨x * y, hmem⟩) hη
    simpa only [LinearMap.comp_apply, Submodule.coe_subtype] using this
  rw [← Blin_tmul (K := K) B x y, hstep]
  dsimp only [f₂]
  rw [LinearMap.comp_apply]
  have heq : (e ⟨x * y, hmem⟩ : (A ⊗[K] A) ⧸ LinearMap.ker μ) =
      Submodule.Quotient.mk (p := LinearMap.ker μ) (x ⊗ₜ[K] y) := by
    dsimp only [e]
    exact μ.quotKerEquivRange_symm_apply_image (x ⊗ₜ[K] y) hmem
  change (Blin B) (x ⊗ₜ[K] y) = f₁ (e ⟨x * y, hmem⟩)
  rw [heq]
  dsimp only [f₁]
  rw [Submodule.liftQ_apply]

/-- A form is factorized if and only if it vanishes on `ker m_A`. -/
lemma isFactorized_iff_vanishes_ker {B : A →ₗ[K] A →ₗ[K] K} :
    IsFactorized B ↔
      ∀ z ∈ LinearMap.ker (mulMap (K := K) (A := A)), Blin B z = 0 := by
  constructor
  · rintro ⟨η, hη⟩ z hz
    have hcomp : Blin B = η.comp (mulMap (K := K) (A := A)) := by
      apply TensorProduct.ext'
      intro x y
      simp only [Blin_tmul, LinearMap.comp_apply, mulMap_tmul, hη]
    rw [hcomp]
    have hz' : mulMap (K := K) (A := A) z = 0 := LinearMap.mem_ker.mp hz
    rw [LinearMap.comp_apply, hz', map_zero]
  · exact factorized_of_vanishes_ker

end Factorized

section Dual

variable {K A : Type*} [Field K] [NonUnitalRing A] [Module K A]
  [IsScalarTower K A A] [SMulCommClass K A A]

/-- The bilinear form `B(x,y) = lam(x ⊗ y)` attached to a linear functional `lam`
on `A ⊗ A`. -/
noncomputable def formOfLambda (lam : A ⊗[K] A →ₗ[K] K) : A →ₗ[K] A →ₗ[K] K :=
  TensorProduct.curry lam

@[simp] lemma formOfLambda_apply (lam : A ⊗[K] A →ₗ[K] K) (x y : A) :
    formOfLambda lam x y = lam (x ⊗ₜ[K] y) := rfl

lemma Blin_formOfLambda (lam : A ⊗[K] A →ₗ[K] K) :
    Blin (formOfLambda lam) = lam := by
  apply TensorProduct.ext'
  intro x y
  simp only [Blin_tmul, formOfLambda_apply]

/-- `R_2(A) = ker m_A` iff every form satisfying (4.3)–(4.5) vanishes on
`ker m_A`. -/
theorem r2Form_eq_ker_iff :
    Rn (K := K) (A := A) 2 = LinearMap.ker (mulMap (K := K) (A := A)) ↔
      ∀ B : A →ₗ[K] A →ₗ[K] K, IsR2Form B →
        ∀ z ∈ LinearMap.ker (mulMap (K := K) (A := A)), Blin B z = 0 := by
  constructor
  · intro h B hB z hz
    rw [← h] at hz
    exact hB.vanishes_Rn_two z hz
  · intro h
    by_contra hne
    have hle : Rn (K := K) (A := A) 2 ≤
        LinearMap.ker (mulMap (K := K) (A := A)) := Rn_le_ker 2
    have hnot : ¬ LinearMap.ker (mulMap (K := K) (A := A)) ≤
        Rn (K := K) (A := A) 2 := by
      intro hle'
      exact hne (le_antisymm hle hle')
    obtain ⟨v, hvker, hvnot⟩ := not_le_iff_exists_mem_notMem.mp hnot
    obtain ⟨lam, hlamv, hlamker⟩ := Submodule.exists_le_ker_of_notMem hvnot
    have hlam : ∀ z ∈ Rn (K := K) (A := A) 2, lam z = 0 := fun z hz => hlamker hz
    let B := formOfLambda lam
    have hB : IsR2Form B := isR2Form_of_vanishes_Rn_two (K := K) (B := B) (by
      intro z hz
      change Blin (formOfLambda lam) z = 0
      rw [Blin_formOfLambda]
      exact hlam z hz)
    have hBker := h B hB v hvker
    have hBker' : lam v = 0 := by
      simpa only [B, Blin_formOfLambda] using hBker
    exact hlamv hBker' 

/-- The proper inclusion `R_2(A) ⊊ ker m_A` is equivalent to the existence of
a non-factorized form satisfying (4.3)–(4.5). -/
theorem r2Form_ne_ker_iff :
    Rn (K := K) (A := A) 2 ≠ LinearMap.ker (mulMap (K := K) (A := A)) ↔
      ∃ B : A →ₗ[K] A →ₗ[K] K, IsR2Form B ∧ ¬ IsFactorized B := by
  constructor
  · intro hne
    have hle : Rn (K := K) (A := A) 2 ≤
        LinearMap.ker (mulMap (K := K) (A := A)) := Rn_le_ker 2
    have hnot : ¬ LinearMap.ker (mulMap (K := K) (A := A)) ≤
        Rn (K := K) (A := A) 2 := by
      intro hle'
      exact hne (le_antisymm hle hle')
    obtain ⟨v, hvker, hvnot⟩ := not_le_iff_exists_mem_notMem.mp hnot
    obtain ⟨lam, hlamv, hlamker⟩ := Submodule.exists_le_ker_of_notMem hvnot
    let B := formOfLambda lam
    have hB : IsR2Form B := isR2Form_of_vanishes_Rn_two (K := K) (B := B) (by
      intro z hz
      change Blin (formOfLambda lam) z = 0
      rw [Blin_formOfLambda]
      exact LinearMap.mem_ker.mp (hlamker hz))
    have hnf : ¬ IsFactorized B := by
      intro hfac
      have hvan := (isFactorized_iff_vanishes_ker (K := K) (B := B)).mp hfac
      have hv0 := hvan v hvker
      have hv0' : lam v = 0 := by
        simpa only [B, Blin_formOfLambda] using hv0
      exact hlamv hv0' 
    exact ⟨B, hB, hnf⟩
  · rintro ⟨B, hB, hnf⟩
    intro hEq
    have hker : ∀ z ∈ LinearMap.ker (mulMap (K := K) (A := A)), Blin B z = 0 := by
      intro z hz
      rw [← hEq] at hz
      exact hB.vanishes_Rn_two z hz
    exact hnf ((isFactorized_iff_vanishes_ker (K := K) (B := B)).mpr hker)

end Dual

section FormOperations

variable {K A : Type*} [Field K] [NonUnitalRing A] [Module K A]
  [IsScalarTower K A A] [SMulCommClass K A A]

lemma IsR2Form.zero : IsR2Form (0 : A →ₗ[K] A →ₗ[K] K) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x y _
    simp only [LinearMap.zero_apply]
  · intro x y u v _
    simp only [LinearMap.zero_apply, zero_add]
  · intro x y z
    simp only [LinearMap.zero_apply]

lemma IsR2Form.add {B C : A →ₗ[K] A →ₗ[K] K} (hB : IsR2Form B) (hC : IsR2Form C) :
    IsR2Form (B + C) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x y hxy
    simp only [LinearMap.add_apply, hB.1 x y hxy, hC.1 x y hxy, add_zero]
  · intro x y u v huv
    have h1 := hB.2.1 x y u v huv
    have h2 := hC.2.1 x y u v huv
    simp only [LinearMap.add_apply]
    calc B x y + C x y + (B u v + C u v)
        = (B x y + B u v) + (C x y + C u v) := by ring
      _ = 0 := by rw [h1, h2, add_zero]
  · intro x y z
    simp only [LinearMap.add_apply, hB.2.2 x y z, hC.2.2 x y z]

lemma IsR2Form.sub {B C : A →ₗ[K] A →ₗ[K] K} (hB : IsR2Form B) (hC : IsR2Form C) :
    IsR2Form (B - C) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x y hxy
    simp only [LinearMap.sub_apply, hB.1 x y hxy, hC.1 x y hxy, sub_zero]
  · intro x y u v huv
    have h1 := hB.2.1 x y u v huv
    have h2 := hC.2.1 x y u v huv
    simp only [LinearMap.sub_apply]
    calc B x y - C x y + (B u v - C u v)
        = (B x y + B u v) - (C x y + C u v) := by ring
      _ = 0 := by rw [h1, h2, sub_zero]
  · intro x y z
    simp only [LinearMap.sub_apply, hB.2.2 x y z, hC.2.2 x y z]

lemma IsFactorized.zero : IsFactorized (0 : A →ₗ[K] A →ₗ[K] K) :=
  ⟨0, by intro x y; simp only [LinearMap.zero_apply]⟩

lemma IsFactorized.add {B C : A →ₗ[K] A →ₗ[K] K}
    (hB : IsFactorized B) (hC : IsFactorized C) : IsFactorized (B + C) := by
  rcases hB with ⟨η, hη⟩
  rcases hC with ⟨ξ, hξ⟩
  refine ⟨η + ξ, ?_⟩
  intro x y
  simp only [LinearMap.add_apply, hη, hξ]

lemma IsFactorized.sub {B C : A →ₗ[K] A →ₗ[K] K}
    (hB : IsFactorized B) (hC : IsFactorized C) : IsFactorized (B - C) := by
  rcases hB with ⟨η, hη⟩
  rcases hC with ⟨ξ, hξ⟩
  refine ⟨η - ξ, ?_⟩
  intro x y
  simp only [LinearMap.sub_apply, hη, hξ]

lemma isR2Form_factorized {B : A →ₗ[K] A →ₗ[K] K} (hB : IsFactorized B) :
    IsR2Form B := by
  rcases hB with ⟨η, hη⟩
  refine ⟨?_, ?_, ?_⟩
  · intro x y hxy
    rw [hη x y, hxy, map_zero]
  · intro x y u v huv
    rw [hη x y, hη u v, ← map_add, huv, map_zero]
  · intro x y z
    rw [hη (x * y) z, hη x (y * z), mul_assoc]

/-- Peirce relation (a): if `e` is idempotent and `x` lies in a left
Peirce `1`-space (`e x = x`), then `B(x,y) = B(e, xy)`. -/
lemma IsR2Form.eq_e_mul {B : A →ₗ[K] A →ₗ[K] K} (hB : IsR2Form B)
    {e x y : A} (hx : e * x = x) : B x y = B e (x * y) := by
  have h := hB.2.2 e x y
  simpa only [hx] using h

/-- Peirce relation (a): if `y` lies in a right Peirce `1`-space
(`y e = y`), then `B(x,y) = B(xy, e)`. -/
lemma IsR2Form.eq_mul_e {B : A →ₗ[K] A →ₗ[K] K} (hB : IsR2Form B)
    {e x y : A} (hy : y * e = y) : B x y = B (x * y) e := by
  have h := hB.2.2 x y e
  simpa only [hy] using h.symm

/-- Peirce relation (a): `B` vanishes on a Peirce pair with different middle
index.  First case: right index `2` on the first factor and left index `1` on
the second factor. -/
lemma IsR2Form.zero_of_right_zero_left_idem {B : A →ₗ[K] A →ₗ[K] K}
    (hB : IsR2Form B) {e x y : A} (hx : x * e = 0) (hy : e * y = y) :
    B x y = 0 := by
  apply hB.1
  calc x * y = x * (e * y) := by rw [hy]
    _ = (x * e) * y := by rw [mul_assoc]
    _ = 0 := by rw [hx, zero_mul]

/-- Peirce relation (a): second case, right index `1` on the first factor and
left index `2` on the second factor. -/
lemma IsR2Form.zero_of_right_idem_left_zero {B : A →ₗ[K] A →ₗ[K] K}
    (hB : IsR2Form B) {e x y : A} (hx : x * e = x) (hy : e * y = 0) :
    B x y = 0 := by
  apply hB.1
  calc x * y = (x * e) * y := by rw [hx]
    _ = x * (e * y) := by rw [mul_assoc]
    _ = 0 := by rw [hy, mul_zero]

end FormOperations

end Zpd.PaperMinimalNonunital.R2Form

namespace Zpd.PaperMinimalNonunital.Item10

open Zpd.PaperMinimalNonunital.Peirce
open Zpd.PaperMinimalNonunital.R2Form

section Projections

variable {K A : Type*} [Field K] [NonUnitalRing A] [Module K A]
  [IsScalarTower K A A] [SMulCommClass K A A]

/-- Linear Peirce projection onto the `(1,1)` corner. -/
def P11 (e : A) : A →ₗ[K] A :=
  (LinearMap.mulRight K e).comp (LinearMap.mulLeft K e)

/-- Linear Peirce projection onto the `(1,2)` corner. -/
def P12 (e : A) : A →ₗ[K] A := LinearMap.mulLeft K e - P11 (K := K) e

/-- Linear Peirce projection onto the `(2,1)` corner. -/
def P21 (e : A) : A →ₗ[K] A := LinearMap.mulRight K e - P11 (K := K) e

/-- Linear Peirce projection onto the `(2,2)` corner. -/
def P22 (e : A) : A →ₗ[K] A := LinearMap.id - P11 (K := K) e - P12 (K := K) e - P21 (K := K) e

@[simp] lemma P11_apply (e x : A) : P11 (K := K) e x = e * x * e := by
  simp only [P11, LinearMap.comp_apply, LinearMap.mulRight_apply, LinearMap.mulLeft_apply]

@[simp] lemma P12_apply (e x : A) : P12 (K := K) e x = e * x - e * x * e := by
  simp only [P12, P11_apply, LinearMap.sub_apply, LinearMap.mulLeft_apply]

@[simp] lemma P21_apply (e x : A) : P21 (K := K) e x = x * e - e * x * e := by
  simp only [P21, P11_apply, LinearMap.sub_apply, LinearMap.mulRight_apply]

@[simp] lemma P22_apply (e x : A) :
    P22 (K := K) e x = x - e * x - x * e + e * x * e := by
  simp only [P22, LinearMap.sub_apply, LinearMap.id_apply, P11_apply, P12_apply, P21_apply]
  noncomm_ring

@[simp] lemma P11_add_P12 (e x : A) : P11 (K := K) e x + P12 (K := K) e x = e * x := by
  simp only [P11_apply, P12_apply, add_sub_cancel]

@[simp] lemma P11_add_P12_add_P21_add_P22 (e x : A) :
    P11 (K := K) e x + P12 (K := K) e x + P21 (K := K) e x + P22 (K := K) e x = x := by
  simp only [P11_apply, P12_apply, P21_apply, P22_apply]
  noncomm_ring

lemma P11_mem_A11 {e x : A} (he : IsIdem e) : P11 (K := K) e x ∈ A11 (K := K) e := by
  rw [P11_apply]
  exact peirce11_mem (K := K) he x

lemma P12_mem_A12 {e x : A} (he : IsIdem e) : P12 (K := K) e x ∈ A12 (K := K) e := by
  rw [P12_apply]
  exact peirce12_mem (K := K) he x

lemma P21_mem_A21 {e x : A} (he : IsIdem e) : P21 (K := K) e x ∈ A21 (K := K) e := by
  rw [P21_apply]
  exact peirce21_mem (K := K) he x

lemma P22_mem_A22 {e x : A} (he : IsIdem e) : P22 (K := K) e x ∈ A22 (K := K) e := by
  rw [P22_apply]
  exact peirce22_mem (K := K) he x

lemma P11_eq_of_mem_A11 {e x : A} (hx : x ∈ A11 (K := K) e) :
    P11 (K := K) e x = x := by
  rw [mem_A11] at hx
  simp only [P11_apply, hx.1, hx.2]

lemma P11_eq_zero_of_mem_A12 {e x : A} (hx : x ∈ A12 (K := K) e) :
    P11 (K := K) e x = 0 := by
  rw [mem_A12] at hx
  simp only [P11_apply, hx.1, hx.2]

lemma P11_eq_zero_of_mem_A21 {e x : A} (hx : x ∈ A21 (K := K) e) :
    P11 (K := K) e x = 0 := by
  rw [mem_A21] at hx
  simp only [P11_apply, hx.1, zero_mul]

lemma P11_eq_zero_of_mem_A22 {e x : A} (hx : x ∈ A22 (K := K) e) :
    P11 (K := K) e x = 0 := by
  rw [mem_A22] at hx
  simp only [P11_apply, hx.1, zero_mul]

lemma P12_eq_zero_of_mem_A11 {e x : A} (hx : x ∈ A11 (K := K) e) :
    P12 (K := K) e x = 0 := by
  rw [mem_A11] at hx
  simp only [P12_apply, hx.1, hx.2, zero_mul, mul_zero, neg_zero, sub_self, sub_zero]

lemma P12_eq_of_mem_A12 {e x : A} (hx : x ∈ A12 (K := K) e) :
    P12 (K := K) e x = x := by
  rw [mem_A12] at hx
  simp only [P12_apply, hx.1, hx.2, zero_mul, mul_zero, neg_zero, sub_self, sub_zero]

lemma P12_eq_zero_of_mem_A21 {e x : A} (hx : x ∈ A21 (K := K) e) :
    P12 (K := K) e x = 0 := by
  rw [mem_A21] at hx
  simp only [P12_apply, hx.1, hx.2, zero_mul, mul_zero, neg_zero, sub_self, sub_zero]

lemma P12_eq_zero_of_mem_A22 {e x : A} (hx : x ∈ A22 (K := K) e) :
    P12 (K := K) e x = 0 := by
  rw [mem_A22] at hx
  simp only [P12_apply, hx.1, hx.2, zero_mul, mul_zero, neg_zero, sub_self, sub_zero]

lemma P21_eq_zero_of_mem_A11 {e x : A} (hx : x ∈ A11 (K := K) e) :
    P21 (K := K) e x = 0 := by
  rw [mem_A11] at hx
  simp only [P21_apply, hx.1, hx.2, zero_mul, mul_zero, neg_zero, sub_self, sub_zero]

lemma P21_eq_zero_of_mem_A12 {e x : A} (hx : x ∈ A12 (K := K) e) :
    P21 (K := K) e x = 0 := by
  rw [mem_A12] at hx
  simp only [P21_apply, hx.1, hx.2, zero_mul, mul_zero, neg_zero, sub_self, sub_zero]

lemma P21_eq_of_mem_A21 {e x : A} (hx : x ∈ A21 (K := K) e) :
    P21 (K := K) e x = x := by
  rw [mem_A21] at hx
  simp only [P21_apply, hx.1, hx.2, zero_mul, mul_zero, neg_zero, sub_self, sub_zero]

lemma P21_eq_zero_of_mem_A22 {e x : A} (hx : x ∈ A22 (K := K) e) :
    P21 (K := K) e x = 0 := by
  rw [mem_A22] at hx
  simp only [P21_apply, hx.1, hx.2, zero_mul, mul_zero, neg_zero, sub_self, sub_zero]

end Projections

section PsiForm

variable {K A : Type*} [Field K] [NonUnitalRing A] [Module K A]
  [IsScalarTower K A A] [SMulCommClass K A A]

lemma P22_eq_zero_of_mem_A11 {e x : A} (hx : x ∈ A11 (K := K) e) :
    P22 (K := K) e x = 0 := by
  rw [mem_A11] at hx
  simp only [P22, LinearMap.sub_apply, LinearMap.id_apply,
    P11_eq_of_mem_A11 (K := K) (e := e) (x := x) (by exact ⟨hx.1, hx.2⟩),
    P12_eq_zero_of_mem_A11 (K := K) (e := e) (x := x) (by exact ⟨hx.1, hx.2⟩),
    P21_eq_zero_of_mem_A11 (K := K) (e := e) (x := x) (by exact ⟨hx.1, hx.2⟩),
    sub_self, sub_zero]

lemma P22_eq_zero_of_mem_A12 {e x : A} (hx : x ∈ A12 (K := K) e) :
    P22 (K := K) e x = 0 := by
  rw [mem_A12] at hx
  have hx' : x ∈ A12 (K := K) e := ⟨hx.1, hx.2⟩
  simp only [P22, LinearMap.sub_apply, LinearMap.id_apply,
    P11_eq_zero_of_mem_A12 (K := K) (e := e) (x := x) hx',
    P12_eq_of_mem_A12 (K := K) (e := e) (x := x) hx',
    P21_eq_zero_of_mem_A12 (K := K) (e := e) (x := x) hx',
    sub_zero, zero_sub, sub_self]

lemma P22_eq_zero_of_mem_A21 {e x : A} (hx : x ∈ A21 (K := K) e) :
    P22 (K := K) e x = 0 := by
  rw [mem_A21] at hx
  have hx' : x ∈ A21 (K := K) e := ⟨hx.1, hx.2⟩
  simp only [P22, LinearMap.sub_apply, LinearMap.id_apply,
    P11_eq_zero_of_mem_A21 (K := K) (e := e) (x := x) hx',
    P12_eq_zero_of_mem_A21 (K := K) (e := e) (x := x) hx',
    P21_eq_of_mem_A21 (K := K) (e := e) (x := x) hx',
    sub_zero, zero_sub, sub_self]

lemma P22_eq_of_mem_A22 {e x : A} (hx : x ∈ A22 (K := K) e) :
    P22 (K := K) e x = x := by
  rw [mem_A22] at hx
  have hx' : x ∈ A22 (K := K) e := ⟨hx.1, hx.2⟩
  simp only [P22, LinearMap.sub_apply, LinearMap.id_apply,
    P11_eq_zero_of_mem_A22 (K := K) (e := e) (x := x) hx',
    P12_eq_zero_of_mem_A22 (K := K) (e := e) (x := x) hx',
    P21_eq_zero_of_mem_A22 (K := K) (e := e) (x := x) hx',
    sub_zero]

/-- The linear functional `ψ(z) = B(e, (P11+P12)z) + B(P21 z, e)` used in
the proof of `lem:peirce(b)`. -/
noncomputable def psiForm (B : A →ₗ[K] A →ₗ[K] K) (e : A) : A →ₗ[K] K :=
  (B e).comp (P11 (K := K) e + P12 (K := K) e) +
    ((LinearMap.flip B) e).comp (P21 (K := K) e)

lemma psiForm_apply (B : A →ₗ[K] A →ₗ[K] K) (e z : A) :
    psiForm (K := K) B e z =
      B e (P11 (K := K) e z + P12 (K := K) e z) +
        B (P21 (K := K) e z) e := by
  simp only [psiForm, LinearMap.add_apply, LinearMap.comp_apply,
    LinearMap.flip_apply]

lemma psiForm_eq_B_e {B : A →ₗ[K] A →ₗ[K] K} {e z : A}
    (hz : z ∈ A11 (K := K) e ∨ z ∈ A12 (K := K) e) :
    psiForm (K := K) B e z = B e z := by
  rw [psiForm_apply]
  rcases hz with hz | hz
  · rw [P11_eq_of_mem_A11 (K := K) hz, P12_eq_zero_of_mem_A11 (K := K) hz,
      P21_eq_zero_of_mem_A11 (K := K) hz]
    simp only [add_zero, map_zero, LinearMap.zero_apply, add_zero]
  · rw [P11_eq_zero_of_mem_A12 (K := K) hz, P12_eq_of_mem_A12 (K := K) hz,
      P21_eq_zero_of_mem_A12 (K := K) hz]
    simp only [zero_add, map_zero, LinearMap.zero_apply, add_zero]

lemma psiForm_eq_B_mul_e {B : A →ₗ[K] A →ₗ[K] K} {e z : A}
    (hz : z ∈ A21 (K := K) e) :
    psiForm (K := K) B e z = B z e := by
  rw [psiForm_apply,
    P11_eq_zero_of_mem_A21 (K := K) hz,
    P12_eq_zero_of_mem_A21 (K := K) hz,
    P21_eq_of_mem_A21 (K := K) hz]
  simp only [add_zero, map_zero, LinearMap.zero_apply, zero_add]

lemma psiForm_eq_zero_of_mem_A22 {B : A →ₗ[K] A →ₗ[K] K} {e z : A}
    (hz : z ∈ A22 (K := K) e) :
    psiForm (K := K) B e z = 0 := by
  rw [psiForm_apply,
    P11_eq_zero_of_mem_A22 (K := K) hz,
    P12_eq_zero_of_mem_A22 (K := K) hz,
    P21_eq_zero_of_mem_A22 (K := K) hz]
  simp only [add_zero, map_zero, LinearMap.zero_apply]

/-- The bilinear form `(x,y) ↦ η(xy)` attached to a linear functional `η`. -/
noncomputable def factorizedForm (η : A →ₗ[K] K) : A →ₗ[K] A →ₗ[K] K :=
  TensorProduct.curry (η.comp (mulMap (K := K) (A := A)))

@[simp] lemma factorizedForm_apply (η : A →ₗ[K] K) (x y : A) :
    factorizedForm (K := K) η x y = η (x * y) := by
  simp only [factorizedForm, TensorProduct.curry_apply, LinearMap.comp_apply,
    mulMap_tmul]

end PsiForm

section PeirceLemmaB

variable {K A : Type*} [Field K] [NonUnitalRing A] [Module K A]
  [IsScalarTower K A A] [SMulCommClass K A A]

/-- The conclusion of `lem:peirce(b)`: a form (or a linear functional `η`)
agrees with `B` on all Peirce pairs except the exceptional pair
`Y × X = A21 × A12`. -/
def PeirceFormAgreesExceptYX (e : A)
    (B : A →ₗ[K] A →ₗ[K] K) (η : A →ₗ[K] K) : Prop :=
  (∀ x y : A, x ∈ A11 (K := K) e → y ∈ A11 (K := K) e → B x y = η (x * y)) ∧
  (∀ x y : A, x ∈ A11 (K := K) e → y ∈ A12 (K := K) e → B x y = η (x * y)) ∧
  (∀ x y : A, x ∈ A11 (K := K) e → y ∈ A21 (K := K) e → B x y = η (x * y)) ∧
  (∀ x y : A, x ∈ A11 (K := K) e → y ∈ A22 (K := K) e → B x y = η (x * y)) ∧
  (∀ x y : A, x ∈ A12 (K := K) e → y ∈ A11 (K := K) e → B x y = η (x * y)) ∧
  (∀ x y : A, x ∈ A12 (K := K) e → y ∈ A12 (K := K) e → B x y = η (x * y)) ∧
  (∀ x y : A, x ∈ A12 (K := K) e → y ∈ A21 (K := K) e → B x y = η (x * y)) ∧
  (∀ x y : A, x ∈ A12 (K := K) e → y ∈ A22 (K := K) e → B x y = η (x * y)) ∧
  (∀ x y : A, x ∈ A21 (K := K) e → y ∈ A11 (K := K) e → B x y = η (x * y)) ∧
  (∀ x y : A, x ∈ A21 (K := K) e → y ∈ A21 (K := K) e → B x y = η (x * y)) ∧
  (∀ x y : A, x ∈ A21 (K := K) e → y ∈ A22 (K := K) e → B x y = η (x * y)) ∧
  (∀ x y : A, x ∈ A22 (K := K) e → y ∈ A11 (K := K) e → B x y = η (x * y)) ∧
  (∀ x y : A, x ∈ A22 (K := K) e → y ∈ A12 (K := K) e → B x y = η (x * y)) ∧
  (∀ x y : A, x ∈ A22 (K := K) e → y ∈ A21 (K := K) e → B x y = η (x * y)) ∧
  (∀ x y : A, x ∈ A22 (K := K) e → y ∈ A22 (K := K) e → B x y = η (x * y))

/-- Algebraic form of `lem:peirce(b)`: if the restriction of an `R_2`-form
`B` to the corner `C × C = A22 × A22` factors through multiplication, then
after subtracting a factorized form, `B` vanishes on all Peirce pairs except
`Y × X = A21 × A12`.  The paper obtains the factorization hypothesis on
`C × C` from minimality of the counterexample; here it is an explicit
hypothesis. -/
theorem lem_peirce_b {e : A} (he : IsIdem e)
    {B : A →ₗ[K] A →ₗ[K] K} (hB : IsR2Form B)
    (hC : ∃ η22 : A →ₗ[K] K,
      ∀ c d : A, c ∈ A22 (K := K) e → d ∈ A22 (K := K) e →
        B c d = η22 (c * d)) :
    ∃ η : A →ₗ[K] K, PeirceFormAgreesExceptYX (K := K) e B η := by
  rcases hC with ⟨η22, hη22⟩
  let ψ : A →ₗ[K] K := psiForm (K := K) B e
  let ηC : A →ₗ[K] K := η22.comp (P22 (K := K) e)
  have hηC_apply : ∀ z : A, ηC z = η22 (P22 (K := K) e z) := fun z => rfl
  have hηC_zero_A11 : ∀ z : A, z ∈ A11 (K := K) e → ηC z = 0 := by
    intro z hz
    rw [hηC_apply, P22_eq_zero_of_mem_A11 (K := K) hz]
    simp only [map_zero]
  have hηC_zero_A12 : ∀ z : A, z ∈ A12 (K := K) e → ηC z = 0 := by
    intro z hz
    rw [hηC_apply, P22_eq_zero_of_mem_A12 (K := K) hz]
    simp only [map_zero]
  have hηC_zero_A21 : ∀ z : A, z ∈ A21 (K := K) e → ηC z = 0 := by
    intro z hz
    rw [hηC_apply, P22_eq_zero_of_mem_A21 (K := K) hz]
    simp only [map_zero]
  have hηC_A22 : ∀ z : A, z ∈ A22 (K := K) e → ηC z = η22 z := by
    intro z hz
    rw [hηC_apply, P22_eq_of_mem_A22 (K := K) hz]
  refine ⟨ψ + ηC, ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (11,11)
    intro x y hx hy
    have hxy : x * y ∈ A11 (K := K) e := A11_mul_A11 (K := K) hx hy
    rw [LinearMap.add_apply, psiForm_eq_B_e (K := K) (Or.inl hxy),
      hηC_zero_A11 _ hxy, add_zero]
    exact hB.eq_e_mul (K := K) hx.1
  · -- (11,12)
    intro x y hx hy
    have hxy : x * y ∈ A12 (K := K) e := A11_mul_A12 (K := K) hx hy
    rw [LinearMap.add_apply, psiForm_eq_B_e (K := K) (Or.inr hxy),
      hηC_zero_A12 _ hxy, add_zero]
    exact hB.eq_e_mul (K := K) hx.1
  · -- (11,21) zero
    intro x y hx hy
    have hxy : x * y = 0 := A11_mul_A21 (K := K) hx hy
    rw [hxy]
    simp only [LinearMap.add_apply, map_zero]
    exact hB.1 x y hxy
  · -- (11,22) zero
    intro x y hx hy
    have hxy : x * y = 0 := A11_mul_A22 (K := K) hx hy
    rw [hxy]
    simp only [LinearMap.add_apply, map_zero]
    exact hB.1 x y hxy
  · -- (12,11) zero
    intro x y hx hy
    have hxy : x * y = 0 := A12_mul_A11 (K := K) hx hy
    rw [hxy]
    simp only [LinearMap.add_apply, map_zero]
    exact hB.1 x y hxy
  · -- (12,12) zero
    intro x y hx hy
    have hxy : x * y = 0 := A12_mul_A12 (K := K) hx hy
    rw [hxy]
    simp only [LinearMap.add_apply, map_zero]
    exact hB.1 x y hxy
  · -- (12,21)
    intro x y hx hy
    have hxy : x * y ∈ A11 (K := K) e := A12_mul_A21 (K := K) hx hy
    rw [LinearMap.add_apply, psiForm_eq_B_e (K := K) (Or.inl hxy),
      hηC_zero_A11 _ hxy, add_zero]
    exact hB.eq_e_mul (K := K) hx.1
  · -- (12,22)
    intro x y hx hy
    have hxy : x * y ∈ A12 (K := K) e := A12_mul_A22 (K := K) hx hy
    rw [LinearMap.add_apply, psiForm_eq_B_e (K := K) (Or.inr hxy),
      hηC_zero_A12 _ hxy, add_zero]
    exact hB.eq_e_mul (K := K) hx.1
  · -- (21,11)
    intro x y hx hy
    have hxy : x * y ∈ A21 (K := K) e := A21_mul_A11 (K := K) hx hy
    rw [LinearMap.add_apply, psiForm_eq_B_mul_e (K := K) hxy,
      hηC_zero_A21 _ hxy, add_zero]
    exact hB.eq_mul_e (K := K) hy.2
  · -- (21,21) zero
    intro x y hx hy
    have hxy : x * y = 0 := A21_mul_A21 (K := K) hx hy
    rw [hxy]
    simp only [LinearMap.add_apply, map_zero]
    exact hB.1 x y hxy
  · -- (21,22) zero
    intro x y hx hy
    have hxy : x * y = 0 := A21_mul_A22 (K := K) hx hy
    rw [hxy]
    simp only [LinearMap.add_apply, map_zero]
    exact hB.1 x y hxy
  · -- (22,11) zero
    intro x y hx hy
    have hxy : x * y = 0 := A22_mul_A11 (K := K) hx hy
    rw [hxy]
    simp only [LinearMap.add_apply, map_zero]
    exact hB.1 x y hxy
  · -- (22,12) zero
    intro x y hx hy
    have hxy : x * y = 0 := A22_mul_A12 (K := K) hx hy
    rw [hxy]
    simp only [LinearMap.add_apply, map_zero]
    exact hB.1 x y hxy
  · -- (22,21)
    intro x y hx hy
    have hxy : x * y ∈ A21 (K := K) e := A22_mul_A21 (K := K) hx hy
    rw [LinearMap.add_apply, psiForm_eq_B_mul_e (K := K) hxy,
      hηC_zero_A21 _ hxy, add_zero]
    exact hB.eq_mul_e (K := K) hy.2
  · -- (22,22)
    intro x y hx hy
    have hxy : x * y ∈ A22 (K := K) e := A22_mul_A22 (K := K) hx hy
    rw [LinearMap.add_apply, psiForm_eq_zero_of_mem_A22 (K := K) hxy,
      hηC_A22 _ hxy, zero_add]
    exact hη22 x y hx hy

end PeirceLemmaB

section PeirceLemmaA

variable {K A : Type*} [Field K] [NonUnitalRing A] [Module K A]
  [IsScalarTower K A A] [SMulCommClass K A A]

/-- `lem:peirce(a)`: vanishing on Peirce pairs with different middle index
and the two factorization identities. -/
theorem lem_peirce_a {e : A} (_he : IsIdem e) {B : A →ₗ[K] A →ₗ[K] K}
    (hB : IsR2Form B) :
    (∀ x y : A, (x ∈ A11 (K := K) e ∨ x ∈ A21 (K := K) e) →
        (y ∈ A21 (K := K) e ∨ y ∈ A22 (K := K) e) → B x y = 0) ∧
    (∀ x y : A, (x ∈ A12 (K := K) e ∨ x ∈ A22 (K := K) e) →
        (y ∈ A11 (K := K) e ∨ y ∈ A12 (K := K) e) → B x y = 0) ∧
    (∀ x y : A, (x ∈ A11 (K := K) e ∨ x ∈ A12 (K := K) e) →
        B x y = B e (x * y)) ∧
    (∀ x y : A, (y ∈ A11 (K := K) e ∨ y ∈ A21 (K := K) e) →
        B x y = B (x * y) e) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y hx hy
    apply hB.zero_of_right_idem_left_zero (K := K)
    · rcases hx with hx | hx
      · exact (mem_A11 (K := K)).mp hx |>.2
      · exact (mem_A21 (K := K)).mp hx |>.2
    · rcases hy with hy | hy
      · exact (mem_A21 (K := K)).mp hy |>.1
      · exact (mem_A22 (K := K)).mp hy |>.1
  · intro x y hx hy
    apply hB.zero_of_right_zero_left_idem (K := K)
    · rcases hx with hx | hx
      · exact (mem_A12 (K := K)).mp hx |>.2
      · exact (mem_A22 (K := K)).mp hx |>.2
    · rcases hy with hy | hy
      · exact (mem_A11 (K := K)).mp hy |>.1
      · exact (mem_A12 (K := K)).mp hy |>.1
  · intro x y hx
    apply hB.eq_e_mul (K := K)
    rcases hx with hx | hx
    · exact (mem_A11 (K := K)).mp hx |>.1
    · exact (mem_A12 (K := K)).mp hx |>.1
  · intro x y hy
    apply hB.eq_mul_e (K := K)
    rcases hy with hy | hy
    · exact (mem_A11 (K := K)).mp hy |>.2
    · exact (mem_A21 (K := K)).mp hy |>.2

end PeirceLemmaA

section PeirceDefectPartOne

variable {K A : Type*} [Field K] [NonUnitalRing A] [Module K A]
  [IsScalarTower K A A] [SMulCommClass K A A]

/-- First part of `lem:peirce-defect`: for a form `B` satisfying (4.3)-(4.5)
and vanishing on `C × C` (`C = A22`), one has `B(CY, X) = B(Y, XC) = 0`
and `B(y,x) = 0` whenever `yx = 0`. -/
theorem lem_peirce_defect_part1 {e : A} (_he : IsIdem e)
    {B : A →ₗ[K] A →ₗ[K] K} (hB : IsR2Form B)
    (hCzero : ∀ c d : A, c ∈ A22 (K := K) e → d ∈ A22 (K := K) e →
      B c d = 0) :
    (∀ c y x : A, c ∈ A22 (K := K) e → y ∈ A21 (K := K) e →
        x ∈ A12 (K := K) e → B (c * y) x = 0) ∧
    (∀ c y x : A, c ∈ A22 (K := K) e → y ∈ A21 (K := K) e →
        x ∈ A12 (K := K) e → B y (x * c) = 0) ∧
    (∀ y x : A, y ∈ A21 (K := K) e → x ∈ A12 (K := K) e →
        y * x = 0 → B y x = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro c y x hc hy hx
    rw [hB.2.2 c y x]
    exact hCzero c (y * x) hc (A21_mul_A12 (K := K) hy hx)
  · intro c y x hc hy hx
    rw [← hB.2.2 y x c]
    exact hCzero (y * x) c (A21_mul_A12 (K := K) hy hx) hc
  · intro y x _ _ hyx
    exact hB.1 y x hyx

end PeirceDefectPartOne

section PeirceDefectBound

variable {K A : Type*} [Field K] [NonUnitalRing A] [Module K A]
  [IsScalarTower K A A] [SMulCommClass K A A]

/-- `TensorRankLe r z`: `z` is a sum of at most `r` simple tensors. -/
def TensorRankLe {V W : Type*} [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] (r : ℕ) (z : V ⊗[K] W) : Prop :=
  ∃ m : ℕ, m ≤ r ∧ ∃ v : Fin m → V, ∃ w : Fin m → W,
    z = ∑ j : Fin m, v j ⊗ₜ[K] w j

lemma TensorRankLe.mono {V W : Type*} [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] {r r' : ℕ} (h : r ≤ r')
    {z : V ⊗[K] W} (hz : TensorRankLe (K := K) r z) :
    TensorRankLe (K := K) r' z := by
  rcases hz with ⟨m, hm, v, w, rfl⟩
  exact ⟨m, le_trans hm h, v, w, rfl⟩

/-- The upper-bound half of Rubei's affine rank theorem (`thm:rubei`),
stated intrinsically for tensor rank in `V ⊗ W`. -/
def RubeiTensorBound (K : Type uR) [Field K] : Prop :=
  ∀ (V W : Type uR) [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W] (s : ℕ)
    (S : AffineSubspace K (V ⊗[K] W)),
    (S : Set (V ⊗[K] W)).Nonempty →
    (∀ z : V ⊗[K] W, z ∈ S → ∀ r : ℕ, r < s → ¬ TensorRankLe (K := K) r z) →
    Module.finrank K S.direction + Nat.choose (s + 1) 2 ≤
      Module.finrank K V * Module.finrank K W

/-- Inclusion `A21 ⊗ A12 → A ⊗ A` induced by the Peirce submodules. -/
noncomputable def peirceIncl (e : A) :
    (A21 (K := K) e) ⊗[K] (A12 (K := K) e) →ₗ[K] A ⊗[K] A :=
  TensorProduct.map (A21 (K := K) e).subtype (A12 (K := K) e).subtype

/-- The multiplication map `τ : Y ⊗ X → A`, `τ(y ⊗ x) = y x`. -/
noncomputable def peirceTau (e : A) :
    (A21 (K := K) e) ⊗[K] (A12 (K := K) e) →ₗ[K] A :=
  (mulMap (K := K) (A := A)).comp (peirceIncl (K := K) e)

/-- The restriction `β : Y ⊗ X → K` of the linear functional attached to `B`. -/
noncomputable def peirceBeta (B : A →ₗ[K] A →ₗ[K] K) (e : A) :
    (A21 (K := K) e) ⊗[K] (A12 (K := K) e) →ₗ[K] K :=
  (Blin B).comp (peirceIncl (K := K) e)

lemma tensorRankLe_peirceIncl {e : A}
    {z : (A21 (K := K) e) ⊗[K] (A12 (K := K) e)} {r : ℕ}
    (hz : TensorRankLe (K := K) r z) :
    TensorRankLe (K := K) r (peirceIncl (K := K) e z) := by
  rcases hz with ⟨m, hm, v, w, rfl⟩
  refine ⟨m, hm, fun j => ((v j : A21 (K := K) e) : A),
    fun j => ((w j : A12 (K := K) e) : A), ?_⟩
  simp only [map_sum, peirceIncl, TensorProduct.map_tmul, Submodule.coe_subtype]

lemma mem_Rn_two_of_tensorRankLe_two {z : A ⊗[K] A}
    (hr : TensorRankLe (K := K) 2 z)
    (hz : mulMap (K := K) (A := A) z = 0) :
    z ∈ Rn (K := K) (A := A) 2 := by
  rcases hr with ⟨m, hm, v, w, rfl⟩
  have hprod : ∑ j : Fin m, v j * w j = 0 := by
    simpa only [map_sum, mulMap_tmul] using hz
  exact Submodule.subset_span ⟨m, hm, v, w, hprod, rfl⟩

end PeirceDefectBound

section PeirceDefectBoundTheorem

universe u

variable {K A : Type u} [fieldK : Field K] [NonUnitalRing A] [Module K A]
  [IsScalarTower K A A] [SMulCommClass K A A] [FiniteDimensional K A]

/-- The defect estimate in `lem:peirce-defect`, conditional on the upper
bound half of Rubei's affine rank theorem (`thm:rubei`) in tensor form.  If
`B` does not factor through `τ : Y ⊗ X → A`, `τ(y ⊗ x) = y x`, then
`dim_K (range τ) ≥ 5`. -/
theorem lem_peirce_defect_bound {e : A} (_he : IsIdem e)
    {B : A →ₗ[K] A →ₗ[K] K} (hB : IsR2Form B)
    (hRubei : RubeiTensorBound K)
    (hnotfac : ¬ LinearMap.ker (peirceTau (K := K) e) ≤
      LinearMap.ker (peirceBeta (K := K) B e)) :
    5 ≤ Module.finrank K (LinearMap.range (peirceTau (K := K) e)) := by
  classical
  let Y := A21 (K := K) e
  let X := A12 (K := K) e
  haveI hYfin : FiniteDimensional K Y := inferInstance
  haveI hXfin : FiniteDimensional K X := inferInstance
  haveI hYXfin : FiniteDimensional K (Y ⊗[K] X) := inferInstance
  let τ := peirceTau (K := K) e
  let β := peirceBeta (K := K) B e
  let incl := peirceIncl (K := K) e
  obtain ⟨v, hvker, hvnotβker⟩ := not_le_iff_exists_mem_notMem.mp hnotfac
  have hτv : τ v = 0 := LinearMap.mem_ker.mp hvker
  have hβv : β v ≠ 0 := by
    intro h
    exact hvnotβker (LinearMap.mem_ker.mpr h)
  let U : Submodule K (Y ⊗[K] X) := LinearMap.ker τ ⊓ LinearMap.ker β
  let S : AffineSubspace K (Y ⊗[K] X) := AffineSubspace.mk' v U
  have hS_nonempty : (S : Set (Y ⊗[K] X)).Nonempty :=
    ⟨v, AffineSubspace.self_mem_mk' v U⟩
  have hrank : ∀ z : Y ⊗[K] X, z ∈ S → ∀ r : ℕ, r < 3 →
      ¬ TensorRankLe (K := K) r z := by
    intro z hzS r hr hzrank
    have hsub : z - v ∈ U := by
      have h := (AffineSubspace.mem_mk' (p := v) (direction := U)).mp hzS
      simpa only [vsub_eq_sub] using h
    have hzker : z ∈ LinearMap.ker τ := by
      have hzv : z = v + (z - v) := by abel
      rw [hzv]
      exact Submodule.add_mem _ hvker hsub.1
    have hβz : β z ≠ 0 := by
      have hzv : z = v + (z - v) := by abel
      rw [hzv, map_add]
      have h0 : β (z - v) = 0 := LinearMap.mem_ker.mp hsub.2
      rw [h0, add_zero]
      exact hβv
    have hzrank2 : TensorRankLe (K := K) 2 z :=
      TensorRankLe.mono (K := K) (Nat.lt_succ_iff.mp hr) hzrank
    have hinclrank : TensorRankLe (K := K) 2 (incl z) :=
      tensorRankLe_peirceIncl (K := K) (e := e) hzrank2
    have hker_mul : mulMap (K := K) (A := A) (incl z) = 0 := by
      have h0 : τ z = 0 := LinearMap.mem_ker.mp hzker
      simpa only [τ, peirceTau, LinearMap.comp_apply] using h0
    have hmemRn : incl z ∈ Rn (K := K) (A := A) 2 :=
      mem_Rn_two_of_tensorRankLe_two (K := K) hinclrank hker_mul
    have hBzero : Blin B (incl z) = 0 := hB.vanishes_Rn_two (incl z) hmemRn
    apply hβz
    simpa only [β, peirceBeta, LinearMap.comp_apply] using hBzero
  have hSbound := hRubei Y X 3 S hS_nonempty hrank
  have hdir : S.direction = U := AffineSubspace.direction_mk' v U
  rw [hdir] at hSbound
  have hUbound : Module.finrank K U + Nat.choose (3 + 1) 2 ≤
      Module.finrank K Y * Module.finrank K X := hSbound
  have hchoose : Nat.choose (3 + 1) 2 = 6 := by rw [Nat.choose_two_right]
  rw [hchoose] at hUbound
  -- dimension of `ker τ` is `dim U + 1`
  letI : Ring K := fieldK.toCommRing.toRing
  let β' : (Y ⊗[K] X) →ₗ[K] K :=
    { toFun := fun z => β z
      map_add' := by
        intro z1 z2
        exact map_add β z1 z2
      map_smul' := by
        intro c z
        simpa only [RingHom.id_apply, smul_eq_mul] using map_smul β c z }
  let βker : LinearMap.ker τ →ₗ[K] K :=
    { toFun := fun z => β' z.1
      map_add' := by
        intro z1 z2
        exact map_add β' z1.1 z2.1
      map_smul' := by
        intro c z
        exact map_smul β' c z.1 }
  have hβker_v : βker ⟨v, hvker⟩ ≠ 0 := by
    change β v ≠ 0
    exact hβv
  have hsurj : Function.Surjective βker := by
    intro t
    let a : K := βker ⟨v, hvker⟩
    have ha : a ≠ 0 := hβker_v
    refine ⟨(t / a) • (⟨v, hvker⟩ : LinearMap.ker τ), ?_⟩
    simp only [map_smul, smul_eq_mul]
    exact div_mul_cancel₀ t ha
  have hrange_top : LinearMap.range βker = ⊤ :=
    LinearMap.range_eq_top.mpr hsurj
  have hfin_range : Module.finrank K (LinearMap.range βker) = 1 := by
    rw [hrange_top]
    simp only [finrank_top, Module.finrank_self]
  have hUfin : Module.finrank K U =
      Module.finrank K (LinearMap.ker βker) := by
    let eU : U ≃ₗ[K] LinearMap.ker βker :=
      { toFun := fun z => ⟨⟨z.1, z.2.1⟩, z.2.2⟩
        invFun := fun w => ⟨w.1.1, w.1.2, w.2⟩
        left_inv := by intro z; rfl
        right_inv := by intro w; rfl
        map_add' := by intro z1 z2; rfl
        map_smul' := by intro c z; rfl }
    exact eU.finrank_eq
  have hβker_ne : βker ≠ 0 := by
    intro h0
    have hval : βker ⟨v, hvker⟩ = 0 := by
      rw [h0]
      rfl
    change β v = 0 at hval
    exact hβv hval
  have hdual := Module.Dual.finrank_ker_add_one_of_ne_zero (K := K)
    (V₁ := LinearMap.ker τ) (f := βker) hβker_ne
  have hker_tau : Module.finrank K (LinearMap.ker τ) =
      Module.finrank K U + 1 := by
    rw [← hdual, ← hUfin]
  have hrn_tau := τ.finrank_range_add_finrank_ker
  have htensor : Module.finrank K (Y ⊗[K] X) =
      Module.finrank K Y * Module.finrank K X := Module.finrank_tensorProduct
  have hsum : Module.finrank K (LinearMap.range τ) +
      (Module.finrank K U + 1) = Module.finrank K Y * Module.finrank K X := by
    rw [← htensor, ← hrn_tau, hker_tau]
  have hle : 5 + (Module.finrank K U + 1) ≤
      Module.finrank K (LinearMap.range τ) + (Module.finrank K U + 1) := by
    rw [hsum]
    have harith : 5 + (Module.finrank K U + 1) = Module.finrank K U + 6 := by
      rw [Nat.add_comm 5 (Module.finrank K U + 1), Nat.add_assoc]
    rw [harith]
    exact hUbound
  exact Nat.le_of_add_le_add_right hle

end PeirceDefectBoundTheorem
