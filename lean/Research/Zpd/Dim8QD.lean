import Research.Zpd.Dim8Defects

/-!
# Exact defect of `Q_D = M₂(D)` for a purely inseparable quadratic extension

This file formalizes Theorem `thm:qd` of `papers/zpd-dim8-nonsplit.tex`:

Let `F` be a field of characteristic two, `c ∈ F \ F²`, and `D = F(α)` with
`α² = c`. Then `Q_D = M₂(D)` is zpd, not 2-zpd, and
`rank T = 14`, `dim ker T = 50`, `dim W₀ = 48`, `δ = 2`.

The proof mirrors the `D₈` computation: block vectors in
`Q_D = M₂ ⊕ α M₂` give 36 independent zero-product tensors and twelve
explicit extra zero pairs give the remaining 12 dimensions.  Two derivational
functionals give the upper bound `dim W₀ ≤ 48`.
-/

open scoped TensorProduct
open Matrix Zpd.Models

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.style.openClassical false
set_option linter.unusedSimpArgs false

namespace Zpd
open Dim8Defects
namespace Dim8QD

noncomputable section

variable {F D : Type*} [Field F] [Field D] [Algebra F D]

/-! ## Data attached to a purely inseparable quadratic extension -/

/-- Structure bundling a generator `α`, its parameter `c`, and the
inseparable derivation `d`. -/
structure QDData where
  α : D
  c : F
  α_sq : α ^ 2 = algebraMap F D c
  c_nonsquare : ¬ IsSquare c
  span : ∀ x : D, ∃ r s : F, x = algebraMap F D r + algebraMap F D s * α
  α_notMem : α ∉ Set.range (algebraMap F D)
  d : D →ₗ[F] D
  d_deriv : ∀ x y : D, d (x * y) = d x * y + x * d y
  d_alpha : d α = 1
  d_alg : ∀ r : F, d (algebraMap F D r) = 0

lemma alpha_notMem_of_nonsquare (α : D) (c : F)
    (hαsq : α ^ 2 = algebraMap F D c) (hc : ¬ IsSquare c) :
    α ∉ Set.range (algebraMap F D) := by
  rintro ⟨r, rfl⟩
  apply hc
  refine ⟨r, ?_⟩
  have h := hαsq
  rw [← map_pow] at h
  have h' := FaithfulSMul.algebraMap_injective F D h
  simpa [pow_two] using h'.symm

/-- Construct `QDData` from a purely inseparable quadratic extension. -/
noncomputable def mkQDData [Algebra.IsQuadraticExtension F D]
    [IsPurelyInseparable F D] [CharP F 2] : QDData (F := F) (D := D) := by
  classical
  have hns : ¬ Algebra.IsSeparable F D :=
    not_isSeparable_of_isPurelyInseparable (F := F) (L := D)
  choose α c d hαsq hc hspan hdα hdF hd_leib _ _ _ using
    exists_inseparable_derivation (F := F) (L := D) hns
  exact {
    α := α
    c := c
    α_sq := hαsq
    c_nonsquare := hc
    span := hspan
    α_notMem := alpha_notMem_of_nonsquare α c hαsq hc
    d := d
    d_deriv := hd_leib
    d_alpha := hdα
    d_alg := hdF }

variable (Q : QDData (F := F) (D := D))

/-! ## Coordinates on `D` and on `Q_D = M₂(D)` -/

/-- The linear map `(r,s) ↦ r + s α : F² → D`. -/
def dSpanLin : (Fin 2 → F) →ₗ[F] D where
  toFun f := algebraMap F D (f 0) + algebraMap F D (f 1) * Q.α
  map_add' f g := by
    simp only [Pi.add_apply, map_add]
    ring
  map_smul' a f := by
    simp only [Pi.smul_apply, smul_eq_mul, map_mul, RingHom.id_apply]
    rw [Algebra.smul_def]
    ring

@[simp] lemma dSpanLin_apply (f : Fin 2 → F) :
    dSpanLin Q f = algebraMap F D (f 0) + algebraMap F D (f 1) * Q.α := rfl

lemma dSpanLin_injective : Function.Injective (dSpanLin Q) := by
  intro f g h
  have hc := Zpd.coord_unique (F := F) (L := D) (α := Q.α) Q.α_notMem h
  funext k
  fin_cases k
  · simpa using hc.1
  · simpa using hc.2

lemma dSpanLin_surjective : Function.Surjective (dSpanLin Q) := by
  intro x
  obtain ⟨r, s, hx⟩ := Q.span x
  refine ⟨fun k => if k = 0 then r else s, ?_⟩
  simpa [dSpanLin] using hx.symm

/-- Coordinate equivalence `D ≃ₗ (Fin 2 → F)` sent by `(r,s) ↦ r + s α`. -/
noncomputable def dCoord : D ≃ₗ[F] (Fin 2 → F) :=
  (LinearEquiv.ofBijective (dSpanLin Q) ⟨dSpanLin_injective Q, dSpanLin_surjective Q⟩).symm

@[simp] lemma dCoord_dSpanLin (f : Fin 2 → F) : dCoord Q (dSpanLin Q f) = f := by
  let e := LinearEquiv.ofBijective (dSpanLin Q)
    ⟨dSpanLin_injective Q, dSpanLin_surjective Q⟩
  change e.symm (dSpanLin Q f) = f
  have hL : e f = dSpanLin Q f :=
    LinearEquiv.ofBijective_apply (f := dSpanLin Q) f
  rw [← hL]
  exact LinearEquiv.symm_apply_apply e f

@[simp] lemma dSpanLin_dCoord (x : D) : dSpanLin Q (dCoord Q x) = x := by
  let e := LinearEquiv.ofBijective (dSpanLin Q)
    ⟨dSpanLin_injective Q, dSpanLin_surjective Q⟩
  change dSpanLin Q (e.symm x) = x
  have hL : e (e.symm x) = dSpanLin Q (e.symm x) :=
    LinearEquiv.ofBijective_apply (f := dSpanLin Q) (e.symm x)
  rw [← hL]
  exact LinearEquiv.apply_symm_apply e x

lemma dCoord_dElem (a b : F) (k : Fin 2) :
    dCoord Q (algebraMap F D a + algebraMap F D b * Q.α) k =
      if k = 0 then a else b := by
  have h : algebraMap F D a + algebraMap F D b * Q.α =
      dSpanLin Q (fun e : Fin 2 => if e = 0 then a else b) := by
    simp [dSpanLin]
  rw [h, dCoord_dSpanLin]

/-- The algebra `Q_D = M₂(D)` written entrywise as `A + α B`. -/
def qdOf (A B : Matrix (Fin 2) (Fin 2) F) : Matrix (Fin 2) (Fin 2) D :=
  Matrix.of fun i j => algebraMap F D (A i j) + algebraMap F D (B i j) * Q.α

lemma qdOf_apply (A B : Matrix (Fin 2) (Fin 2) F) (i j : Fin 2) :
    qdOf Q A B i j = algebraMap F D (A i j) + algebraMap F D (B i j) * Q.α := rfl

lemma qdOf_eq_zero_iff (A B : Matrix (Fin 2) (Fin 2) F) :
    qdOf Q A B = 0 ↔ A = 0 ∧ B = 0 := by
  constructor
  · intro h
    constructor
    · ext i j
      have h' := congrFun (congrFun h i) j
      have hc := Zpd.coord_unique (F := F) (L := D) (α := Q.α) Q.α_notMem
        (r := A i j) (s := B i j) (r' := 0) (s' := 0) (by
          simpa [qdOf] using h')
      simpa using hc.1
    · ext i j
      have h' := congrFun (congrFun h i) j
      have hc := Zpd.coord_unique (F := F) (L := D) (α := Q.α) Q.α_notMem
        (r := A i j) (s := B i j) (r' := 0) (s' := 0) (by
          simpa [qdOf] using h')
      simpa using hc.2
  · rintro ⟨rfl, rfl⟩
    ext i j
    simp [qdOf]

lemma dElem_mul (a b a' b' : F) :
    (algebraMap F D a + algebraMap F D b * Q.α) *
      (algebraMap F D a' + algebraMap F D b' * Q.α) =
    algebraMap F D (a * a' + Q.c * (b * b')) +
      algebraMap F D (a * b' + b * a') * Q.α := by
  have hα : Q.α * Q.α = algebraMap F D Q.c := by
    rw [← pow_two, Q.α_sq]
  calc
    (algebraMap F D a + algebraMap F D b * Q.α) *
        (algebraMap F D a' + algebraMap F D b' * Q.α)
        = algebraMap F D (a * a') + algebraMap F D (a * b' + b * a') * Q.α
          + algebraMap F D (b * b') * (Q.α * Q.α) := by
      simp only [map_add, map_mul]
      ring
    _ = algebraMap F D (a * a') + algebraMap F D (a * b' + b * a') * Q.α
          + algebraMap F D (b * b') * algebraMap F D Q.c := by rw [hα]
    _ = algebraMap F D (a * a' + Q.c * (b * b')) +
          algebraMap F D (a * b' + b * a') * Q.α := by
      simp only [map_add, map_mul]
      ring

lemma qdOf_mul (A B C E : Matrix (Fin 2) (Fin 2) F) :
    qdOf Q A B * qdOf Q C E =
      qdOf Q (A * C + Q.c • (B * E)) (A * E + B * C) := by
  ext i j
  simp only [qdOf, Matrix.of_apply, Matrix.mul_apply, Matrix.add_apply,
    Matrix.smul_apply, smul_eq_mul]
  simp_rw [dElem_mul Q]
  simp only [map_add, map_mul, map_sum, Finset.sum_add_distrib]
  simp only [← Finset.sum_mul, Finset.sum_add_distrib, ← Finset.mul_sum]

end

end Dim8QD
end Zpd

namespace Zpd
open Dim8Defects
namespace Dim8QD

noncomputable section

/-! ## Coordinates on `Q_D`, lifts, and the 36 block vectors -/

section QDCoordinates

variable {F D : Type*} [Field F] [Field D] [Algebra F D]
variable (Q : QDData (F := F) (D := D))

/-- Coordinates on `Q_D = M₂(D)`, with index `(row, col, e)` where `e = 0`
is the constant part and `e = 1` the `α`-part. -/
def qdCoordFun (X : Matrix (Fin 2) (Fin 2) D) (p : D8Idx) : F :=
  dCoord Q (X p.1 p.2.1) p.2.2

def qdCoordInv (f : D8Idx → F) : Matrix (Fin 2) (Fin 2) D :=
  Matrix.of fun i j => dSpanLin Q (fun e : Fin 2 => f (i, j, e))

lemma qdCoordFun_inv (f : D8Idx → F) : qdCoordFun Q (qdCoordInv Q f) = f := by
  funext p
  obtain ⟨i, j, e⟩ := p
  have h := dCoord_dElem Q (f (i, j, 0)) (f (i, j, 1)) e
  fin_cases e
  · simpa [qdCoordFun, qdCoordInv, dSpanLin] using h
  · simpa [qdCoordFun, qdCoordInv, dSpanLin] using h

lemma qdCoordInv_fun (X : Matrix (Fin 2) (Fin 2) D) :
    qdCoordInv Q (qdCoordFun Q X) = X := by
  ext i j
  have h := dSpanLin_dCoord Q (X i j)
  simpa [qdCoordInv, qdCoordFun] using h

lemma qdCoordFun_add (X Y : Matrix (Fin 2) (Fin 2) D) :
    qdCoordFun Q (X + Y) = qdCoordFun Q X + qdCoordFun Q Y := by
  funext p
  obtain ⟨i, j, e⟩ := p
  simp [qdCoordFun, Matrix.add_apply]

lemma qdCoordFun_smul (a : F) (X : Matrix (Fin 2) (Fin 2) D) :
    qdCoordFun Q (a • X) = a • qdCoordFun Q X := by
  funext p
  obtain ⟨i, j, e⟩ := p
  simp [qdCoordFun, Matrix.smul_apply]

/-- Coordinate equivalence `Q_D ≃ₗ (D8Idx → F)`. -/
noncomputable def qdCoord : Matrix (Fin 2) (Fin 2) D ≃ₗ[F] (D8Idx → F) where
  toFun := qdCoordFun Q
  map_add' := qdCoordFun_add Q
  map_smul' := qdCoordFun_smul Q
  invFun := qdCoordInv Q
  left_inv := qdCoordInv_fun Q
  right_inv := qdCoordFun_inv Q

@[simp] lemma qdCoord_apply (X : Matrix (Fin 2) (Fin 2) D) (p : D8Idx) :
    qdCoord Q X p = qdCoordFun Q X p := rfl

@[simp] lemma qdCoord_symm_apply (f : D8Idx → F) :
    (qdCoord Q).symm f = qdCoordInv Q f := rfl

noncomputable def qdBasis :
    Module.Basis D8Idx F (Matrix (Fin 2) (Fin 2) D) :=
  Module.Basis.ofEquivFun (qdCoord Q)

@[simp] lemma qdBasis_repr_apply (X : Matrix (Fin 2) (Fin 2) D) (p : D8Idx) :
    (qdBasis Q).repr X p = qdCoordFun Q X p := by
  simp [qdBasis, qdCoord]

noncomputable def qdTensorCoord :
    (Matrix (Fin 2) (Fin 2) D ⊗[F] Matrix (Fin 2) (Fin 2) D) ≃ₗ[F]
      (D8Idx × D8Idx → F) :=
  ((qdBasis Q).tensorProduct (qdBasis Q)).equivFun

lemma qdTensorCoord_tmul (x y : Matrix (Fin 2) (Fin 2) D) (p q : D8Idx) :
    qdTensorCoord Q (x ⊗ₜ[F] y) (p, q) =
      qdCoordFun Q y q * qdCoordFun Q x p := by
  simp [qdTensorCoord, qdBasis, Module.Basis.equivFun_apply, qdCoord,
    Module.Basis.tensorProduct_repr_tmul_apply]

/-! ### Coordinates of `qdOf Q A B` and of the lifts -/

lemma qdCoordFun_qdOf (A B : Matrix (Fin 2) (Fin 2) F) (p : D8Idx) :
    qdCoordFun Q (qdOf Q A B) p =
      if p.2.2 = 0 then A p.1 p.2.1 else B p.1 p.2.1 := by
  obtain ⟨i, j, e⟩ := p
  simp only [qdCoordFun, qdOf, Matrix.of_apply, dCoord_dElem]

@[simp] lemma qdOf_zero : qdOf Q (0 : Matrix (Fin 2) (Fin 2) F) 0 = 0 :=
  (qdOf_eq_zero_iff Q _ _).mpr ⟨rfl, rfl⟩

/-- Lift `A ↦ A` of `M₂(F)` into `Q_D`. -/
def qlift0 : Matrix (Fin 2) (Fin 2) F →ₗ[F] Matrix (Fin 2) (Fin 2) D where
  toFun A := qdOf Q A 0
  map_add' A B := by
    ext i j
    simp only [qdOf, Matrix.of_apply, Matrix.add_apply, Matrix.zero_apply, map_add,
      map_zero, zero_mul, mul_zero, add_zero, zero_add]
  map_smul' c A := by
    ext i j
    simp only [qdOf, Matrix.of_apply, Matrix.smul_apply, Matrix.zero_apply,
      smul_eq_mul, map_mul, map_zero, zero_mul, mul_zero, add_zero, zero_add,
      RingHom.id_apply, Algebra.smul_def]

/-- Lift `A ↦ α A` of `M₂(F)` into `Q_D`. -/
def qlift1 : Matrix (Fin 2) (Fin 2) F →ₗ[F] Matrix (Fin 2) (Fin 2) D where
  toFun A := qdOf Q 0 A
  map_add' A B := by
    ext i j
    simp only [qdOf, Matrix.of_apply, Matrix.add_apply, Matrix.zero_apply, map_add,
      map_zero, zero_mul, mul_zero, add_zero, zero_add]
    ring
  map_smul' c A := by
    ext i j
    simp only [qdOf, Matrix.of_apply, Matrix.smul_apply, Matrix.zero_apply,
      smul_eq_mul, map_mul, map_zero, zero_mul, mul_zero, add_zero, zero_add,
      RingHom.id_apply, Algebra.smul_def]
    ring

@[simp] lemma qlift0_apply (A : Matrix (Fin 2) (Fin 2) F) :
    qlift0 Q A = qdOf Q A 0 := rfl

@[simp] lemma qlift1_apply (A : Matrix (Fin 2) (Fin 2) F) :
    qlift1 Q A = qdOf Q 0 A := rfl

@[simp] lemma qlift0_zero : qlift0 Q (0 : Matrix (Fin 2) (Fin 2) F) = 0 :=
  qdOf_zero Q

@[simp] lemma qlift1_zero : qlift1 Q (0 : Matrix (Fin 2) (Fin 2) F) = 0 :=
  qdOf_zero Q

lemma qdCoordFun_qlift0 (A : Matrix (Fin 2) (Fin 2) F) (p : D8Idx) :
    qdCoordFun Q (qlift0 Q A) p = if p.2.2 = 0 then A p.1 p.2.1 else 0 := by
  obtain ⟨i, j, e⟩ := p
  simp [qlift0_apply, qdCoordFun_qdOf]

lemma qdCoordFun_qlift1 (A : Matrix (Fin 2) (Fin 2) F) (p : D8Idx) :
    qdCoordFun Q (qlift1 Q A) p = if p.2.2 = 0 then 0 else A p.1 p.2.1 := by
  obtain ⟨i, j, e⟩ := p
  simp [qlift1_apply, qdCoordFun_qdOf]

/-- The lift indexed by `e : Fin 2`. -/
def qliftE (e : Fin 2) : Matrix (Fin 2) (Fin 2) F →ₗ[F] Matrix (Fin 2) (Fin 2) D :=
  if e = 0 then qlift0 Q else qlift1 Q

@[simp] lemma qliftE_zero (A : Matrix (Fin 2) (Fin 2) F) :
    qliftE Q 0 A = qlift0 Q A := by simp [qliftE]

@[simp] lemma qliftE_one (A : Matrix (Fin 2) (Fin 2) F) :
    qliftE Q 1 A = qlift1 Q A := by
  have h : (1 : Fin 2) ≠ 0 := fun h => absurd (congrArg Fin.val h) (by norm_num)
  simp [qliftE, h]

lemma qdCoordFun_qliftE (e : Fin 2) (A : Matrix (Fin 2) (Fin 2) F) (p : D8Idx) :
    qdCoordFun Q (qliftE Q e A) p =
      if p.2.2 = e then A p.1 p.2.1 else 0 := by
  obtain ⟨i, j, e'⟩ := p
  by_cases he : e = 0
  · subst he
    rw [qliftE_zero, qdCoordFun_qlift0]
  · have he1 : e = 1 := by
      fin_cases e
      · exact absurd rfl he
      · rfl
    subst he1
    rw [qliftE_one, qdCoordFun_qlift1]
    fin_cases e' <;> simp

lemma qlift0_mul_qlift0 (A B : Matrix (Fin 2) (Fin 2) F) :
    qlift0 Q A * qlift0 Q B = qlift0 Q (A * B) := by
  rw [qlift0_apply, qlift0_apply, qdOf_mul Q]
  simp only [qlift0_apply, qlift1_apply, mul_zero, zero_mul, zero_add, add_zero, smul_zero]

lemma qlift0_mul_qlift1 (A B : Matrix (Fin 2) (Fin 2) F) :
    qlift0 Q A * qlift1 Q B = qlift1 Q (A * B) := by
  rw [qlift0_apply, qlift1_apply, qdOf_mul Q]
  simp only [qlift0_apply, qlift1_apply, mul_zero, zero_mul, zero_add, add_zero, smul_zero]

lemma qlift1_mul_qlift0 (A B : Matrix (Fin 2) (Fin 2) F) :
    qlift1 Q A * qlift0 Q B = qlift1 Q (A * B) := by
  rw [qlift0_apply, qlift1_apply, qdOf_mul Q]
  simp only [qlift0_apply, qlift1_apply, mul_zero, zero_mul, zero_add, add_zero, smul_zero]

lemma qlift1_mul_qlift1 (A B : Matrix (Fin 2) (Fin 2) F) :
    qlift1 Q A * qlift1 Q B = qlift0 Q (Q.c • (A * B)) := by
  rw [qlift0_apply, qlift1_apply, qlift1_apply, qdOf_mul Q]
  simp only [qlift0_apply, qlift1_apply, mul_zero, zero_mul, zero_add, add_zero, smul_zero]

lemma qliftE_mul_zero (a b : Fin 2) {u v : Matrix (Fin 2) (Fin 2) F}
    (huv : u * v = 0) (hvu : v * u = 0) :
    (qliftE Q a u) * (qliftE Q b v) = 0 ∧
      (qliftE Q b v) * (qliftE Q a u) = 0 := by
  have ha : a = 0 ∨ a = 1 := by fin_cases a <;> simp
  have hb : b = 0 ∨ b = 1 := by fin_cases b <;> simp
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · simp only [qliftE_zero, qlift0_mul_qlift0, huv, hvu, qlift0_zero, and_self]
  · simp only [qliftE_zero, qliftE_one, qlift0_mul_qlift1, qlift1_mul_qlift0,
      huv, hvu, qlift1_zero, and_self]
  · simp only [qliftE_zero, qliftE_one, qlift0_mul_qlift1, qlift1_mul_qlift0,
      huv, hvu, qlift1_zero, and_self]
  · simp only [qliftE_one, qlift1_mul_qlift1, huv, hvu, smul_zero, qlift0_zero, and_self]

/-- The `(a,b)` block vector in `Q_D ⊗ Q_D`, for all four blocks. -/
def qblockVec (a b : Fin 2) (i : Fin 9) :
    Matrix (Fin 2) (Fin 2) D ⊗[F] Matrix (Fin 2) (Fin 2) D :=
  ∑ r : Fin 9, Bmat (F := F) i r •
    (qliftE Q a (m2U (F := F) r) ⊗ₜ[F] qliftE Q b (m2V (F := F) r))

lemma qblockVec_mem_W0 (a b : Fin 2) (i : Fin 9) :
    qblockVec Q a b i ∈ ZpdPaper.W0 F (Matrix (Fin 2) (Fin 2) D) := by
  unfold qblockVec
  refine Submodule.sum_mem _ ?_
  intro r _
  refine Submodule.smul_mem _ _ ?_
  obtain ⟨huv, hvu⟩ := m2_pair_zero (F := F) r
  obtain ⟨h1, h2⟩ := qliftE_mul_zero Q a b huv hvu
  exact Submodule.subset_span ⟨qliftE Q a (m2U r), qliftE Q b (m2V r), h1, h2, rfl⟩

/-- Tensor-coordinate functional on `Q_D ⊗ Q_D`. -/
def qTensorCoordFun (p q : D8Idx) :
    (Matrix (Fin 2) (Fin 2) D ⊗[F] Matrix (Fin 2) (Fin 2) D) →ₗ[F] F :=
  (LinearMap.proj (p, q)).comp (qdTensorCoord Q).toLinearMap

@[simp] lemma qTensorCoordFun_tmul (p q : D8Idx)
    (x y : Matrix (Fin 2) (Fin 2) D) :
    qTensorCoordFun Q p q (x ⊗ₜ[F] y) =
      qdCoordFun Q y q * qdCoordFun Q x p := by
  simp [qTensorCoordFun, qdTensorCoord_tmul]

lemma qTensorCoordFun_qblockVec (a b : Fin 2) (i : Fin 9) (p q : D8Idx) :
    qTensorCoordFun Q p q (qblockVec Q a b i) =
      if p.2.2 = a ∧ q.2.2 = b then
        ∑ r : Fin 9, Bmat (F := F) i r *
          (m2Coord (m2V (F := F) r) (q.1, q.2.1) *
            m2Coord (m2U (F := F) r) (p.1, p.2.1))
      else 0 := by
  unfold qblockVec
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    qTensorCoordFun_tmul, qdCoordFun_qliftE, m2Coord_apply_pair]
  by_cases h : p.2.2 = a ∧ q.2.2 = b
  · rw [if_pos h]
    refine Finset.sum_congr rfl ?_
    intro r _
    simp [h.1, h.2]
  · rw [if_neg h]
    refine Finset.sum_eq_zero ?_
    intro r _
    by_cases hp : p.2.2 = a
    · have hq : q.2.2 ≠ b := fun hq => h ⟨hp, hq⟩
      simp [hp, hq]
    · simp [hp]

lemma qblockVec_pivot_coord (a b : Fin 2) (i j : Fin 9) :
    qTensorCoordFun Q ((pivotA j).1, (pivotA j).2, a)
      ((pivotB j).1, (pivotB j).2, b) (qblockVec Q a b i) =
      if i = j then (1 : F) else 0 := by
  rw [qTensorCoordFun_qblockVec]
  rw [if_pos ⟨rfl, rfl⟩]
  simpa [m2Coord_apply_pair] using sum_BP (F := F) i j

lemma qTensorCoordFun_qblockVec_of_tag_ne {a b a' b' : Fin 2}
    (h : a ≠ a' ∨ b ≠ b') (i : Fin 9) (p q : D8Idx)
    (hp : p.2.2 = a') (hq : q.2.2 = b') :
    qTensorCoordFun Q p q (qblockVec Q a b i) = 0 := by
  rw [qTensorCoordFun_qblockVec]
  rw [if_neg]
  rintro ⟨h1, h2⟩
  rcases h with h | h
  · exact h (h1.symm.trans hp)
  · exact h (h2.symm.trans hq)

end QDCoordinates

end

end Dim8QD
end Zpd

namespace Zpd
open Dim8Defects
namespace Dim8QD

noncomputable section

/-! ## Independence of the 36 block vectors in `Q_D ⊗ Q_D` -/

section QDBlock36

variable {F D : Type*} [Field F] [Field D] [Algebra F D]
variable (Q : QDData (F := F) (D := D))

/-- The four block tags `(0,0)`, `(0,1)`, `(1,0)`, `(1,1)`. -/
def qBlockTag : Fin 4 → Fin 2 × Fin 2 :=
  ![(0, 0), (0, 1), (1, 0), (1, 1)]

lemma qBlockTag_ne_of_ne {t t' : Fin 4} (h : t ≠ t') :
    (qBlockTag t).1 ≠ (qBlockTag t').1 ∨ (qBlockTag t).2 ≠ (qBlockTag t').2 := by
  fin_cases t <;> fin_cases t' <;> simp_all [qBlockTag]

/-- The 36 block vectors. -/
def qU36 (s : Fin 4 × Fin 9) :
    Matrix (Fin 2) (Fin 2) D ⊗[F] Matrix (Fin 2) (Fin 2) D :=
  qblockVec Q (qBlockTag s.1).1 (qBlockTag s.1).2 s.2

lemma qU36_mem_W0 (s : Fin 4 × Fin 9) :
    qU36 Q s ∈ ZpdPaper.W0 F (Matrix (Fin 2) (Fin 2) D) :=
  qblockVec_mem_W0 Q _ _ s.2

/-- The 36 coordinate functionals dual to the block vectors. -/
def qF36 (s : Fin 4 × Fin 9) :
    (Matrix (Fin 2) (Fin 2) D ⊗[F] Matrix (Fin 2) (Fin 2) D) →ₗ[F] F :=
  qTensorCoordFun Q ((pivotA s.2).1, (pivotA s.2).2, (qBlockTag s.1).1)
    ((pivotB s.2).1, (pivotB s.2).2, (qBlockTag s.1).2)

lemma qF36_qU36 (i j : Fin 4 × Fin 9) :
    qF36 Q j (qU36 Q i) = if i = j then (1 : F) else 0 := by
  rcases i with ⟨ti, ii⟩
  rcases j with ⟨tj, jj⟩
  simp only [qU36, qF36]
  by_cases ht : ti = tj
  · subst ht
    by_cases hi : ii = jj
    · subst hi
      rw [if_pos rfl, qblockVec_pivot_coord, if_pos rfl]
    · have hsum : ¬ ((ti, ii) = (ti, jj)) := by
        intro h; exact hi (Prod.mk.inj h).2
      rw [if_neg hsum, qblockVec_pivot_coord, if_neg hi]
  · have hsum : ¬ ((ti, ii) = (tj, jj)) := by
      intro h; exact ht (Prod.mk.inj h).1
    rw [if_neg hsum]
    exact qTensorCoordFun_qblockVec_of_tag_ne Q (qBlockTag_ne_of_ne ht) ii _ _ rfl rfl

lemma qU36_linearIndependent :
    LinearIndependent F (qU36 Q) := by
  apply linearIndependent_of_eval (qU36 Q) (qF36 Q)
  intro i j
  exact qF36_qU36 Q i j

end QDBlock36

end

end Dim8QD
end Zpd

namespace Zpd
open Dim8Defects
namespace Dim8QD

noncomputable section

/-! ## The twelve extra zero pairs in `Q_D` -/

section QDExtras

variable {F D : Type*} [Field F] [Field D] [Algebra F D] [CharP F 2]
variable (Q : QDData (F := F) (D := D))

/-- Constant parts `X₀` of the twelve extra `Q_D` zero pairs. -/
def qX0 : Fin 12 → Matrix (Fin 2) (Fin 2) F :=
  ![ matE 0 1 1 + matE 1 1 1,
     matE 0 1 1 + matE 1 1 1,
     matE 0 0 1 + matE 0 1 1,
     matE 1 0 Q.c + matE 1 1 Q.c,
     matE 1 1 1,
     matE 1 1 1,
     matE 0 1 1,
     matE 0 1 1,
     matE 0 0 1,
     matE 1 0 Q.c,
     matE 0 1 1,
     matE 1 1 Q.c ]

/-- `α`-parts `X₁` of the twelve extra `Q_D` zero pairs. -/
def qX1 : Fin 12 → Matrix (Fin 2) (Fin 2) F :=
  ![ matE 0 0 1 + matE 1 0 1,
     matE 0 0 1 + matE 1 0 1,
     matE 1 0 1 + matE 1 1 1,
     matE 0 0 1 + matE 0 1 1,
     matE 1 0 1,
     matE 1 0 1,
     matE 0 0 1,
     matE 0 0 1,
     matE 1 0 1,
     matE 0 0 1,
     matE 1 1 1,
     matE 0 1 1 ]

/-- Constant parts `Y₀` of the twelve extra `Q_D` zero pairs. -/
def qY0 : Fin 12 → Matrix (Fin 2) (Fin 2) F :=
  ![ matE 0 0 1 + matE 0 1 1,
     matE 1 0 Q.c + matE 1 1 Q.c,
     matE 0 1 1 + matE 1 1 1,
     matE 0 1 1 + matE 1 1 1,
     matE 0 0 1,
     matE 1 0 Q.c,
     matE 0 1 1,
     matE 1 1 Q.c,
     matE 1 1 1,
     matE 1 1 1,
     matE 0 1 1,
     matE 0 1 1 ]

/-- `α`-parts `Y₁` of the twelve extra `Q_D` zero pairs. -/
def qY1 : Fin 12 → Matrix (Fin 2) (Fin 2) F :=
  ![ matE 1 0 1 + matE 1 1 1,
     matE 0 0 1 + matE 0 1 1,
     matE 0 0 1 + matE 1 0 1,
     matE 0 0 1 + matE 1 0 1,
     matE 1 0 1,
     matE 0 0 1,
     matE 1 1 1,
     matE 0 1 1,
     matE 1 0 1,
     matE 1 0 1,
     matE 0 0 1,
     matE 0 0 1 ]

/-- First factors in `Q_D` of the twelve extra zero pairs. -/
def qExtraU (r : Fin 12) : Matrix (Fin 2) (Fin 2) D :=
  qdOf Q (qX0 Q r) (qX1 r)

/-- Second factors in `Q_D` of the twelve extra zero pairs. -/
def qExtraV (r : Fin 12) : Matrix (Fin 2) (Fin 2) D :=
  qdOf Q (qY0 Q r) (qY1 r)

/-- The twelve extra zero-pair tensors. -/
def qExtraTensor (r : Fin 12) :
    Matrix (Fin 2) (Fin 2) D ⊗[F] Matrix (Fin 2) (Fin 2) D :=
  qExtraU Q r ⊗ₜ[F] qExtraV Q r

set_option maxHeartbeats 2000000 in
lemma qExtra_zero (r : Fin 12) :
    qExtraU Q r * qExtraV Q r = 0 ∧ qExtraV Q r * qExtraU Q r = 0 := by
  have h2 : (2 : F) = 0 := CharP.cast_eq_zero F 2
  fin_cases r <;>
    (constructor <;>
      (rw [qExtraU, qExtraV, qdOf_mul Q, qdOf_eq_zero_iff Q]
       constructor
       all_goals
         ext i j
         fin_cases i <;> fin_cases j <;>
           simp only [qX0, qX1, qY0, qY1, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
             Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_succ,
             Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons, Matrix.of_apply,
             Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply,
             Matrix.zero_apply, Fin.sum_univ_two, matE_apply, Prod.mk.injEq,
             if_true, if_false, ↓reduceIte, Fin.reduceEq, one_mul, mul_one,
             mul_zero, zero_mul, add_zero, zero_add, neg_zero, mul_neg, neg_mul,
             add_neg_cancel, and_self, true_and, and_true, and_false, false_and,
             smul_eq_mul] <;>
           ring_nf <;>
           simp [h2]))

lemma qExtraTensor_mem_W0 (r : Fin 12) :
    qExtraTensor Q r ∈ ZpdPaper.W0 F (Matrix (Fin 2) (Fin 2) D) := by
  obtain ⟨h1, h2⟩ := qExtra_zero Q r
  exact Submodule.subset_span ⟨qExtraU Q r, qExtraV Q r, h1, h2, rfl⟩

lemma qc_ne_zero : Q.c ≠ 0 := by
  intro h0
  apply Q.c_nonsquare
  exact ⟨0, by rw [h0, mul_zero]⟩

end QDExtras

end

end Dim8QD
end Zpd

namespace Zpd
open Dim8Defects
namespace Dim8QD

noncomputable section

/-! ## The twelve extra functionals for `Q_D` -/

section QDExtras2

variable {F D : Type*} [Field F] [Field D] [Algebra F D] [CharP F 2]
variable (Q : QDData (F := F) (D := D))

/-- The `(0,0)` tensor-coordinate functional. -/
def qCoord00 (p q : Fin 2 × Fin 2) :
    (Matrix (Fin 2) (Fin 2) D ⊗[F] Matrix (Fin 2) (Fin 2) D) →ₗ[F] F :=
  qTensorCoordFun Q (p.1, p.2, 0) (q.1, q.2, 0)

/-- The `(0,1)` tensor-coordinate functional. -/
def qCoord01 (p q : Fin 2 × Fin 2) :
    (Matrix (Fin 2) (Fin 2) D ⊗[F] Matrix (Fin 2) (Fin 2) D) →ₗ[F] F :=
  qTensorCoordFun Q (p.1, p.2, 0) (q.1, q.2, 1)

/-- The six annihilator functionals supported on block `(0,0)`. -/
def qAnn0 (j : Fin 6) :
    (Matrix (Fin 2) (Fin 2) D ⊗[F] Matrix (Fin 2) (Fin 2) D) →ₗ[F] F :=
  qCoord00 Q (aP1 j) (aQ1 j) + qCoord00 Q (aP2 j) (aQ2 j)

/-- The six annihilator functionals supported on block `(0,1)`. -/
def qAnn1 (j : Fin 6) :
    (Matrix (Fin 2) (Fin 2) D ⊗[F] Matrix (Fin 2) (Fin 2) D) →ₗ[F] F :=
  qCoord01 Q (aP1 j) (aQ1 j) + qCoord01 Q (aP2 j) (aQ2 j)

/-- The twelve functionals separating the extras. -/
def qFExtra : Fin 12 →
    (Matrix (Fin 2) (Fin 2) D ⊗[F] Matrix (Fin 2) (Fin 2) D) →ₗ[F] F :=
  ![ qAnn1 Q 4, qAnn0 Q 4, qAnn1 Q 5, qAnn0 Q 5,
     qAnn1 Q 3, qAnn0 Q 3, qAnn1 Q 0, qAnn0 Q 0,
     qAnn1 Q 1, qAnn0 Q 1, qAnn1 Q 2, qAnn0 Q 2 ]

lemma qAnn0_qExtraTensor (j : Fin 6) (r : Fin 12) :
    qAnn0 Q j (qExtraTensor Q r) =
      qX0 Q r (aP1 j).1 (aP1 j).2 * qY0 Q r (aQ1 j).1 (aQ1 j).2 +
        qX0 Q r (aP2 j).1 (aP2 j).2 * qY0 Q r (aQ2 j).1 (aQ2 j).2 := by
  simp [qAnn0, qCoord00, qExtraTensor, qExtraU, qExtraV, qTensorCoordFun_tmul,
    qdCoordFun_qdOf, mul_comm]

lemma qAnn1_qExtraTensor (j : Fin 6) (r : Fin 12) :
    qAnn1 Q j (qExtraTensor Q r) =
      qX0 Q r (aP1 j).1 (aP1 j).2 * qY1 r (aQ1 j).1 (aQ1 j).2 +
        qX0 Q r (aP2 j).1 (aP2 j).2 * qY1 r (aQ2 j).1 (aQ2 j).2 := by
  simp [qAnn1, qCoord01, qExtraTensor, qExtraU, qExtraV, qTensorCoordFun_tmul,
    qdCoordFun_qdOf, mul_comm]

lemma qAnn0_qblockVec_00 (j : Fin 6) (i : Fin 9) :
    qAnn0 Q j (qblockVec Q (0 : Fin 2) 0 i) = 0 := by
  simp only [qAnn0, LinearMap.add_apply, qCoord00]
  rw [qTensorCoordFun_qblockVec Q (a := 0) (b := 0),
    qTensorCoordFun_qblockVec Q (a := 0) (b := 0)]
  rw [if_pos (by constructor <;> rfl), if_pos (by constructor <;> rfl)]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero ?_
  intro r _
  have h := aeval_zero (F := F) j r
  simp only [aeval] at h
  rw [← mul_add, h, mul_zero]

lemma qAnn1_qblockVec_01 (j : Fin 6) (i : Fin 9) :
    qAnn1 Q j (qblockVec Q (0 : Fin 2) 1 i) = 0 := by
  simp only [qAnn1, LinearMap.add_apply, qCoord01]
  rw [qTensorCoordFun_qblockVec Q (a := 0) (b := 1),
    qTensorCoordFun_qblockVec Q (a := 0) (b := 1)]
  rw [if_pos (by constructor <;> rfl), if_pos (by constructor <;> rfl)]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero ?_
  intro r _
  have h := aeval_zero (F := F) j r
  simp only [aeval] at h
  rw [← mul_add, h, mul_zero]

lemma qBlockTag_ne_zero {t : Fin 4} (h : t ≠ 0) :
    (qBlockTag t).1 ≠ 0 ∨ (qBlockTag t).2 ≠ 0 := by
  fin_cases t <;> simp_all [qBlockTag]

lemma qBlockTag_ne_one {t : Fin 4} (h : t ≠ 1) :
    (qBlockTag t).1 ≠ 0 ∨ (qBlockTag t).2 ≠ 1 := by
  fin_cases t <;> simp_all [qBlockTag]

lemma qAnn0_qblockVec (j : Fin 6) (t : Fin 4) (i : Fin 9) :
    qAnn0 Q j (qblockVec Q (qBlockTag t).1 (qBlockTag t).2 i) = 0 := by
  by_cases ht : t = 0
  · subst ht
    exact qAnn0_qblockVec_00 Q j i
  · simp only [qAnn0, LinearMap.add_apply, qCoord00]
    rw [qTensorCoordFun_qblockVec_of_tag_ne Q (qBlockTag_ne_zero ht) i _ _ rfl rfl,
      qTensorCoordFun_qblockVec_of_tag_ne Q (qBlockTag_ne_zero ht) i _ _ rfl rfl]
    simp only [add_zero]

lemma qAnn1_qblockVec (j : Fin 6) (t : Fin 4) (i : Fin 9) :
    qAnn1 Q j (qblockVec Q (qBlockTag t).1 (qBlockTag t).2 i) = 0 := by
  by_cases ht : t = 1
  · subst ht
    exact qAnn1_qblockVec_01 Q j i
  · simp only [qAnn1, LinearMap.add_apply, qCoord01]
    rw [qTensorCoordFun_qblockVec_of_tag_ne Q (qBlockTag_ne_one ht) i _ _ rfl rfl,
      qTensorCoordFun_qblockVec_of_tag_ne Q (qBlockTag_ne_one ht) i _ _ rfl rfl]
    simp only [add_zero]

lemma qFExtra_qU36_zero (j : Fin 12) (s : Fin 4 × Fin 9) :
    qFExtra Q j (qU36 Q s) = 0 := by
  rcases s with ⟨t, i⟩
  simp only [qU36]
  fin_cases j <;>
    simp only [qFExtra, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_succ, Matrix.cons_val,
      Matrix.head_cons, Matrix.tail_cons] <;>
    simp [qAnn0_qblockVec, qAnn1_qblockVec]

end QDExtras2

end

end Dim8QD
end Zpd

namespace Zpd
open Dim8Defects
namespace Dim8QD

noncomputable section

section QDExtras3

variable {F D : Type*} [Field F] [Field D] [Algebra F D] [CharP F 2]
variable (Q : QDData (F := F) (D := D))

/-- The `12 × 12` evaluation matrix of the extra functionals on the extra
zero-pair tensors (upper triangular with diagonal entries `1, c, 1, c, …`). -/
def qE12 : Matrix (Fin 12) (Fin 12) F := !![
  1, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0;
  0, Q.c, 0, 0, 0, Q.c, 0, Q.c, 0, 0, 0, 0;
  0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 1, 0;
  0, 0, 0, Q.c, 0, 0, 0, 0, 0, Q.c, 0, Q.c;
  0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0;
  0, 0, 0, 0, 0, Q.c, 0, 0, 0, 0, 0, 0;
  0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0;
  0, 0, 0, 0, 0, 0, 0, Q.c, 0, 0, 0, 0;
  0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0;
  0, 0, 0, 0, 0, 0, 0, 0, 0, Q.c, 0, 0;
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0;
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, Q.c]

set_option maxHeartbeats 2000000 in
lemma qFExtra_qExtraTensor (r j : Fin 12) :
    qFExtra Q j (qExtraTensor Q r) = qE12 Q r j := by
  have h2 : (2 : F) = 0 := CharP.cast_eq_zero F 2
  fin_cases j <;> fin_cases r <;>
    simp only [qFExtra, qAnn0_qExtraTensor, qAnn1_qExtraTensor, qE12,
      qX0, qY0, qY1, aP1, aQ1, aP2, aQ2, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_succ, Matrix.cons_val,
      Matrix.head_cons, Matrix.tail_cons, Matrix.of_apply, Matrix.add_apply,
      matE_apply, Prod.mk.injEq, if_true, if_false, ↓reduceIte, Fin.reduceEq,
      mul_one, mul_zero, zero_mul, one_mul, add_zero, zero_add, neg_zero,
      add_neg_cancel] <;>
    first | rfl | (try ring_nf; simp [h2])

lemma qE12_upper (i j : Fin 12) (hij : j < i) : qE12 Q i j = 0 := by
  fin_cases i <;> fin_cases j <;> simp [qE12] at hij ⊢

lemma qE12_diag (i : Fin 12) :
    qE12 Q i i = if i.val % 2 = 0 then (1 : F) else Q.c := by
  fin_cases i <;> simp [qE12]

/-- Triangular version of two-stage independence: the functionals `fw`
annihilate `u`, and the evaluation matrix `M` on `w` is upper triangular
with non-zero diagonal. -/
lemma linearIndependent_of_split_triangular {α : Type*} {n : ℕ}
    [Fintype α] [DecidableEq α]
    (u : α → Matrix (Fin 2) (Fin 2) D ⊗[F] Matrix (Fin 2) (Fin 2) D)
    (w : Fin n → Matrix (Fin 2) (Fin 2) D ⊗[F] Matrix (Fin 2) (Fin 2) D)
    (fu : α → (Matrix (Fin 2) (Fin 2) D ⊗[F] Matrix (Fin 2) (Fin 2) D) →ₗ[F] F)
    (hu : ∀ i j, fu j (u i) = if i = j then (1 : F) else 0)
    (fw : Fin n → (Matrix (Fin 2) (Fin 2) D ⊗[F] Matrix (Fin 2) (Fin 2) D) →ₗ[F] F)
    (hfw : ∀ j i, fw j (u i) = 0)
    (M : Fin n → Fin n → F) (hM : ∀ i j, fw j (w i) = M i j)
    (htri : ∀ i j, j < i → M i j = 0)
    (hdiag : ∀ i, M i i ≠ 0) :
    LinearIndependent F (Sum.elim u w) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hg' : ∑ a : α, g (Sum.inl a) • u a
      + ∑ b : Fin n, g (Sum.inr b) • w b = 0 := by
    simpa [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr] using hg
  have hcoeff_w : ∀ j : Fin n, g (Sum.inr j) = 0 := by
    have hcol : ∀ j : Fin n, ∑ i : Fin n, g (Sum.inr i) * M i j = 0 := by
      intro j
      have heval := congrArg (fun z => fw j z) hg'
      simp only [map_add, map_sum, map_smul, smul_eq_mul, map_zero] at heval
      have hleft : ∑ i : α, g (Sum.inl i) * fw j (u i) = 0 := by
        refine Finset.sum_eq_zero ?_
        intro i _; rw [hfw j i, mul_zero]
      have hright : (∑ i : Fin n, g (Sum.inr i) * fw j (w i))
          = ∑ i : Fin n, g (Sum.inr i) * M i j :=
        Finset.sum_congr rfl (fun i _ => by rw [hM i j])
      rw [hleft, zero_add, hright] at heval
      exact heval
    have hbval : ∀ m : ℕ, ∀ j : Fin n, j.val = m → g (Sum.inr j) = 0 := by
      intro m
      induction m using Nat.strong_induction_on with
      | ind m ih =>
        intro j hj
        have hcolj := hcol j
        have hsum : (∑ i : Fin n, g (Sum.inr i) * M i j)
            = g (Sum.inr j) * M j j := by
          rw [Finset.sum_eq_single j]
          · intro i _ hij
            by_cases hji : j < i
            · rw [htri i j hji, mul_zero]
            · have hlt : i < j := lt_of_le_of_ne (le_of_not_gt hji) hij
              have hival : i.val < m := by
                rw [← hj]; exact hlt
              rw [ih i.val hival i rfl, zero_mul]
          · intro h; exact (h (Finset.mem_univ j)).elim
        rw [hsum] at hcolj
        exact (mul_eq_zero.mp hcolj).resolve_right (hdiag j)
    intro j
    exact hbval j.val j rfl
  have hcoeff_u : ∀ a : α, g (Sum.inl a) = 0 := by
    intro a0
    have hg'' : ∑ a : α, g (Sum.inl a) • u a = 0 := by
      have hright : ∑ b : Fin n, g (Sum.inr b) • w b = 0 := by
        refine Finset.sum_eq_zero ?_
        intro b _; rw [hcoeff_w b, zero_smul]
      simpa [hright] using hg'
    have heval := congrArg (fun z => fu a0 z) hg''
    simp only [map_sum, map_smul, smul_eq_mul, map_zero] at heval
    have hsingle : ∑ j : α, g (Sum.inl j) * (if j = a0 then (1 : F) else 0)
        = g (Sum.inl a0) := by
      rw [Finset.sum_eq_single a0]
      · simp only [↓reduceIte, mul_one]
      · intro j _ hja; simp only [if_neg hja, mul_zero]
      · intro hi; exact (hi (Finset.mem_univ a0)).elim
    rw [← hsingle]
    have hrew : ∑ j : α, g (Sum.inl j) * (if j = a0 then (1 : F) else 0)
        = ∑ j : α, g (Sum.inl j) * fu a0 (u j) :=
      Finset.sum_congr rfl (fun j _ => by rw [hu j a0])
    rw [hrew]
    exact heval
  intro s
  cases s with
  | inl a => exact hcoeff_u a
  | inr b => exact hcoeff_w b

end QDExtras3

end

end Dim8QD
end Zpd

namespace Zpd
open Dim8Defects
namespace Dim8QD

noncomputable section

/-! ## The lower bound `dim W₀(Q_D) ≥ 48` -/

section QDLower

variable {F D : Type*} [Field F] [Field D] [Algebra F D] [CharP F 2]
variable (Q : QDData (F := F) (D := D))

lemma qE12_diag_ne_zero (i : Fin 12) : qE12 Q i i ≠ 0 := by
  rw [qE12_diag Q i]
  by_cases h : i.val % 2 = 0
  · rw [if_pos h]; exact one_ne_zero
  · rw [if_neg h]; exact qc_ne_zero Q

lemma qU36_extraTensor_linearIndependent :
    LinearIndependent F (Sum.elim (qU36 Q) (qExtraTensor Q)) := by
  apply linearIndependent_of_split_triangular (F := F) (n := 12)
    (u := qU36 Q) (w := qExtraTensor Q)
    (fu := qF36 Q) (hu := qF36_qU36 Q)
    (fw := qFExtra Q) (hfw := qFExtra_qU36_zero Q)
    (M := qE12 Q) (hM := qFExtra_qExtraTensor Q)
    (htri := qE12_upper Q) (hdiag := qE12_diag_ne_zero Q)

/-- Bundling the 48 independent vectors into `W₀(Q_D)`. -/
def qV48 :
    Sum (Fin 4 × Fin 9) (Fin 12) →
      ZpdPaper.W0 F (Matrix (Fin 2) (Fin 2) D)
  | Sum.inl s => ⟨qU36 Q s, qU36_mem_W0 Q s⟩
  | Sum.inr r => ⟨qExtraTensor Q r, qExtraTensor_mem_W0 Q r⟩

lemma qV48_linearIndependent : LinearIndependent F (qV48 Q) := by
  apply LinearIndependent.of_comp
    (ZpdPaper.W0 F (Matrix (Fin 2) (Fin 2) D)).subtype
  have hfun : ((ZpdPaper.W0 F (Matrix (Fin 2) (Fin 2) D)).subtype ∘ qV48 Q)
      = Sum.elim (qU36 Q) (qExtraTensor Q) := by
    funext s
    cases s <;> rfl
  rw [hfun]
  exact qU36_extraTensor_linearIndependent Q

lemma finrank_QD (Q : QDData (F := F) (D := D)) :
    Module.finrank F (Matrix (Fin 2) (Fin 2) D) = 8 := by
  rw [(qdCoord Q).finrank_eq, Module.finrank_fintype_fun_eq_card]
  simp [D8Idx]

lemma finrank_tensor_QD (Q : QDData (F := F) (D := D)) :
    Module.finrank F (Matrix (Fin 2) (Fin 2) D ⊗[F] Matrix (Fin 2) (Fin 2) D) = 64 := by
  rw [Module.finrank_tensorProduct, finrank_QD Q]

lemma finite_tensor_QD (Q : QDData (F := F) (D := D)) :
    Module.Finite F (Matrix (Fin 2) (Fin 2) D ⊗[F] Matrix (Fin 2) (Fin 2) D) :=
  Module.finite_of_finrank_pos (by rw [finrank_tensor_QD Q]; norm_num)

lemma finrank_W0_QD_ge (Q : QDData (F := F) (D := D)) :
    48 ≤ Module.finrank F (ZpdPaper.W0 F (Matrix (Fin 2) (Fin 2) D)) := by
  haveI : Module.Finite F
      (Matrix (Fin 2) (Fin 2) D ⊗[F] Matrix (Fin 2) (Fin 2) D) := finite_tensor_QD Q
  have h := (qV48_linearIndependent Q).fintype_card_le_finrank
  have hcard : Fintype.card (Sum (Fin 4 × Fin 9) (Fin 12)) = 48 := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  rwa [hcard] at h

end QDLower

end

end Dim8QD
end Zpd

namespace Zpd
open Dim8Defects
namespace Dim8QD

noncomputable section

/-! ## The upper bound `dim W₀(Q_D) ≤ 48` and the exact defect -/

section QDUpper

variable {F D : Type*} [Field F] [Field D] [Algebra F D] [CharP F 2]
variable (Q : QDData (F := F) (D := D))

/-- Coordinates functionals on `D` extracted from `1, α`. -/
def qdLam0 : D →ₗ[F] F :=
  (LinearMap.proj (R := F) (φ := fun _ : Fin 2 => F) (0 : Fin 2)).comp
    (dCoord Q).toLinearMap

def qdLam1 : D →ₗ[F] F :=
  (LinearMap.proj (R := F) (φ := fun _ : Fin 2 => F) (1 : Fin 2)).comp
    (dCoord Q).toLinearMap

@[simp] lemma qdLam0_apply (x : D) : qdLam0 Q x = dCoord Q x 0 := rfl
@[simp] lemma qdLam1_apply (x : D) : qdLam1 Q x = dCoord Q x 1 := rfl

lemma qdLam0_one : qdLam0 Q 1 = 1 := by
  have h := dCoord_dElem Q 1 0 0
  simpa [qdLam0] using h

lemma qdLam1_one : qdLam1 Q 1 = 0 := by
  have h := dCoord_dElem Q 1 0 1
  simpa [qdLam1] using h

lemma qdLam0_alpha : qdLam0 Q Q.α = 0 := by
  have h := dCoord_dElem Q 0 1 0
  simpa [qdLam0] using h

lemma qdLam1_alpha : qdLam1 Q Q.α = 1 := by
  have h := dCoord_dElem Q 0 1 1
  simpa [qdLam1] using h

@[simp] lemma dCoord_one_zero : dCoord Q (1 : D) 0 = 1 := by
  simpa using qdLam0_one Q

@[simp] lemma dCoord_one_one : dCoord Q (1 : D) 1 = 0 := by
  simpa using qdLam1_one Q

@[simp] lemma dCoord_alpha_zero : dCoord Q Q.α 0 = 0 := by
  simpa using qdLam0_alpha Q

@[simp] lemma dCoord_alpha_one : dCoord Q Q.α 1 = 1 := by
  simpa using qdLam1_alpha Q

/-- The two derivational bilinear forms on `Q_D`. -/
def qdPhi1 : Matrix (Fin 2) (Fin 2) D →ₗ[F] Matrix (Fin 2) (Fin 2) D →ₗ[F] F :=
  Models.derivForm Q.d (qdLam0 Q)

def qdPhi2 : Matrix (Fin 2) (Fin 2) D →ₗ[F] Matrix (Fin 2) (Fin 2) D →ₗ[F] F :=
  Models.derivForm Q.d (qdLam1 Q)

def qdTensorPhi1 :
    (Matrix (Fin 2) (Fin 2) D ⊗[F] Matrix (Fin 2) (Fin 2) D) →ₗ[F] F :=
  TensorProduct.lift (qdPhi1 Q)

def qdTensorPhi2 :
    (Matrix (Fin 2) (Fin 2) D ⊗[F] Matrix (Fin 2) (Fin 2) D) →ₗ[F] F :=
  TensorProduct.lift (qdPhi2 Q)

lemma qdTensorPhi1_tmul (x y : Matrix (Fin 2) (Fin 2) D) :
    qdTensorPhi1 Q (x ⊗ₜ[F] y) = qdPhi1 Q x y := rfl

lemma qdTensorPhi2_tmul (x y : Matrix (Fin 2) (Fin 2) D) :
    qdTensorPhi2 Q (x ⊗ₜ[F] y) = qdPhi2 Q x y := rfl

lemma qd_d_one : Q.d 1 = 0 := by
  have h := Q.d_alg 1
  simpa using h

lemma qd_alpha_mul : Q.α * Q.α = algebraMap F D Q.c := by
  rw [← pow_two, Q.α_sq]

lemma matDeriv_matE_qd (r : D) (i j : Fin 2) :
    Models.matDeriv Q.d (matE i j r) =
      matE i j (Q.d r) := by
  ext a b
  fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;>
    simp [Models.matDeriv_apply, matE_apply]

lemma trace_matE_qd (r : D) (i j : Fin 2) :
    Matrix.trace (matE i j r) = if i = j then r else 0 := by
  fin_cases i <;> fin_cases j <;> simp [Matrix.trace, matE_apply, Fin.sum_univ_two]

lemma derivForm_matE00 (lam : D →ₗ[F] F) (r s : D) :
    Models.derivForm Q.d lam (matE 0 0 r)
      (matE 0 0 s) = lam (Q.d r * s) := by
  simp [Models.derivForm_apply, matDeriv_matE_qd, matE_mul_matE,
    trace_matE_qd]

/-- The matrices `E₁₁`, `α E₁₁` and `c E₁₁` in `Q_D`. -/
def qdE : Matrix (Fin 2) (Fin 2) D := matE 0 0 (1 : D)
def qdAlphaE : Matrix (Fin 2) (Fin 2) D := matE 0 0 Q.α
def qdCE : Matrix (Fin 2) (Fin 2) D := matE 0 0 (algebraMap F D Q.c)

@[simp] lemma qdE_apply_00 : (qdE : Matrix (Fin 2) (Fin 2) D) 0 0 = 1 := by
  simp [qdE, Models.matE, Matrix.single_apply]

@[simp] lemma qdAlphaE_apply_00 : qdAlphaE Q 0 0 = Q.α := by
  simp [qdAlphaE, Models.matE, Matrix.single_apply]

lemma qdPhi1_E_alphaE : qdPhi1 Q (qdE) (qdAlphaE Q) = 0 := by
  rw [qdPhi1, qdE, qdAlphaE, derivForm_matE00 Q (qdLam0 Q) 1 Q.α]
  simp [qd_d_one]

lemma qdPhi1_alphaE_E : qdPhi1 Q (qdAlphaE Q) (qdE) = 1 := by
  rw [qdPhi1, qdE, qdAlphaE, derivForm_matE00 Q (qdLam0 Q) Q.α 1]
  simp [Q.d_alpha, qdLam0_one]

lemma qdPhi2_E_alphaE : qdPhi2 Q (qdE) (qdAlphaE Q) = 0 := by
  rw [qdPhi2, qdE, qdAlphaE, derivForm_matE00 Q (qdLam1 Q) 1 Q.α]
  simp [qd_d_one]

lemma qdPhi2_alphaE_E : qdPhi2 Q (qdAlphaE Q) (qdE) = 0 := by
  rw [qdPhi2, qdE, qdAlphaE, derivForm_matE00 Q (qdLam1 Q) Q.α 1]
  simp [Q.d_alpha, qdLam1_one]

lemma qdPhi1_alphaE_alphaE : qdPhi1 Q (qdAlphaE Q) (qdAlphaE Q) = 0 := by
  rw [qdPhi1, qdAlphaE, derivForm_matE00 Q (qdLam0 Q) Q.α Q.α]
  simp [Q.d_alpha, qdLam0_alpha]

lemma qdPhi2_alphaE_alphaE : qdPhi2 Q (qdAlphaE Q) (qdAlphaE Q) = 1 := by
  rw [qdPhi2, qdAlphaE, derivForm_matE00 Q (qdLam1 Q) Q.α Q.α]
  simp [Q.d_alpha, qdLam1_alpha]

lemma qdPhi1_E_CE : qdPhi1 Q (qdE) (qdCE Q) = 0 := by
  rw [qdPhi1, qdE, qdCE, derivForm_matE00 Q (qdLam0 Q) 1 (algebraMap F D Q.c)]
  simp [qd_d_one]

lemma qdPhi2_E_CE : qdPhi2 Q (qdE) (qdCE Q) = 0 := by
  rw [qdPhi2, qdE, qdCE, derivForm_matE00 Q (qdLam1 Q) 1 (algebraMap F D Q.c)]
  simp [qd_d_one]

/-- The two witness tensors in `ker T`. -/
def qdT1 : Matrix (Fin 2) (Fin 2) D ⊗[F] Matrix (Fin 2) (Fin 2) D :=
  qdAlphaE Q ⊗ₜ[F] qdE - qdE ⊗ₜ[F] qdAlphaE Q

def qdT2 : Matrix (Fin 2) (Fin 2) D ⊗[F] Matrix (Fin 2) (Fin 2) D :=
  qdAlphaE Q ⊗ₜ[F] qdAlphaE Q - qdE ⊗ₜ[F] qdCE Q

@[simp] lemma qdE_mul_qdAlphaE : qdE * qdAlphaE Q = qdAlphaE Q := by
  simp [qdE, qdAlphaE, matE_mul_matE]

@[simp] lemma qdAlphaE_mul_qdE : qdAlphaE Q * qdE = qdAlphaE Q := by
  simp [qdE, qdAlphaE, matE_mul_matE]

@[simp] lemma qdAlphaE_mul_qdAlphaE : qdAlphaE Q * qdAlphaE Q = qdCE Q := by
  simp [qdE, qdAlphaE, qdCE, matE_mul_matE, qd_alpha_mul]

@[simp] lemma qdE_mul_qdCE : qdE * qdCE Q = qdCE Q := by
  simp [qdE, qdCE, matE_mul_matE]

@[simp] lemma qdCE_mul_qdE : qdCE Q * qdE = qdCE Q := by
  simp [qdE, qdCE, matE_mul_matE]

@[simp] lemma qdCE_mul_qdCE : qdCE Q * qdCE Q = matE 0 0 (algebraMap F D (Q.c * Q.c)) := by
  simp [qdCE, matE_mul_matE]

lemma qdT1_ker :
    ZpdPaper.TA F (Matrix (Fin 2) (Fin 2) D) (qdT1 Q) = 0 := by
  simp [qdT1, qdE_mul_qdAlphaE, qdAlphaE_mul_qdE]

lemma qdT2_ker :
    ZpdPaper.TA F (Matrix (Fin 2) (Fin 2) D) (qdT2 Q) = 0 := by
  simp [qdT2, qdAlphaE_mul_qdAlphaE, qdE_mul_qdCE, qdCE_mul_qdE]

lemma qdTensorPhi1_T1 : qdTensorPhi1 Q (qdT1 Q) = 1 := by
  simp [qdT1, map_sub, qdTensorPhi1_tmul, qdPhi1_alphaE_E,
    qdPhi1_E_alphaE]

lemma qdTensorPhi1_T2 : qdTensorPhi1 Q (qdT2 Q) = 0 := by
  simp [qdT2, map_sub, qdTensorPhi1_tmul, qdPhi1_alphaE_alphaE,
    qdPhi1_E_CE]

lemma qdTensorPhi2_T1 : qdTensorPhi2 Q (qdT1 Q) = 0 := by
  simp [qdT1, map_sub, qdTensorPhi2_tmul, qdPhi2_alphaE_E,
    qdPhi2_E_alphaE]

lemma qdTensorPhi2_T2 : qdTensorPhi2 Q (qdT2 Q) = 1 := by
  simp [qdT2, map_sub, qdTensorPhi2_tmul, qdPhi2_alphaE_alphaE,
    qdPhi2_E_CE]

lemma qdTensorPhi1_eq_zero_of_mem_W0
    {z : Matrix (Fin 2) (Fin 2) D ⊗[F] Matrix (Fin 2) (Fin 2) D}
    (hz : z ∈ ZpdPaper.W0 F (Matrix (Fin 2) (Fin 2) D)) :
    qdTensorPhi1 Q z = 0 := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
  · rintro t ⟨x, y, hxy, hyx, rfl⟩
    change qdTensorPhi1 Q (x ⊗ₜ[F] y) = 0
    rw [qdTensorPhi1_tmul]
    exact Models.derivForm_eq_zero_of_twoSidedZero Q.d Q.d_deriv (qdLam0 Q) hxy hyx
  · simp only [map_zero]
  · intro a b _ _ ha hb
    simp [map_add, ha, hb]
  · intro c a _ ha
    simp [map_smul, ha]

lemma qdTensorPhi2_eq_zero_of_mem_W0
    {z : Matrix (Fin 2) (Fin 2) D ⊗[F] Matrix (Fin 2) (Fin 2) D}
    (hz : z ∈ ZpdPaper.W0 F (Matrix (Fin 2) (Fin 2) D)) :
    qdTensorPhi2 Q z = 0 := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
  · rintro t ⟨x, y, hxy, hyx, rfl⟩
    change qdTensorPhi2 Q (x ⊗ₜ[F] y) = 0
    rw [qdTensorPhi2_tmul]
    exact Models.derivForm_eq_zero_of_twoSidedZero Q.d Q.d_deriv (qdLam1 Q) hxy hyx
  · simp only [map_zero]
  · intro a b _ _ ha hb
    simp [map_add, ha, hb]
  · intro c a _ ha
    simp [map_smul, ha]

/-- The map `z ↦ (T z, Φ₁ z, Φ₂ z)`. -/
def qUpperMap :
    (Matrix (Fin 2) (Fin 2) D ⊗[F] Matrix (Fin 2) (Fin 2) D) →ₗ[F]
      ((Matrix (Fin 2) (Fin 2) D × Matrix (Fin 2) (Fin 2) D) × (F × F)) :=
  (ZpdPaper.TA F (Matrix (Fin 2) (Fin 2) D)).prod
    ((qdTensorPhi1 Q).prod (qdTensorPhi2 Q))

lemma range_qUpperMap_eq :
    LinearMap.range (qUpperMap Q) =
      (LinearMap.range (ZpdPaper.TA F (Matrix (Fin 2) (Fin 2) D))).prod ⊤ := by
  apply le_antisymm
  · rintro ⟨⟨u1, u2⟩, c1, c2⟩ ⟨z, hz⟩
    rw [← hz]
    exact Submodule.mem_prod.mpr ⟨⟨z, rfl⟩, trivial⟩
  · rintro ⟨⟨u1, u2⟩, c1, c2⟩ hmem
    rw [Submodule.mem_prod] at hmem
    rcases hmem with ⟨⟨z0, hz0⟩, _⟩
    let z : Matrix (Fin 2) (Fin 2) D ⊗[F] Matrix (Fin 2) (Fin 2) D :=
      z0 + (c1 - qdTensorPhi1 Q z0) • qdT1 Q +
        (c2 - qdTensorPhi2 Q z0) • qdT2 Q
    refine ⟨z, ?_⟩
    have hTA : ZpdPaper.TA F (Matrix (Fin 2) (Fin 2) D) z = (u1, u2) := by
      simp only [z, map_add, map_smul, qdT1_ker, qdT2_ker, smul_zero, add_zero, hz0]
    have hP1 : qdTensorPhi1 Q z = c1 := by
      simp only [z, map_add, map_smul, qdTensorPhi1_T1, qdTensorPhi1_T2]
      rw [smul_eq_mul, smul_eq_mul]
      ring
    have hP2 : qdTensorPhi2 Q z = c2 := by
      simp only [z, map_add, map_smul, qdTensorPhi2_T1, qdTensorPhi2_T2]
      rw [smul_eq_mul, smul_eq_mul]
      ring
    change (ZpdPaper.TA F (Matrix (Fin 2) (Fin 2) D) z,
      qdTensorPhi1 Q z, qdTensorPhi2 Q z) = ((u1, u2), c1, c2)
    rw [hTA, hP1, hP2]

lemma finrank_D_eq_two [Algebra.IsQuadraticExtension F D] :
    Module.finrank F D = 2 :=
  Algebra.IsQuadraticExtension.finrank_eq_two F D

lemma finrank_commutator_QD [Algebra.IsQuadraticExtension F D]
    (hD : Module.finrank F D = 2) :
    Module.finrank F (ZpdPaper.commutatorSubspace F (Matrix (Fin 2) (Fin 2) D)) = 6 := by
  haveI : Module.Finite F D := Module.finite_of_finrank_pos (by rw [hD]; norm_num)
  exact finrank_commutator_matrix2 (F := F) (R := D) hD

lemma rank_TA_QD (Q : QDData (F := F) (D := D)) [Algebra.IsQuadraticExtension F D] :
    Module.finrank F (LinearMap.range (ZpdPaper.TA F (Matrix (Fin 2) (Fin 2) D))) = 14 ∧
      Module.finrank F (LinearMap.ker (ZpdPaper.TA F (Matrix (Fin 2) (Fin 2) D))) = 50 := by
  haveI : FiniteDimensional F (Matrix (Fin 2) (Fin 2) D) :=
    Module.finite_of_finrank_pos (by rw [finrank_QD Q]; norm_num)
  have h := ZpdPaper.lem_rank_identity (F := F) (A := Matrix (Fin 2) (Fin 2) D)
  dsimp only at h
  rw [finrank_QD Q, finrank_commutator_QD (finrank_D_eq_two (F := F) (D := D))] at h
  exact h

lemma finrank_range_qUpperMap [Algebra.IsQuadraticExtension F D] :
    Module.finrank F (LinearMap.range (qUpperMap Q)) = 16 := by
  haveI : Module.Finite F
      (Matrix (Fin 2) (Fin 2) D ⊗[F] Matrix (Fin 2) (Fin 2) D) := finite_tensor_QD Q
  rw [range_qUpperMap_eq]
  have e := Submodule.prodEquiv
    (LinearMap.range (ZpdPaper.TA F (Matrix (Fin 2) (Fin 2) D)))
    (⊤ : Submodule F (F × F))
  rw [e.finrank_eq, Module.finrank_prod]
  have hTA := (rank_TA_QD Q).1
  rw [hTA]
  simp [Module.finrank_prod]

lemma finrank_ker_qUpperMap [Algebra.IsQuadraticExtension F D] :
    Module.finrank F (LinearMap.ker (qUpperMap Q)) = 48 := by
  haveI : Module.Finite F
      (Matrix (Fin 2) (Fin 2) D ⊗[F] Matrix (Fin 2) (Fin 2) D) := finite_tensor_QD Q
  have hrn := LinearMap.finrank_range_add_finrank_ker (qUpperMap Q)
  rw [finrank_range_qUpperMap Q, finrank_tensor_QD Q] at hrn
  linarith

lemma W0_le_ker_qUpperMap :
    ZpdPaper.W0 F (Matrix (Fin 2) (Fin 2) D) ≤ LinearMap.ker (qUpperMap Q) := by
  intro z hz
  rw [LinearMap.mem_ker]
  change ((ZpdPaper.TA F (Matrix (Fin 2) (Fin 2) D) z),
      ((qdTensorPhi1 Q z), (qdTensorPhi2 Q z))) =
    (((0 : Matrix (Fin 2) (Fin 2) D), (0 : Matrix (Fin 2) (Fin 2) D)),
      ((0 : F), (0 : F)))
  apply Prod.ext
  · apply Prod.ext
    · have h := LinearMap.mem_ker.mp (Z2TwoSided_le_ker_twoSidedMulMap hz)
      simpa [ZpdPaper.TA] using congrArg Prod.fst h
    · have h := LinearMap.mem_ker.mp (Z2TwoSided_le_ker_twoSidedMulMap hz)
      simpa [ZpdPaper.TA] using congrArg Prod.snd h
  · apply Prod.ext
    · exact qdTensorPhi1_eq_zero_of_mem_W0 Q hz
    · exact qdTensorPhi2_eq_zero_of_mem_W0 Q hz

lemma finrank_W0_QD_le (Q : QDData (F := F) (D := D))
    [Algebra.IsQuadraticExtension F D] :
    Module.finrank F (ZpdPaper.W0 F (Matrix (Fin 2) (Fin 2) D)) ≤ 48 := by
  haveI : Module.Finite F
      (Matrix (Fin 2) (Fin 2) D ⊗[F] Matrix (Fin 2) (Fin 2) D) := finite_tensor_QD Q
  have hle := Submodule.finrank_mono (W0_le_ker_qUpperMap Q)
  have hfin : Module.finrank F (LinearMap.ker (qUpperMap Q)) = 48 :=
    finrank_ker_qUpperMap Q
  rwa [hfin] at hle

theorem finrank_W0_QD (Q : QDData (F := F) (D := D))
    [Algebra.IsQuadraticExtension F D] :
    Module.finrank F (ZpdPaper.W0 F (Matrix (Fin 2) (Fin 2) D)) = 48 :=
  le_antisymm (finrank_W0_QD_le Q) (finrank_W0_QD_ge Q)

/-- **Theorem `thm:qd`**: exact rank, kernel, `W₀` dimension and defect of
`Q_D = M₂(D)` for a purely inseparable quadratic extension `D/F` in
characteristic two. -/
theorem thm_qd_data [Algebra.IsQuadraticExtension F D]
    [IsPurelyInseparable F D] :
    IsZPDAlgebra (K := F) (A := Matrix (Fin 2) (Fin 2) D) ∧
      ¬ IsTwoSidedZPDAlgebra (K := F) (A := Matrix (Fin 2) (Fin 2) D) ∧
      Module.finrank F (LinearMap.range
        (ZpdPaper.TA F (Matrix (Fin 2) (Fin 2) D))) = 14 ∧
      Module.finrank F (LinearMap.ker
        (ZpdPaper.TA F (Matrix (Fin 2) (Fin 2) D))) = 50 ∧
      Module.finrank F (ZpdPaper.W0 F (Matrix (Fin 2) (Fin 2) D)) = 48 ∧
      ZpdPaper.delta F (Matrix (Fin 2) (Fin 2) D) = 2 := by
  let Q : QDData (F := F) (D := D) := mkQDData (F := F) (D := D)
  obtain ⟨hrank, hker⟩ := rank_TA_QD Q
  have hW0 : Module.finrank F (ZpdPaper.W0 F (Matrix (Fin 2) (Fin 2) D)) = 48 :=
    finrank_W0_QD Q
  have hzpd : IsZPDAlgebra (K := F) (A := Matrix (Fin 2) (Fin 2) D) :=
    Models.matrix2_isZPDAlgebra (K := F) (R := D)
  have hne : ZpdPaper.W0 F (Matrix (Fin 2) (Fin 2) D) ≠
      LinearMap.ker (ZpdPaper.TA F (Matrix (Fin 2) (Fin 2) D)) := by
    intro heq
    have h := congrArg (fun s : Submodule F _ => Module.finrank F s) heq
    simp only [hW0, hker] at h
    norm_num at h
  have hn2 : ¬ IsTwoSidedZPDAlgebra (K := F) (A := Matrix (Fin 2) (Fin 2) D) := by
    intro h2
    exact hne ((ZpdPaper.lem_two_sided_criterion (F := F)
      (A := Matrix (Fin 2) (Fin 2) D)).mp h2)
  refine ⟨hzpd, hn2, hrank, hker, hW0, ?_⟩
  unfold ZpdPaper.delta
  rw [hker, hW0]

end QDUpper

end

end Dim8QD
end Zpd
