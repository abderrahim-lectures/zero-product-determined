import Research.Zpd.Foundation

open Research.Zpd

open scoped TensorProduct
open LinearMap

/- ===== AIIBase.lean ===== -/

open scoped TensorProduct
open LinearMap

namespace Zpd
namespace AIIPaper

set_option linter.unusedSectionVars false

/-- Coordinate vector wrapper for the 8-dimensional algebra A(I,I). -/
structure AII (F : Type*) where
  c : Fin 8 → F

namespace AII

variable {F : Type*} [Field F]

instance : Zero (AII F) := ⟨⟨0⟩⟩
instance : One (AII F) := ⟨⟨![1,1,0,0,0,0,0,0]⟩⟩
instance : Add (AII F) := ⟨fun x y => ⟨x.c + y.c⟩⟩
instance : Neg (AII F) := ⟨fun x => ⟨-x.c⟩⟩
instance : Sub (AII F) := ⟨fun x y => ⟨x.c - y.c⟩⟩
instance : SMul F (AII F) := ⟨fun a x => ⟨a • x.c⟩⟩

@[ext]
lemma ext {x y : AII F} (h : x.c = y.c) : x = y := by
  cases x; cases y; simp only at h; rw [h]

@[simp] lemma c_zero : (0 : AII F).c = 0 := rfl
@[simp] lemma c_one : (1 : AII F).c = ![1,1,0,0,0,0,0,0] := rfl
@[simp] lemma c_add (x y : AII F) : (x + y).c = x.c + y.c := rfl
@[simp] lemma c_neg (x : AII F) : (-x).c = -x.c := rfl
@[simp] lemma c_sub (x y : AII F) : (x - y).c = x.c - y.c := rfl
@[simp] lemma c_smul (a : F) (x : AII F) : (a • x).c = a • x.c := rfl


/-- Coordinate evaluation for length-8 vectors at each numeral index. -/
@[simp] lemma v8_0 (a0 a1 a2 a3 a4 a5 a6 a7 : F) :
    (![a0,a1,a2,a3,a4,a5,a6,a7] : Fin 8 → F) 0 = a0 := rfl
@[simp] lemma v8_1 (a0 a1 a2 a3 a4 a5 a6 a7 : F) :
    (![a0,a1,a2,a3,a4,a5,a6,a7] : Fin 8 → F) 1 = a1 := rfl
@[simp] lemma v8_2 (a0 a1 a2 a3 a4 a5 a6 a7 : F) :
    (![a0,a1,a2,a3,a4,a5,a6,a7] : Fin 8 → F) 2 = a2 := rfl
@[simp] lemma v8_3 (a0 a1 a2 a3 a4 a5 a6 a7 : F) :
    (![a0,a1,a2,a3,a4,a5,a6,a7] : Fin 8 → F) 3 = a3 := rfl
@[simp] lemma v8_4 (a0 a1 a2 a3 a4 a5 a6 a7 : F) :
    (![a0,a1,a2,a3,a4,a5,a6,a7] : Fin 8 → F) 4 = a4 := rfl
@[simp] lemma v8_5 (a0 a1 a2 a3 a4 a5 a6 a7 : F) :
    (![a0,a1,a2,a3,a4,a5,a6,a7] : Fin 8 → F) 5 = a5 := rfl
@[simp] lemma v8_6 (a0 a1 a2 a3 a4 a5 a6 a7 : F) :
    (![a0,a1,a2,a3,a4,a5,a6,a7] : Fin 8 → F) 6 = a6 := rfl
@[simp] lemma v8_7 (a0 a1 a2 a3 a4 a5 a6 a7 : F) :
    (![a0,a1,a2,a3,a4,a5,a6,a7] : Fin 8 → F) 7 = a7 := rfl

def mulC (x y : Fin 8 → F) : Fin 8 → F :=
  ![ x 0 * y 0,
     x 1 * y 1,
     x 0 * y 2 + x 2 * y 1,
     x 0 * y 3 + x 3 * y 1,
     x 1 * y 4 + x 4 * y 0,
     x 1 * y 5 + x 5 * y 0,
     x 2 * y 4 + x 3 * y 5 + x 0 * y 6 + x 6 * y 0,
     x 4 * y 2 + x 5 * y 3 + x 1 * y 7 + x 7 * y 1 ]

instance : Mul (AII F) := ⟨fun x y => ⟨mulC x.c y.c⟩⟩
@[simp] lemma c_mul (x y : AII F) : (x * y).c = mulC x.c y.c := rfl

instance : AddCommGroup (AII F) where
  add_assoc := by intro x y z; apply ext; simp only [c_add]; abel
  zero_add := by intro x; apply ext; simp only [c_add, c_zero, Pi.zero_apply, zero_add]
  add_zero := by intro x; apply ext; simp only [c_add, c_zero, Pi.zero_apply, add_zero]
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel := by intro x; apply ext; simp only [c_add, c_neg, c_zero, Pi.zero_apply, neg_add_cancel]
  sub_eq_add_neg := by intro x y; apply ext; simp only [c_sub, c_add, c_neg]; abel
  add_comm := by intro x y; apply ext; simp only [c_add]; exact add_comm _ _

instance : Module F (AII F) where
  smul_add := by intro a x y; apply ext; simp only [c_smul, c_add]; exact smul_add _ _ _
  add_smul := by intro a b x; apply ext; simp only [c_smul, c_add]; exact add_smul _ _ _
  zero_smul := by intro x; apply ext; simp only [c_smul, c_zero, Pi.zero_apply, zero_smul]
  one_smul := by intro x; apply ext; simp only [c_smul]; exact one_smul _ _
  smul_zero := by intro a; apply ext; simp only [c_smul, c_zero, Pi.zero_apply, smul_zero]
  mul_smul := by intro a b x; apply ext; simp only [c_smul]; exact mul_smul _ _ _

lemma mul_assoc' (x y z : AII F) : x * y * z = x * (y * z) := by
  apply ext; funext k
  match k with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [c_mul, mulC, v8_0, v8_1, v8_2, v8_3, v8_4, v8_5, v8_6, v8_7]
      ring

lemma one_mul' (x : AII F) : (1 : AII F) * x = x := by
  apply ext; funext k
  match k with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [c_mul, mulC, c_one, v8_0, v8_1, v8_2, v8_3, v8_4, v8_5, v8_6, v8_7]
      ring

lemma mul_one' (x : AII F) : x * (1 : AII F) = x := by
  apply ext; funext k
  match k with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [c_mul, mulC, c_one, v8_0, v8_1, v8_2, v8_3, v8_4, v8_5, v8_6, v8_7]
      ring

lemma left_distrib' (x y z : AII F) : x * (y + z) = x * y + x * z := by
  apply ext; funext k
  match k with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [c_mul, mulC, c_add, Pi.add_apply, v8_0, v8_1, v8_2, v8_3, v8_4, v8_5, v8_6, v8_7]
      ring

lemma right_distrib' (x y z : AII F) : (x + y) * z = x * z + y * z := by
  apply ext; funext k
  match k with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [c_mul, mulC, c_add, Pi.add_apply, v8_0, v8_1, v8_2, v8_3, v8_4, v8_5, v8_6, v8_7]
      ring

lemma zero_mul' (x : AII F) : (0 : AII F) * x = 0 := by
  apply ext; funext k
  match k with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [c_mul, mulC, c_zero, Pi.zero_apply, v8_0, v8_1, v8_2, v8_3, v8_4, v8_5,
        v8_6, v8_7, zero_mul, add_zero, zero_add]

lemma mul_zero' (x : AII F) : x * (0 : AII F) = 0 := by
  apply ext; funext k
  match k with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [c_mul, mulC, c_zero, Pi.zero_apply, v8_0, v8_1, v8_2, v8_3, v8_4, v8_5,
        v8_6, v8_7, mul_zero, add_zero, zero_add]

instance : Ring (AII F) where
  mul_assoc := mul_assoc'
  one_mul := one_mul'
  mul_one := mul_one'
  left_distrib := left_distrib'
  right_distrib := right_distrib'
  zero_mul := zero_mul'
  mul_zero := mul_zero'

end AII
end AIIPaper
end Zpd

namespace Zpd
namespace AIIPaper
namespace AII

variable {F : Type*} [Field F]

/-- The scalar map `F → A(I,I)` sending `c` to `c e1 + c e2 = c · 1`. -/
def algMap (c : F) : AII F := ⟨![c, c, 0, 0, 0, 0, 0, 0]⟩

@[simp] lemma algMap_c (c : F) : (algMap c).c = ![c, c, 0, 0, 0, 0, 0, 0] := rfl

/-- `algMap` is a ring homomorphism. -/
def algMapHom : F →+* AII F where
  toFun := algMap
  map_one' := by apply ext; funext k; match k with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => simp only [algMap_c, c_one, v8_0, v8_1, v8_2, v8_3, v8_4, v8_5, v8_6, v8_7]
  map_mul' := by
    intro c d; apply ext; funext k; match k with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
        simp only [algMap_c, c_mul, mulC, v8_0, v8_1, v8_2, v8_3, v8_4, v8_5, v8_6, v8_7] <;> ring
  map_zero' := by apply ext; funext k; match k with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => simp only [algMap_c, c_zero, Pi.zero_apply, v8_0, v8_1, v8_2, v8_3, v8_4, v8_5, v8_6, v8_7]
  map_add' := by
    intro c d; apply ext; funext k; match k with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
        simp only [algMap_c, c_add, Pi.add_apply, v8_0, v8_1, v8_2, v8_3, v8_4, v8_5, v8_6, v8_7] <;> ring

/-- Multiplication is `F`-linear in the first variable. -/
lemma smul_mul (c : F) (x y : AII F) : (c • x) * y = c • (x * y) := by
  apply ext; funext k; match k with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [c_mul, c_smul, mulC, Pi.smul_apply, smul_eq_mul, v8_0, v8_1, v8_2, v8_3,
        v8_4, v8_5, v8_6, v8_7] <;> ring

/-- Multiplication is `F`-linear in the second variable. -/
lemma mul_smul (c : F) (x y : AII F) : x * (c • y) = c • (x * y) := by
  apply ext; funext k; match k with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [c_mul, c_smul, mulC, Pi.smul_apply, smul_eq_mul, v8_0, v8_1, v8_2, v8_3,
        v8_4, v8_5, v8_6, v8_7] <;> ring

/-- `c • 1 = algebraMap c`. -/
lemma smul_one (c : F) : c • (1 : AII F) = algMap c := by
  apply ext; funext k; match k with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [c_smul, c_one, algMap_c, Pi.smul_apply, smul_eq_mul, v8_0, v8_1, v8_2, v8_3,
        v8_4, v8_5, v8_6, v8_7] <;> ring

/-- The `F`-algebra structure on `A(I,I)`. -/
instance : Algebra F (AII F) where
  algebraMap := algMapHom
  commutes' := by
    intro c x
    calc algMap c * x = (c • (1 : AII F)) * x := by rw [smul_one]
      _ = c • ((1 : AII F) * x) := smul_mul c 1 x
      _ = c • (x * (1 : AII F)) := by rw [one_mul, mul_one]
      _ = x * (c • (1 : AII F)) := (mul_smul c x 1).symm
      _ = x * algMap c := by rw [smul_one]
  smul_def' := by
    intro c x
    calc c • x = c • ((1 : AII F) * x) := by rw [one_mul]
      _ = (c • (1 : AII F)) * x := (smul_mul c 1 x).symm
      _ = algMap c * x := by rw [smul_one]

/-- Scalar action is compatible with multiplication. -/
instance : IsScalarTower F (AII F) (AII F) where
  smul_assoc c x y := smul_mul c x y

/-- Scalar action commutes with multiplication. -/
instance : SMulCommClass F (AII F) (AII F) where
  smul_comm c x y := by
    change c • (x * y) = x * (c • y)
    rw [mul_smul]

end AII
end AIIPaper
end Zpd

namespace Zpd
namespace AIIPaper
namespace AII

variable {F : Type*} [Field F]

/-- Basis vector `e1`. -/
def e1 : AII F := ⟨![1,0,0,0,0,0,0,0]⟩
/-- Basis vector `e2`. -/
def e2 : AII F := ⟨![0,1,0,0,0,0,0,0]⟩
/-- Basis vector `a1`. -/
def a1 : AII F := ⟨![0,0,1,0,0,0,0,0]⟩
/-- Basis vector `a2`. -/
def a2 : AII F := ⟨![0,0,0,1,0,0,0,0]⟩
/-- Basis vector `b1`. -/
def b1 : AII F := ⟨![0,0,0,0,1,0,0,0]⟩
/-- Basis vector `b2`. -/
def b2 : AII F := ⟨![0,0,0,0,0,1,0,0]⟩
/-- Basis vector `gamma`. -/
def gamma : AII F := ⟨![0,0,0,0,0,0,1,0]⟩
/-- Basis vector `delta`. -/
def delta : AII F := ⟨![0,0,0,0,0,0,0,1]⟩

@[simp] lemma e1_c : (e1 : AII F).c = ![1,0,0,0,0,0,0,0] := rfl
@[simp] lemma e2_c : (e2 : AII F).c = ![0,1,0,0,0,0,0,0] := rfl
@[simp] lemma a1_c : (a1 : AII F).c = ![0,0,1,0,0,0,0,0] := rfl
@[simp] lemma a2_c : (a2 : AII F).c = ![0,0,0,1,0,0,0,0] := rfl
@[simp] lemma b1_c : (b1 : AII F).c = ![0,0,0,0,1,0,0,0] := rfl
@[simp] lemma b2_c : (b2 : AII F).c = ![0,0,0,0,0,1,0,0] := rfl
@[simp] lemma gamma_c : (gamma : AII F).c = ![0,0,0,0,0,0,1,0] := rfl
@[simp] lemma delta_c : (delta : AII F).c = ![0,0,0,0,0,0,0,1] := rfl

/-- The eight basis vectors span every element by coordinates. -/
lemma eq_coords (x : AII F) :
    x = x.c 0 • e1 + x.c 1 • e2 + x.c 2 • a1 + x.c 3 • a2 +
        x.c 4 • b1 + x.c 5 • b2 + x.c 6 • gamma + x.c 7 • delta := by
  apply ext; funext k
  match k with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [c_add, c_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        e1_c, e2_c, a1_c, a2_c, b1_c, b2_c, gamma_c, delta_c,
        v8_0, v8_1, v8_2, v8_3, v8_4, v8_5, v8_6, v8_7]
      ring

/-- `e1` is idempotent. -/
lemma e1_idem : (e1 : AII F) * (e1 : AII F) = (e1 : AII F) := by
  apply ext; funext k; match k with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [c_mul, mulC, e1_c, v8_0, v8_1, v8_2, v8_3, v8_4, v8_5, v8_6, v8_7] <;> ring

/-- `e2` is idempotent. -/
lemma e2_idem : (e2 : AII F) * (e2 : AII F) = (e2 : AII F) := by
  apply ext; funext k; match k with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [c_mul, mulC, e2_c, v8_0, v8_1, v8_2, v8_3, v8_4, v8_5, v8_6, v8_7] <;> ring

/-- `e1 + a1` is idempotent. -/
lemma e1_add_a1_idem : ((e1 : AII F) + (a1 : AII F)) * (e1 + a1) = e1 + a1 := by
  apply ext; funext k; match k with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [c_mul, mulC, c_add, Pi.add_apply, e1_c, a1_c,
        v8_0, v8_1, v8_2, v8_3, v8_4, v8_5, v8_6, v8_7]
      ring

/-- `e1 + a2` is idempotent. -/
lemma e1_add_a2_idem : ((e1 : AII F) + (a2 : AII F)) * (e1 + a2) = e1 + a2 := by
  apply ext; funext k; match k with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [c_mul, mulC, c_add, Pi.add_apply, e1_c, a2_c,
        v8_0, v8_1, v8_2, v8_3, v8_4, v8_5, v8_6, v8_7]
      ring

/-- `e2 + b1` is idempotent. -/
lemma e2_add_b1_idem : ((e2 : AII F) + (b1 : AII F)) * (e2 + b1) = e2 + b1 := by
  apply ext; funext k; match k with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [c_mul, mulC, c_add, Pi.add_apply, e2_c, b1_c,
        v8_0, v8_1, v8_2, v8_3, v8_4, v8_5, v8_6, v8_7]
      ring

/-- `e2 + b2` is idempotent. -/
lemma e2_add_b2_idem : ((e2 : AII F) + (b2 : AII F)) * (e2 + b2) = e2 + b2 := by
  apply ext; funext k; match k with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [c_mul, mulC, c_add, Pi.add_apply, e2_c, b2_c,
        v8_0, v8_1, v8_2, v8_3, v8_4, v8_5, v8_6, v8_7]
      ring

/-- Product `a1 * b1 = gamma`. -/
lemma a1_mul_b1 : (a1 : AII F) * (b1 : AII F) = (gamma : AII F) := by
  apply ext; funext k; match k with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [c_mul, mulC, a1_c, b1_c, gamma_c,
        v8_0, v8_1, v8_2, v8_3, v8_4, v8_5, v8_6, v8_7] <;> ring

/-- Product `b1 * a1 = delta`. -/
lemma b1_mul_a1 : (b1 : AII F) * (a1 : AII F) = (delta : AII F) := by
  apply ext; funext k; match k with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [c_mul, mulC, a1_c, b1_c, delta_c,
        v8_0, v8_1, v8_2, v8_3, v8_4, v8_5, v8_6, v8_7] <;> ring

/-- The algebra `A(I,I)` is generated by its idempotents. -/
theorem generatedByIdempotents : GeneratedByIdempotents (K := F) (A := AII F) := by
  unfold GeneratedByIdempotents
  let S : Subalgebra F (AII F) := Algebra.adjoin F {e : AII F | IsIdempotentElem e}
  have hE1 : e1 ∈ S := Algebra.subset_adjoin (by change e1 * e1 = e1; exact e1_idem)
  have hE2 : e2 ∈ S := Algebra.subset_adjoin (by change e2 * e2 = e2; exact e2_idem)
  have hE1A1 : e1 + a1 ∈ S :=
    Algebra.subset_adjoin (by change (e1 + a1) * (e1 + a1) = e1 + a1; exact e1_add_a1_idem)
  have hE1A2 : e1 + a2 ∈ S :=
    Algebra.subset_adjoin (by change (e1 + a2) * (e1 + a2) = e1 + a2; exact e1_add_a2_idem)
  have hE2B1 : e2 + b1 ∈ S :=
    Algebra.subset_adjoin (by change (e2 + b1) * (e2 + b1) = e2 + b1; exact e2_add_b1_idem)
  have hE2B2 : e2 + b2 ∈ S :=
    Algebra.subset_adjoin (by change (e2 + b2) * (e2 + b2) = e2 + b2; exact e2_add_b2_idem)
  have hA1 : a1 ∈ S := by
    have h := S.sub_mem hE1A1 hE1
    simpa only [add_sub_cancel_left] using h
  have hA2 : a2 ∈ S := by
    have h := S.sub_mem hE1A2 hE1
    simpa only [add_sub_cancel_left] using h
  have hB1 : b1 ∈ S := by
    have h := S.sub_mem hE2B1 hE2
    simpa only [add_sub_cancel_left] using h
  have hB2 : b2 ∈ S := by
    have h := S.sub_mem hE2B2 hE2
    simpa only [add_sub_cancel_left] using h
  have hGam : gamma ∈ S := by
    have h := S.mul_mem hA1 hB1
    rwa [a1_mul_b1] at h
  have hDel : delta ∈ S := by
    have h := S.mul_mem hB1 hA1
    rwa [b1_mul_a1] at h
  have hAny : ∀ x : AII F, x ∈ S := by
    intro x
    rw [eq_coords x]
    exact S.add_mem (S.add_mem (S.add_mem (S.add_mem (S.add_mem (S.add_mem
      (S.add_mem (S.smul_mem hE1 (x.c 0)) (S.smul_mem hE2 (x.c 1)))
      (S.smul_mem hA1 (x.c 2))) (S.smul_mem hA2 (x.c 3)))
      (S.smul_mem hB1 (x.c 4))) (S.smul_mem hB2 (x.c 5)))
      (S.smul_mem hGam (x.c 6))) (S.smul_mem hDel (x.c 7))
  apply le_antisymm le_top
  intro x _
  exact hAny x

/-- `lem:aii-zpd`: for every field `F`, `A(I,I)` is zero product determined. -/
theorem paper_lem_aii_zpd : IsZPDAlgebra (K := F) (A := AII F) :=
  isZPD_of_generatedByIdempotents (K := F) (A := AII F) generatedByIdempotents

end AII
end AIIPaper
end Zpd
namespace Zpd
namespace AIIPaper
namespace AII
end AII
end AIIPaper
end Zpd

/- ===== MunnDefect.lean ===== -/

open scoped TensorProduct
open LinearMap

namespace Zpd
namespace AIIPaper
namespace AII

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

variable {F : Type*} [Field F]

/-- Linear equivalence between `A(I,I)` and its coordinate vector space. -/
def equivFun : AII F ≃ₗ[F] (Fin 8 → F) where
  toFun x := x.c
  map_add' x y := rfl
  map_smul' c x := rfl
  invFun v := ⟨v⟩
  left_inv x := by cases x; rfl
  right_inv v := rfl

/-- `A(I,I)` is finite-dimensional. -/
instance instFiniteDimensional : FiniteDimensional F (AII F) :=
  LinearEquiv.finiteDimensional (equivFun (F := F)).symm

/-- The dimension of `A(I,I)` is `8`. -/
theorem finrank_eq_eight : Module.finrank F (AII F) = 8 := by
  have h := (equivFun (F := F)).finrank_eq
  rw [Module.finrank_fintype_fun_eq_card] at h
  simpa only [Fintype.card_fin] using h

/-- Standard basis of `A(I,I)` indexed by `Fin 8`. -/
noncomputable def stdBasis : Module.Basis (Fin 8) F (AII F) :=
  Module.Basis.ofEquivFun (equivFun (F := F))

/-- Coordinates of a vector in the standard basis. -/
lemma stdBasis_repr_apply (x : AII F) (i : Fin 8) :
    (stdBasis (F := F)).repr x i = x.c i := by
  rw [stdBasis, Module.Basis.ofEquivFun_repr_apply]
  rfl

/-- Coordinates of the standard basis vectors. -/
lemma stdBasis_c_apply (i j : Fin 8) :
    ((stdBasis (F := F)) i).c j = if j = i then 1 else 0 := by
  have h : ((stdBasis (F := F)) i) = (⟨Pi.single i (1 : F)⟩ : AII F) := by
    rw [stdBasis, Module.Basis.coe_ofEquivFun]
    rfl
  rw [h]
  simp only [Pi.single_apply]

/-- Coordinate linear functional `coord i`. -/
def coord (i : Fin 8) : AII F →ₗ[F] F :=
  (LinearMap.proj i).comp (equivFun (F := F)).toLinearMap

@[simp] lemma coord_apply (i : Fin 8) (x : AII F) : coord i x = x.c i := rfl

/-- The bilinear sandwich map `m_2(a,b) = a e2 b`. -/
def m2 : AII F →ₗ[F] AII F →ₗ[F] AII F :=
  LinearMap.mk₂ F (fun a b => a * (e2 : AII F) * b)
    (by intro a1 a2 b; simp only [add_mul, mul_assoc])
    (by intro c a b; simp only [smul_mul, mul_assoc])
    (by intro a b1 b2; simp only [mul_add, mul_assoc])
    (by intro c a b; simp only [mul_smul, mul_assoc])

/-- The bilinear sandwich map `m_1(a,b) = a e1 b`. -/
def m1 : AII F →ₗ[F] AII F →ₗ[F] AII F :=
  LinearMap.mk₂ F (fun a b => a * (e1 : AII F) * b)
    (by intro a1 a2 b; simp only [add_mul, mul_assoc])
    (by intro c a b; simp only [smul_mul, mul_assoc])
    (by intro a b1 b2; simp only [mul_add, mul_assoc])
    (by intro c a b; simp only [mul_smul, mul_assoc])

@[simp] lemma m2_apply (a b : AII F) : m2 a b = a * (e2 : AII F) * b := rfl
@[simp] lemma m1_apply (a b : AII F) : m1 a b = a * (e1 : AII F) * b := rfl

/-- Coordinate formula for `m_2`. -/
lemma m2_apply_c (a b : AII F) :
    (m2 a b).c = ![ 0,
      a.c 1 * b.c 1,
      a.c 2 * b.c 1,
      a.c 3 * b.c 1,
      a.c 1 * b.c 4,
      a.c 1 * b.c 5,
      a.c 2 * b.c 4 + a.c 3 * b.c 5,
      a.c 1 * b.c 7 + a.c 7 * b.c 1 ] := by
  funext k
  match k with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [m2_apply, c_mul, mulC, e2_c, v8_0, v8_1, v8_2, v8_3, v8_4, v8_5, v8_6,
        v8_7] <;> ring

/-- Coordinate formula for `m_1`. -/
lemma m1_apply_c (a b : AII F) :
    (m1 a b).c = ![ a.c 0 * b.c 0,
      0,
      a.c 0 * b.c 2,
      a.c 0 * b.c 3,
      a.c 4 * b.c 0,
      a.c 5 * b.c 0,
      a.c 0 * b.c 6 + a.c 6 * b.c 0,
      a.c 4 * b.c 2 + a.c 5 * b.c 3 ] := by
  funext k
  match k with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [m1_apply, c_mul, mulC, e1_c, v8_0, v8_1, v8_2, v8_3, v8_4, v8_5, v8_6,
        v8_7] <;> ring

end AII
end AIIPaper
end Zpd

namespace Zpd
namespace AIIPaper
namespace AII

variable {F : Type*} [Field F]

@[simp] lemma m2_c0 (a b : AII F) : (m2 a b).c 0 = 0 := by
  rw [m2_apply_c]; rfl
@[simp] lemma m2_c1 (a b : AII F) : (m2 a b).c 1 = a.c 1 * b.c 1 := by
  rw [m2_apply_c]; simp only [v8_1]
@[simp] lemma m2_c2 (a b : AII F) : (m2 a b).c 2 = a.c 2 * b.c 1 := by
  rw [m2_apply_c]; simp only [v8_2]
@[simp] lemma m2_c3 (a b : AII F) : (m2 a b).c 3 = a.c 3 * b.c 1 := by
  rw [m2_apply_c]; simp only [v8_3]
@[simp] lemma m2_c4 (a b : AII F) : (m2 a b).c 4 = a.c 1 * b.c 4 := by
  rw [m2_apply_c]; simp only [v8_4]
@[simp] lemma m2_c5 (a b : AII F) : (m2 a b).c 5 = a.c 1 * b.c 5 := by
  rw [m2_apply_c]; simp only [v8_5]
@[simp] lemma m2_c6 (a b : AII F) : (m2 a b).c 6 = a.c 2 * b.c 4 + a.c 3 * b.c 5 := by
  rw [m2_apply_c]; simp only [v8_6]
@[simp] lemma m2_c7 (a b : AII F) : (m2 a b).c 7 = a.c 1 * b.c 7 + a.c 7 * b.c 1 := by
  rw [m2_apply_c]; simp only [v8_7]

/-- Coordinate criterion for a zero product of `m2`. -/
lemma m2_eq_zero_iff (a b : AII F) :
    m2 a b = 0 ↔
      a.c 1 * b.c 1 = 0 ∧ a.c 2 * b.c 1 = 0 ∧ a.c 3 * b.c 1 = 0 ∧
      a.c 1 * b.c 4 = 0 ∧ a.c 1 * b.c 5 = 0 ∧
      a.c 2 * b.c 4 + a.c 3 * b.c 5 = 0 ∧
      a.c 1 * b.c 7 + a.c 7 * b.c 1 = 0 := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have := congrArg (fun x : AII F => x.c 1) h
      simpa only [m2_c1, c_zero, Pi.zero_apply] using this
    · have := congrArg (fun x : AII F => x.c 2) h
      simpa only [m2_c2, c_zero, Pi.zero_apply] using this
    · have := congrArg (fun x : AII F => x.c 3) h
      simpa only [m2_c3, c_zero, Pi.zero_apply] using this
    · have := congrArg (fun x : AII F => x.c 4) h
      simpa only [m2_c4, c_zero, Pi.zero_apply] using this
    · have := congrArg (fun x : AII F => x.c 5) h
      simpa only [m2_c5, c_zero, Pi.zero_apply] using this
    · have := congrArg (fun x : AII F => x.c 6) h
      simpa only [m2_c6, c_zero, Pi.zero_apply] using this
    · have := congrArg (fun x : AII F => x.c 7) h
      simpa only [m2_c7, c_zero, Pi.zero_apply] using this
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7⟩
    apply ext; funext k
    match k with
    | 0 => simp only [m2_c0, c_zero, Pi.zero_apply]
    | 1 => rw [m2_c1, h1]; simp only [c_zero, Pi.zero_apply]
    | 2 => rw [m2_c2, h2]; simp only [c_zero, Pi.zero_apply]
    | 3 => rw [m2_c3, h3]; simp only [c_zero, Pi.zero_apply]
    | 4 => rw [m2_c4, h4]; simp only [c_zero, Pi.zero_apply]
    | 5 => rw [m2_c5, h5]; simp only [c_zero, Pi.zero_apply]
    | 6 => rw [m2_c6, h6]; simp only [c_zero, Pi.zero_apply]
    | 7 => rw [m2_c7, h7]; simp only [c_zero, Pi.zero_apply]

/-- If the left factor lies in `ker(a ↦ a e2)`, then `m2 a b = 0` for every `b`. -/
lemma m2_eq_zero_of_left_support (a b : AII F)
    (ha1 : a.c 1 = 0) (ha2 : a.c 2 = 0) (ha3 : a.c 3 = 0) (ha7 : a.c 7 = 0) :
    m2 a b = 0 := by
  rw [m2_eq_zero_iff]
  refine ⟨by rw [ha1, zero_mul], by rw [ha2, zero_mul], by rw [ha3, zero_mul],
    by rw [ha1, zero_mul], by rw [ha1, zero_mul], by rw [ha2, ha3, zero_mul, zero_mul, add_zero],
    by rw [ha1, ha7, zero_mul, zero_mul, add_zero]⟩

/-- If the right factor lies in `ker(b ↦ e2 b)`, then `m2 a b = 0` for every `a`. -/
lemma m2_eq_zero_of_right_support (a b : AII F)
    (hb1 : b.c 1 = 0) (hb4 : b.c 4 = 0) (hb5 : b.c 5 = 0) (hb7 : b.c 7 = 0) :
    m2 a b = 0 := by
  rw [m2_eq_zero_iff]
  refine ⟨by rw [hb1, mul_zero], by rw [hb1, mul_zero], by rw [hb1, mul_zero],
    by rw [hb4, mul_zero], by rw [hb5, mul_zero], by rw [hb4, hb5, mul_zero, mul_zero, add_zero],
    by rw [hb7, hb1, mul_zero, mul_zero, add_zero]⟩

end AII
end AIIPaper
end Zpd

namespace Zpd
namespace AIIPaper
namespace AII

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

variable {F : Type*} [Field F]

/-- Bilinear forms on `A(I,I)`. -/
abbrev Bilin (F : Type*) [Field F] := AII F →ₗ[F] AII F →ₗ[F] F

/-- Subspace of bilinear forms vanishing on all zero pairs of a bilinear map `μ`. -/
def vanishingForms (μ : AII F →ₗ[F] AII F →ₗ[F] AII F) : Submodule F (Bilin F) where
  carrier := {φ | ∀ a b : AII F, μ a b = 0 → φ a b = 0}
  zero_mem' := by
    intro a b h
    rfl
  add_mem' := by
    intro φ ψ hφ hψ a b h
    simp only [LinearMap.add_apply, hφ a b h, hψ a b h, add_zero]
  smul_mem' := by
    intro c φ hφ a b h
    simp only [LinearMap.smul_apply, hφ a b h, smul_zero]

/-- Forms vanishing on zero pairs of `m2` (sandwich by `e2`). -/
def W2 : Submodule F (Bilin F) := vanishingForms (m2 (F := F))

/-- Forms vanishing on zero pairs of `m1` (sandwich by `e1`). -/
def W1 : Submodule F (Bilin F) := vanishingForms (m1 (F := F))

@[simp] lemma mem_W2 {φ : Bilin F} :
    φ ∈ W2 ↔ ∀ a b : AII F, m2 a b = 0 → φ a b = 0 := Iff.rfl

@[simp] lemma mem_W1 {φ : Bilin F} :
    φ ∈ W1 ↔ ∀ a b : AII F, m1 a b = 0 → φ a b = 0 := Iff.rfl

/-- Two bilinear forms equal on all pairs of standard basis vectors are equal. -/
lemma bilin_ext_basis {φ ψ : Bilin F}
    (h : ∀ i j : Fin 8, φ (stdBasis i) (stdBasis j) = ψ (stdBasis i) (stdBasis j)) :
    φ = ψ := by
  have hmat : LinearMap.BilinForm.toMatrix (stdBasis (F := F)) φ =
      LinearMap.BilinForm.toMatrix (stdBasis (F := F)) ψ := by
    ext i j
    simp only [LinearMap.BilinForm.toMatrix_apply]
    exact h i j
  calc φ = Matrix.toBilin (stdBasis (F := F))
          (LinearMap.BilinForm.toMatrix (stdBasis (F := F)) φ) :=
        (Matrix.toBilin_toMatrix (stdBasis (F := F)) φ).symm
    _ = Matrix.toBilin (stdBasis (F := F))
          (LinearMap.BilinForm.toMatrix (stdBasis (F := F)) ψ) := by rw [hmat]
    _ = ψ := Matrix.toBilin_toMatrix (stdBasis (F := F)) ψ

/-- Expansion of a bilinear form in the standard basis. -/
lemma bilin_apply_eq_sum (φ : Bilin F) (a b : AII F) :
    φ a b = ∑ i : Fin 8, ∑ j : Fin 8,
      a.c i * φ (stdBasis i) (stdBasis j) * b.c j := by
  conv_lhs => rw [← Matrix.toBilin_toMatrix (stdBasis (F := F)) φ]
  rw [Matrix.toBilin_apply]
  simp only [stdBasis_repr_apply, LinearMap.BilinForm.toMatrix_apply]

/-- The eight coordinate positions parametrizing `W2`. -/
def paramPair : Fin 8 → Fin 8 × Fin 8
  | 0 => (1, 1)
  | 1 => (1, 4)
  | 2 => (1, 5)
  | 3 => (1, 7)
  | 4 => (2, 1)
  | 5 => (3, 1)
  | 6 => (7, 1)
  | 7 => (2, 4)

/-- Evaluation of a bilinear form on a pair of standard basis vectors, as a linear map. -/
noncomputable def evalBilin (i j : Fin 8) : Bilin F →ₗ[F] F where
  toFun φ := φ (stdBasis i) (stdBasis j)
  map_add' φ ψ := rfl
  map_smul' c φ := rfl

/-- The parameter extraction map from bilinear forms to `F^8`. -/
noncomputable def paramMap : Bilin F →ₗ[F] (Fin 8 → F) :=
  LinearMap.pi (fun k => evalBilin (F := F) (paramPair k).1 (paramPair k).2)

@[simp] lemma paramMap_apply (φ : Bilin F) (k : Fin 8) :
    paramMap φ k = φ (stdBasis (paramPair k).1) (stdBasis (paramPair k).2) := rfl

/-- Existence of a zero product of `m2` with prescribed left support conditions. -/
lemma m2_zero_of_left_basis (i j : Fin 8)
    (hi : i = 0 ∨ i = 4 ∨ i = 5 ∨ i = 6) :
    m2 (stdBasis (F := F) i) (stdBasis (F := F) j) = 0 := by
  rcases hi with rfl | rfl | rfl | rfl <;>
    apply m2_eq_zero_of_left_support <;>
    simp only [stdBasis_c_apply] <;> norm_num

/-- Existence of a zero product of `m2` with prescribed right support conditions. -/
lemma m2_zero_of_right_basis (i j : Fin 8)
    (hj : j = 0 ∨ j = 2 ∨ j = 3 ∨ j = 6) :
    m2 (stdBasis (F := F) i) (stdBasis (F := F) j) = 0 := by
  rcases hj with rfl | rfl | rfl | rfl <;>
    apply m2_eq_zero_of_right_support <;>
    simp only [stdBasis_c_apply] <;> norm_num

end AII
end AIIPaper
end Zpd

namespace Zpd
namespace AIIPaper
namespace AII

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

variable {F : Type*} [Field F]

@[simp] lemma paramPair_0 : paramPair 0 = (1, 1) := rfl
@[simp] lemma paramPair_1 : paramPair 1 = (1, 4) := rfl
@[simp] lemma paramPair_2 : paramPair 2 = (1, 5) := rfl
@[simp] lemma paramPair_3 : paramPair 3 = (1, 7) := rfl
@[simp] lemma paramPair_4 : paramPair 4 = (2, 1) := rfl
@[simp] lemma paramPair_5 : paramPair 5 = (3, 1) := rfl
@[simp] lemma paramPair_6 : paramPair 6 = (7, 1) := rfl
@[simp] lemma paramPair_7 : paramPair 7 = (2, 4) := rfl

/-- A bilinear form vanishing on zero pairs of `m2` and with zero parameters is zero. -/
lemma eq_zero_of_mem_W2_param_zero {φ : Bilin F} (hφ : φ ∈ W2)
    (h : paramMap φ = 0) : φ = 0 := by
  have hp : ∀ k : Fin 8,
      φ (stdBasis (paramPair k).1) (stdBasis (paramPair k).2) = 0 := by
    intro k
    have hk := congrFun h k
    simpa only [paramMap_apply, Pi.zero_apply] using hk
  have h11 : φ (stdBasis (F := F) 1) (stdBasis 1) = 0 := by
    simpa only [paramPair_0] using hp 0
  have h14 : φ (stdBasis (F := F) 1) (stdBasis 4) = 0 := by
    simpa only [paramPair_1] using hp 1
  have h15 : φ (stdBasis (F := F) 1) (stdBasis 5) = 0 := by
    simpa only [paramPair_2] using hp 2
  have h17 : φ (stdBasis (F := F) 1) (stdBasis 7) = 0 := by
    simpa only [paramPair_3] using hp 3
  have h21 : φ (stdBasis (F := F) 2) (stdBasis 1) = 0 := by
    simpa only [paramPair_4] using hp 4
  have h31 : φ (stdBasis (F := F) 3) (stdBasis 1) = 0 := by
    simpa only [paramPair_5] using hp 5
  have h71 : φ (stdBasis (F := F) 7) (stdBasis 1) = 0 := by
    simpa only [paramPair_6] using hp 6
  have h24 : φ (stdBasis (F := F) 2) (stdBasis 4) = 0 := by
    simpa only [paramPair_7] using hp 7
  have hL : ∀ i j : Fin 8,
      (i = 0 ∨ i = 4 ∨ i = 5 ∨ i = 6) →
      φ (stdBasis (F := F) i) (stdBasis j) = 0 :=
    fun i j hi => hφ _ _ (m2_zero_of_left_basis i j hi)
  have hR : ∀ i j : Fin 8,
      (j = 0 ∨ j = 2 ∨ j = 3 ∨ j = 6) →
      φ (stdBasis (F := F) i) (stdBasis j) = 0 :=
    fun i j hj => hφ _ _ (m2_zero_of_right_basis i j hj)
  have h25 : φ (stdBasis (F := F) 2) (stdBasis 5) = 0 :=
    hφ _ _ (by rw [m2_eq_zero_iff]; simp only [stdBasis_c_apply]; norm_num)
  have h34 : φ (stdBasis (F := F) 3) (stdBasis 4) = 0 :=
    hφ _ _ (by rw [m2_eq_zero_iff]; simp only [stdBasis_c_apply]; norm_num)
  have h27 : φ (stdBasis (F := F) 2) (stdBasis 7) = 0 :=
    hφ _ _ (by rw [m2_eq_zero_iff]; simp only [stdBasis_c_apply]; norm_num)
  have h37 : φ (stdBasis (F := F) 3) (stdBasis 7) = 0 :=
    hφ _ _ (by rw [m2_eq_zero_iff]; simp only [stdBasis_c_apply]; norm_num)
  have h74 : φ (stdBasis (F := F) 7) (stdBasis 4) = 0 :=
    hφ _ _ (by rw [m2_eq_zero_iff]; simp only [stdBasis_c_apply]; norm_num)
  have h75 : φ (stdBasis (F := F) 7) (stdBasis 5) = 0 :=
    hφ _ _ (by rw [m2_eq_zero_iff]; simp only [stdBasis_c_apply]; norm_num)
  have h77 : φ (stdBasis (F := F) 7) (stdBasis 7) = 0 :=
    hφ _ _ (by rw [m2_eq_zero_iff]; simp only [stdBasis_c_apply]; norm_num)
  have hrel : φ (stdBasis (F := F) 2) (stdBasis 4) =
      φ (stdBasis (F := F) 3) (stdBasis 5) := by
    have hm : m2 ((stdBasis (F := F) 2) + (stdBasis 3))
        ((stdBasis 4) - (stdBasis 5)) = 0 := by
      rw [m2_eq_zero_iff]
      simp only [c_add, c_sub, Pi.add_apply, Pi.sub_apply, stdBasis_c_apply]
      norm_num -- explicit-proof-exempt: concrete 8-coordinate computation in A(I,I)
    have hv := hφ _ _ hm
    simp only [map_sub, map_add, LinearMap.add_apply, LinearMap.sub_apply,
      h25, h34, sub_zero, zero_sub, add_zero, zero_add, neg_eq_zero, sub_eq_zero] at hv
    exact hv
  have h35 : φ (stdBasis (F := F) 3) (stdBasis 5) = 0 := by
    rw [← hrel, h24]
  apply bilin_ext_basis
  intro i j
  simp only [LinearMap.zero_apply]
  have hrow : ∀ j, φ (stdBasis (F := F) 1) (stdBasis j) = 0 := by
    intro j
    match j with
    | 0 => exact hR 1 0 (Or.inl rfl)
    | 1 => exact h11
    | 2 => exact hR 1 2 (Or.inr (Or.inl rfl))
    | 3 => exact hR 1 3 (Or.inr (Or.inr (Or.inl rfl)))
    | 4 => exact h14
    | 5 => exact h15
    | 6 => exact hR 1 6 (Or.inr (Or.inr (Or.inr rfl)))
    | 7 => exact h17
  have hrow2 : ∀ j, φ (stdBasis (F := F) 2) (stdBasis j) = 0 := by
    intro j
    match j with
    | 0 => exact hR 2 0 (Or.inl rfl)
    | 1 => exact h21
    | 2 => exact hR 2 2 (Or.inr (Or.inl rfl))
    | 3 => exact hR 2 3 (Or.inr (Or.inr (Or.inl rfl)))
    | 4 => exact h24
    | 5 => exact h25
    | 6 => exact hR 2 6 (Or.inr (Or.inr (Or.inr rfl)))
    | 7 => exact h27
  have hrow3 : ∀ j, φ (stdBasis (F := F) 3) (stdBasis j) = 0 := by
    intro j
    match j with
    | 0 => exact hR 3 0 (Or.inl rfl)
    | 1 => exact h31
    | 2 => exact hR 3 2 (Or.inr (Or.inl rfl))
    | 3 => exact hR 3 3 (Or.inr (Or.inr (Or.inl rfl)))
    | 4 => exact h34
    | 5 => exact h35
    | 6 => exact hR 3 6 (Or.inr (Or.inr (Or.inr rfl)))
    | 7 => exact h37
  have hrow7 : ∀ j, φ (stdBasis (F := F) 7) (stdBasis j) = 0 := by
    intro j
    match j with
    | 0 => exact hR 7 0 (Or.inl rfl)
    | 1 => exact h71
    | 2 => exact hR 7 2 (Or.inr (Or.inl rfl))
    | 3 => exact hR 7 3 (Or.inr (Or.inr (Or.inl rfl)))
    | 4 => exact h74
    | 5 => exact h75
    | 6 => exact hR 7 6 (Or.inr (Or.inr (Or.inr rfl)))
    | 7 => exact h77
  match i with
  | 0 => exact hL 0 j (Or.inl rfl)
  | 1 => exact hrow j
  | 2 => exact hrow2 j
  | 3 => exact hrow3 j
  | 4 => exact hL 4 j (Or.inr (Or.inl rfl))
  | 5 => exact hL 5 j (Or.inr (Or.inr (Or.inl rfl)))
  | 6 => exact hL 6 j (Or.inr (Or.inr (Or.inr rfl)))
  | 7 => exact hrow7 j

end AII
end AIIPaper
end Zpd

namespace Zpd
namespace AIIPaper
namespace AII

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

variable {F : Type*} [Field F]

/-- The explicit bilinear form attached to eight parameters. -/
noncomputable def formOfParamsFun (p : Fin 8 → F) (a b : AII F) : F :=
  p 0 * (a.c 1 * b.c 1) + p 1 * (a.c 1 * b.c 4) + p 2 * (a.c 1 * b.c 5) +
  p 3 * (a.c 1 * b.c 7) + p 4 * (a.c 2 * b.c 1) + p 5 * (a.c 3 * b.c 1) +
  p 6 * (a.c 7 * b.c 1) + p 7 * (a.c 2 * b.c 4 + a.c 3 * b.c 5)

/-- The linear map from parameters to bilinear forms. -/
noncomputable def formOfParams (p : Fin 8 → F) : Bilin F :=
  LinearMap.mk₂ F (formOfParamsFun p)
    (by
      intro a1 a2 b
      simp only [formOfParamsFun, c_add, Pi.add_apply]
      ring)
    (by
      intro c a b
      simp only [formOfParamsFun, c_smul, Pi.smul_apply, smul_eq_mul]
      ring)
    (by
      intro a b1 b2
      simp only [formOfParamsFun, c_add, Pi.add_apply]
      ring)
    (by
      intro c a b
      simp only [formOfParamsFun, c_smul, Pi.smul_apply, smul_eq_mul]
      ring)

@[simp] lemma formOfParams_apply (p : Fin 8 → F) (a b : AII F) :
    formOfParams p a b = formOfParamsFun p a b := rfl

/-- Each explicit form from parameters vanishes on zero pairs of `m2`. -/
lemma formOfParams_mem_W2 (p : Fin 8 → F) : formOfParams p ∈ W2 := by
  rw [mem_W2]
  intro a b h
  rw [m2_eq_zero_iff] at h
  rcases h with ⟨h1, h2, h3, h4, h5, h6, h7⟩
  have h17 : a.c 1 * b.c 7 = 0 := by
    by_cases ha1 : a.c 1 = 0
    · rw [ha1, zero_mul]
    · have hb1 : b.c 1 = 0 := by
        rcases mul_eq_zero.mp h1 with h' | h'
        · exact absurd h' ha1
        · exact h'
      rw [hb1, mul_zero, add_zero] at h7
      exact h7
  have h71 : a.c 7 * b.c 1 = 0 := by
    by_cases hb1 : b.c 1 = 0
    · rw [hb1, mul_zero]
    · have ha1 : a.c 1 = 0 := by
        rcases mul_eq_zero.mp h1 with h' | h'
        · exact h'
        · exact absurd h' hb1
      rw [ha1, zero_mul, zero_add] at h7
      exact h7
  rw [formOfParams_apply]
  simp only [formOfParamsFun, h1, h2, h3, h4, h5, h6, h17, h71, mul_zero, add_zero]

/-- `paramMap` is a left inverse to `formOfParams`. -/
lemma paramMap_formOfParams (p : Fin 8 → F) : paramMap (formOfParams p) = p := by
  funext k
  match k with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [paramMap_apply, paramPair_0, paramPair_1, paramPair_2, paramPair_3,
        paramPair_4, paramPair_5, paramPair_6, paramPair_7, formOfParams_apply,
        formOfParamsFun, stdBasis_c_apply, mul_one, mul_zero, add_zero, zero_add]
      norm_num -- explicit-proof-exempt: concrete 8-coordinate computation in A(I,I)

/-- The linear map from `F^8` into `W2`. -/
noncomputable def formOfParamsLinear : (Fin 8 → F) →ₗ[F] (W2 (F := F)) where
  toFun p := ⟨formOfParams p, formOfParams_mem_W2 p⟩
  map_add' p q := by
    apply Subtype.ext
    ext a b
    simp only [Submodule.coe_add, LinearMap.add_apply, formOfParams_apply, formOfParamsFun,
      Pi.add_apply]
    ring
  map_smul' c p := by
    apply Subtype.ext
    ext a b
    simp only [Submodule.coe_smul, LinearMap.smul_apply, formOfParams_apply, formOfParamsFun,
      Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

/-- `formOfParamsLinear` is injective. -/
lemma formOfParamsLinear_injective : Function.Injective (formOfParamsLinear (F := F)) := by
  intro p q hpq
  have h := congrArg (fun φ : W2 (F := F) => paramMap (F := F) φ.1) hpq
  simpa only [formOfParamsLinear, LinearMap.coe_mk, AddHom.coe_mk, paramMap_formOfParams]
    using h

/-- The parameter map restricted to `W2` is injective. -/
lemma paramMap_W2_injective :
    Function.Injective ((paramMap (F := F)).comp (W2 (F := F)).subtype) := by
  intro φ ψ h
  apply Subtype.ext
  have hmem : (φ : Bilin F) - (ψ : Bilin F) ∈ (W2 (F := F)) :=
    @Submodule.sub_mem F (Bilin F) _ _ _ (W2 (F := F)) (φ : Bilin F) (ψ : Bilin F) φ.2 ψ.2
  have h' : paramMap (F := F) (φ : Bilin F) = paramMap (F := F) (ψ : Bilin F) := h
  have hzero : paramMap (F := F) ((φ : Bilin F) - (ψ : Bilin F)) = 0 := by
    funext k
    have hk := congrFun h' k
    simp only [paramMap_apply] at hk ⊢
    simp only [LinearMap.sub_apply, Pi.zero_apply]
    rw [sub_eq_zero]
    exact hk
  have hsub := eq_zero_of_mem_W2_param_zero hmem hzero
  exact sub_eq_zero.mp hsub

/-- The dimension of `W2` is `8`. -/
theorem finrank_W2 : Module.finrank F (W2 (F := F)) = 8 := by
  have hle := LinearMap.finrank_le_finrank_of_injective (paramMap_W2_injective (F := F))
  have hle' : Module.finrank F (W2 (F := F)) ≤ 8 := by
    simpa only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] using hle
  have hge := LinearMap.finrank_le_finrank_of_injective (formOfParamsLinear_injective (F := F))
  have hge' : 8 ≤ Module.finrank F (W2 (F := F)) := by
    simpa only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] using hge
  exact le_antisymm hle' hge'

end AII
end AIIPaper
end Zpd

/- ===== MunnSym.lean ===== -/

open scoped TensorProduct
open LinearMap

namespace Zpd
namespace AIIPaper
namespace AII

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

variable {F : Type*} [Field F]

/-- The index permutation swapping `e1 ↔ e2`, `a1 ↔ b1`, `a2 ↔ b2`, `γ ↔ δ`. -/
def sigma : Fin 8 → Fin 8
  | 0 => 1
  | 1 => 0
  | 2 => 4
  | 3 => 5
  | 4 => 2
  | 5 => 3
  | 6 => 7
  | 7 => 6

@[simp] lemma sigma_0 : sigma 0 = 1 := rfl
@[simp] lemma sigma_1 : sigma 1 = 0 := rfl
@[simp] lemma sigma_2 : sigma 2 = 4 := rfl
@[simp] lemma sigma_3 : sigma 3 = 5 := rfl
@[simp] lemma sigma_4 : sigma 4 = 2 := rfl
@[simp] lemma sigma_5 : sigma 5 = 3 := rfl
@[simp] lemma sigma_6 : sigma 6 = 7 := rfl
@[simp] lemma sigma_7 : sigma 7 = 6 := rfl

/-- The coordinate permutation swapping the two vertex corners. -/
def swapA (x : AII F) : AII F := ⟨fun k => x.c (sigma k)⟩

@[simp] lemma swapA_c_apply (x : AII F) (k : Fin 8) :
    (swapA x).c k = x.c (sigma k) := rfl

/-- `swapA` is `F`-linear. -/
def swapLin : AII F →ₗ[F] AII F where
  toFun := swapA
  map_add' x y := by
    apply ext; funext k
    simp only [swapA_c_apply, c_add, Pi.add_apply]
  map_smul' c x := by
    apply ext; funext k
    simp only [swapA_c_apply, c_smul, Pi.smul_apply, RingHom.id_apply]

@[simp] lemma swapLin_apply (x : AII F) : swapLin x = swapA x := rfl

/-- The swap is an involution. -/
lemma swapA_swapA (x : AII F) : swapA (swapA x) = x := by
  apply ext; funext k
  match k with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [swapA_c_apply, sigma_0, sigma_1, sigma_2, sigma_3, sigma_4, sigma_5,
        sigma_6, sigma_7]

/-- The swap as a linear equivalence. -/
def swapEquiv : AII F ≃ₗ[F] AII F where
  toLinearMap := swapLin
  invFun := swapA
  left_inv x := swapA_swapA x
  right_inv x := swapA_swapA x

/-- The coordinate swap is multiplicative. -/
lemma swapA_mul (x y : AII F) : swapA (x * y) = swapA x * swapA y := by
  apply ext; funext k
  match k with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [swapA_c_apply, c_mul, mulC, sigma_0, sigma_1, sigma_2, sigma_3, sigma_4,
        sigma_5, sigma_6, sigma_7, v8_0, v8_1, v8_2, v8_3, v8_4, v8_5, v8_6, v8_7]

/-- The swap sends `e2` to `e1`. -/
lemma swapA_e2 : swapA (e2 : AII F) = e1 := by
  apply ext; funext k
  match k with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [swapA_c_apply, e2_c, e1_c, sigma_0, sigma_1, sigma_2, sigma_3, sigma_4,
        sigma_5, sigma_6, sigma_7, v8_0, v8_1, v8_2, v8_3, v8_4, v8_5, v8_6, v8_7]

/-- The swap intertwines `m2` and `m1`. -/
lemma swap_m2_eq_m1 (a b : AII F) :
    swapA (m2 a b) = m1 (swapA a) (swapA b) := by
  rw [m2_apply, m1_apply, ← swapA_e2, ← swapA_mul, ← swapA_mul]

end AII
end AIIPaper
end Zpd

namespace Zpd
namespace AIIPaper
namespace AII

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

variable {F : Type*} [Field F]

@[simp] lemma swapA_zero : swapA (0 : AII F) = 0 := by
  apply ext; funext k
  simp only [swapA_c_apply, c_zero, Pi.zero_apply]

/-- Precomposition of a bilinear form by a linear map in both arguments. -/
noncomputable def precompLinear (L : AII F →ₗ[F] AII F) : Bilin F →ₗ[F] Bilin F where
  toFun φ := LinearMap.BilinForm.comp φ L L
  map_add' φ ψ := by
    ext a b
    simp only [LinearMap.BilinForm.comp_apply, LinearMap.add_apply]
  map_smul' c φ := by
    ext a b
    simp only [LinearMap.BilinForm.comp_apply, LinearMap.smul_apply, RingHom.id_apply]

@[simp] lemma precompLinear_apply (L : AII F →ₗ[F] AII F) (φ : Bilin F) (a b : AII F) :
    precompLinear L φ a b = φ (L a) (L b) := rfl

/-- Linear map `W2 → W1` induced by the coordinate swap. -/
noncomputable def W2toW1 : W2 (F := F) →ₗ[F] W1 (F := F) where
  toFun φ := ⟨precompLinear swapLin φ.1, by
    intro a b h1
    have h0 : swapA (m2 (swapA a) (swapA b)) = 0 := by
      rw [swap_m2_eq_m1, swapA_swapA, swapA_swapA, h1]
    have hm : m2 (swapA a) (swapA b) = 0 := by
      have hinj := congrArg swapA h0
      simpa only [swapA_swapA, swapA_zero] using hinj
    exact φ.2 (swapA a) (swapA b) hm⟩
  map_add' φ ψ := by
    apply Subtype.ext
    ext a b
    simp only [precompLinear_apply, Submodule.coe_add, LinearMap.add_apply]
  map_smul' c φ := by
    apply Subtype.ext
    ext a b
    simp only [precompLinear_apply, Submodule.coe_smul, LinearMap.smul_apply,
      RingHom.id_apply]

/-- Linear map `W1 → W2` induced by the coordinate swap. -/
noncomputable def W1toW2 : W1 (F := F) →ₗ[F] W2 (F := F) where
  toFun φ := ⟨precompLinear swapLin φ.1, by
    intro a b h2
    have h1 : m1 (swapA a) (swapA b) = 0 := by
      rw [← swap_m2_eq_m1, h2, swapA_zero]
    exact φ.2 (swapA a) (swapA b) h1⟩
  map_add' φ ψ := by
    apply Subtype.ext
    ext a b
    simp only [precompLinear_apply, Submodule.coe_add, LinearMap.add_apply]
  map_smul' c φ := by
    apply Subtype.ext
    ext a b
    simp only [precompLinear_apply, Submodule.coe_smul, LinearMap.smul_apply,
      RingHom.id_apply]

/-- Linear equivalence `W2 ≃ W1` induced by the coordinate swap. -/
noncomputable def W2EquivW1 : W2 (F := F) ≃ₗ[F] W1 (F := F) :=
  LinearEquiv.mk W2toW1 W1toW2
    (fun φ => by
      apply Subtype.ext
      ext a b
      change precompLinear swapLin (precompLinear swapLin (φ : Bilin F)) a b = (φ : Bilin F) a b
      simp only [precompLinear_apply, swapLin_apply, swapA_swapA])
    (fun φ => by
      apply Subtype.ext
      ext a b
      change precompLinear swapLin (precompLinear swapLin (φ : Bilin F)) a b = (φ : Bilin F) a b
      simp only [precompLinear_apply, swapLin_apply, swapA_swapA])

/-- The dimension of `W1` is `8`. -/
theorem finrank_W1 : Module.finrank F (W1 (F := F)) = 8 := by
  rw [← finrank_W2 (F := F)]
  exact (W2EquivW1 (F := F)).finrank_eq.symm

end AII
end AIIPaper
end Zpd

/- ===== MunnDim.lean ===== -/

open scoped TensorProduct
open LinearMap

namespace Zpd
namespace AIIPaper
namespace AII

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

variable {F : Type*} [Field F]

/-- A local macro for coordinate checks on products of the eight basis vectors. -/
local macro "basis_mul_simp" : tactic =>
  `(tactic| (apply ext; funext k; match k with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
        simp only [c_mul, mulC, e1_c, e2_c, a1_c, a2_c, b1_c, b2_c, gamma_c, delta_c,
          v8_0, v8_1, v8_2, v8_3, v8_4, v8_5, v8_6, v8_7] <;> ring))

/-- `a1 * e2 = a1`. -/
lemma a1_mul_e2 : (a1 : AII F) * (e2 : AII F) = a1 := by basis_mul_simp

/-- `a2 * e2 = a2`. -/
lemma a2_mul_e2 : (a2 : AII F) * (e2 : AII F) = a2 := by basis_mul_simp

/-- `e2 * b1 = b1`. -/
lemma e2_mul_b1 : (e2 : AII F) * (b1 : AII F) = b1 := by basis_mul_simp

/-- `e2 * b2 = b2`. -/
lemma e2_mul_b2 : (e2 : AII F) * (b2 : AII F) = b2 := by basis_mul_simp

/-- `e2 * delta = delta`. -/
lemma e2_mul_delta : (e2 : AII F) * (delta : AII F) = delta := by basis_mul_simp

/-- `e1 * a1 = a1`. -/
lemma e1_mul_a1 : (e1 : AII F) * (a1 : AII F) = a1 := by basis_mul_simp

/-- `e1 * a2 = a2`. -/
lemma e1_mul_a2 : (e1 : AII F) * (a2 : AII F) = a2 := by basis_mul_simp

/-- `b1 * e1 = b1`. -/
lemma b1_mul_e1 : (b1 : AII F) * (e1 : AII F) = b1 := by basis_mul_simp

/-- `b2 * e1 = b2`. -/
lemma b2_mul_e1 : (b2 : AII F) * (e1 : AII F) = b2 := by basis_mul_simp

/-- `e1 * gamma = gamma`. -/
lemma e1_mul_gamma : (e1 : AII F) * (gamma : AII F) = gamma := by basis_mul_simp

end AII
end AIIPaper
end Zpd

namespace Zpd
namespace AIIPaper
namespace AII

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

variable {F : Type*} [Field F]

/-- `A(I,I)` is a free `F`-module. -/
instance instFree : Module.Free F (AII F) :=
  Module.Free.of_basis (stdBasis (F := F))

/-- The tensor multiplication map of `m2` lands in `ker (coord 0)`. -/
lemma tensorMul_m2_mem_ker (t : AII F ⊗[F] AII F) :
    coord 0 (tensorMul (μ := m2 (F := F)) t) = 0 := by
  induction t using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul a b =>
      simp only [tensorMul_tmul, m2_c0, coord_apply, c_zero, Pi.zero_apply]
  | add x y hx hy => simp only [map_add, hx, hy, add_zero]

/-- The range of the tensor multiplication map of `m2` is `ker (coord 0)`. -/
theorem range_tensorMul_m2 :
    LinearMap.range (tensorMul (μ := m2 (F := F))) = LinearMap.ker (coord 0) := by
  apply le_antisymm
  · intro z hz
    rcases hz with ⟨t, rfl⟩
    exact LinearMap.mem_ker.mpr (tensorMul_m2_mem_ker t)
  · intro z hz
    have hz0 : z.c 0 = 0 := by
      have := hz
      rw [LinearMap.mem_ker, coord_apply] at this
      exact this
    have hz_eq : z = z.c 1 • (e2 : AII F) + z.c 2 • (a1 : AII F) +
        z.c 3 • (a2 : AII F) + z.c 4 • (b1 : AII F) + z.c 5 • (b2 : AII F) +
        z.c 6 • (gamma : AII F) + z.c 7 • (delta : AII F) := by
      conv_lhs => rw [eq_coords z]
      rw [hz0]
      simp only [zero_smul, zero_add]
    refine ⟨z.c 1 • ((e2 : AII F) ⊗ₜ[F] (e2 : AII F)) +
        z.c 2 • ((a1 : AII F) ⊗ₜ[F] (e2 : AII F)) +
        z.c 3 • ((a2 : AII F) ⊗ₜ[F] (e2 : AII F)) +
        z.c 4 • ((e2 : AII F) ⊗ₜ[F] (b1 : AII F)) +
        z.c 5 • ((e2 : AII F) ⊗ₜ[F] (b2 : AII F)) +
        z.c 6 • ((a1 : AII F) ⊗ₜ[F] (b1 : AII F)) +
        z.c 7 • ((e2 : AII F) ⊗ₜ[F] (delta : AII F)), ?_⟩
    conv_rhs => rw [hz_eq]
    simp only [map_add, map_smul, tensorMul_tmul, m2_apply, e2_idem, a1_mul_e2, a2_mul_e2,
      e2_mul_b1, e2_mul_b2, a1_mul_b1, e2_mul_delta]


end AII
end AIIPaper
end Zpd

namespace Zpd
namespace AIIPaper
namespace AII

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

variable {F : Type*} [Field F]

/-- Coordinate `1` of `m1` vanishes. -/
lemma m1_c1 (a b : AII F) : (m1 a b).c 1 = 0 := by
  rw [m1_apply_c]
  rfl

/-- `tensorMul m1` lands in `ker (coord 1)`. -/
lemma tensorMul_m1_mem_ker (t : AII F ⊗[F] AII F) :
    coord 1 (tensorMul (μ := m1 (F := F)) t) = 0 := by
  induction t using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul a b =>
      simp only [tensorMul_tmul, m1_c1, coord_apply, c_zero, Pi.zero_apply]
  | add x y hx hy => simp only [map_add, hx, hy, add_zero]

/-- The range of the tensor multiplication map of `m1` is `ker (coord 1)`. -/
theorem range_tensorMul_m1 :
    LinearMap.range (tensorMul (μ := m1 (F := F))) = LinearMap.ker (coord 1) := by
  apply le_antisymm
  · intro z hz
    rcases hz with ⟨t, rfl⟩
    exact LinearMap.mem_ker.mpr (tensorMul_m1_mem_ker t)
  · intro z hz
    have hz1 : z.c 1 = 0 := by
      have := hz
      rw [LinearMap.mem_ker, coord_apply] at this
      exact this
    have hz_eq : z = z.c 0 • (e1 : AII F) + z.c 2 • (a1 : AII F) +
        z.c 3 • (a2 : AII F) + z.c 4 • (b1 : AII F) + z.c 5 • (b2 : AII F) +
        z.c 6 • (gamma : AII F) + z.c 7 • (delta : AII F) := by
      conv_lhs => rw [eq_coords z]
      rw [hz1]
      simp only [zero_smul, zero_add, add_assoc]
    refine ⟨z.c 0 • ((e1 : AII F) ⊗ₜ[F] (e1 : AII F)) +
        z.c 2 • ((e1 : AII F) ⊗ₜ[F] (a1 : AII F)) +
        z.c 3 • ((e1 : AII F) ⊗ₜ[F] (a2 : AII F)) +
        z.c 4 • ((b1 : AII F) ⊗ₜ[F] (e1 : AII F)) +
        z.c 5 • ((b2 : AII F) ⊗ₜ[F] (e1 : AII F)) +
        z.c 6 • ((e1 : AII F) ⊗ₜ[F] (gamma : AII F)) +
        z.c 7 • ((b1 : AII F) ⊗ₜ[F] (a1 : AII F)), ?_⟩
    conv_rhs => rw [hz_eq]
    simp only [map_add, map_smul, tensorMul_tmul, m1_apply, e1_idem, e1_mul_a1, e1_mul_a2,
      b1_mul_e1, b2_mul_e1, e1_mul_gamma, b1_mul_a1]

end AII
end AIIPaper
end Zpd

/- ===== MunnDefectDim.lean ===== -/

open scoped TensorProduct
open LinearMap

namespace Zpd
namespace AIIPaper
namespace AII

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

variable {F : Type*} [Field F]

/-- Identification of bilinear forms on `A(I,I)` with the dual of its tensor square. -/
noncomputable def bilinToDual :
    Bilin F ≃ₗ[F] Module.Dual F (AII F ⊗[F] AII F) :=
  TensorProduct.lift.equiv (RingHom.id F) (AII F) (AII F) F

@[simp] lemma bilinToDual_tmul (φ : Bilin F) (a b : AII F) :
    bilinToDual φ (a ⊗ₜ[F] b) = φ a b := by
  simp only [bilinToDual, TensorProduct.lift.equiv_apply]

@[simp] lemma bilinToDual_symm_tmul (g : Module.Dual F (AII F ⊗[F] AII F)) (a b : AII F) :
    (bilinToDual (F := F)).symm g a b = g (a ⊗ₜ[F] b) := by
  simp only [bilinToDual, TensorProduct.lift.equiv_symm_apply]

/-- The forgetful linear map from forms vanishing on zero pairs to duals of the tensor square. -/
noncomputable def vanishingFormsToDual (μ : AII F →ₗ[F] AII F →ₗ[F] AII F) :
    vanishingForms μ →ₗ[F] Module.Dual F (AII F ⊗[F] AII F) :=
  (bilinToDual (F := F)).toLinearMap.comp (vanishingForms μ).subtype

/-- Every form vanishing on zero pairs annihilates `Z2 μ`. -/
lemma vanishingFormsToDual_mem (μ : AII F →ₗ[F] AII F →ₗ[F] AII F)
    (φ : vanishingForms μ) :
    vanishingFormsToDual μ φ ∈ (Z2 μ).dualAnnihilator := by
  rw [Submodule.mem_dualAnnihilator]
  intro z hz
  refine Submodule.span_induction (p := fun z _ => vanishingFormsToDual μ φ z = 0)
    ?_ ?_ ?_ ?_ hz
  · rintro t ⟨a, b, hab, rfl⟩
    simp only [vanishingFormsToDual, LinearMap.comp_apply, Submodule.coe_subtype,
      bilinToDual_tmul]
    exact φ.2 a b hab
  · simp only [map_zero]
  · intro x y hx hy ihx ihy
    simp only [map_add, ihx, ihy, add_zero]
  · intro c x hx ihx
    simp only [map_smul, ihx, smul_zero]

/-- The restricted map into the dual annihilator of `Z2 μ`. -/
noncomputable def vanishingFormsToAnn (μ : AII F →ₗ[F] AII F →ₗ[F] AII F) :
    vanishingForms μ →ₗ[F] (Z2 μ).dualAnnihilator :=
  LinearMap.codRestrict ((Z2 μ).dualAnnihilator) (vanishingFormsToDual μ)
    (vanishingFormsToDual_mem μ)

/-- Every element of the dual annihilator of `Z2 μ` is a form vanishing on zero pairs. -/
noncomputable def dualAnnToVanishingForms (μ : AII F →ₗ[F] AII F →ₗ[F] AII F) :
    (Z2 μ).dualAnnihilator →ₗ[F] vanishingForms μ :=
  LinearMap.codRestrict (vanishingForms μ)
    (((bilinToDual (F := F)).symm.toLinearMap).comp
      (Submodule.subtype ((Z2 μ).dualAnnihilator)))
    (by
      intro f a b hab
      have hmem : a ⊗ₜ[F] b ∈ Z2 μ := tmul_mem_Z2 (μ := μ) hab
      have hf : (f : Module.Dual F (AII F ⊗[F] AII F)) (a ⊗ₜ[F] b) = 0 :=
        (Submodule.mem_dualAnnihilator (f : Module.Dual F (AII F ⊗[F] AII F))).mp f.2
          (a ⊗ₜ[F] b) hmem
      change (bilinToDual (F := F)).symm (f : Module.Dual F (AII F ⊗[F] AII F)) a b = 0
      rw [bilinToDual_symm_tmul]
      exact hf)

/-- Linear equivalence `vanishingForms μ ≃ (Z2 μ)ᵀ`. -/
noncomputable def vanishingFormsEquivDualAnn (μ : AII F →ₗ[F] AII F →ₗ[F] AII F) :
    vanishingForms μ ≃ₗ[F] (Z2 μ).dualAnnihilator :=
  LinearEquiv.mk (vanishingFormsToAnn μ) (dualAnnToVanishingForms μ)
    (fun φ => by
      apply Subtype.ext
      change (bilinToDual (F := F)).symm (bilinToDual (F := F) φ.1) = φ.1
      exact (bilinToDual (F := F)).symm_apply_apply φ.1)
    (fun f => by
      apply Subtype.ext
      change bilinToDual (F := F) ((bilinToDual (F := F)).symm f.1) = f.1
      exact (bilinToDual (F := F)).apply_symm_apply f.1)

/-- Dimension formula: `dim W + dim Z2 = dim(V ⊗ V)` for `W` the zero-pair-vanishing forms. -/
theorem finrank_vanishingForms_add_finrank_Z2 (μ : AII F →ₗ[F] AII F →ₗ[F] AII F) :
    Module.finrank F (vanishingForms μ) + Module.finrank F (Z2 μ) =
      Module.finrank F (AII F ⊗[F] AII F) := by
  have h := Subspace.finrank_add_finrank_dualAnnihilator_eq (Z2 μ)
  have he := (vanishingFormsEquivDualAnn μ).finrank_eq
  rw [← he] at h
  simpa only [add_comm] using h

/-- The dimension of the tensor square of `A(I,I)` is `64`. -/
theorem finrank_tensor_square : Module.finrank F (AII F ⊗[F] AII F) = 64 := by
  rw [Module.finrank_tensorProduct]
  simp only [finrank_eq_eight]

end AII
end AIIPaper
end Zpd

namespace Zpd
namespace AIIPaper
namespace AII

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

variable {F : Type*} [Field F]

/-- `coord 0` is surjective because `coord 0 e1 = 1`. -/
lemma coord_zero_surjective : Function.Surjective (coord (0 : Fin 8) : AII F →ₗ[F] F) := by
  intro y
  refine ⟨y • (e1 : AII F), ?_⟩
  simp only [coord_apply, c_smul, Pi.smul_apply, smul_eq_mul, e1_c, v8_0, mul_one]

/-- `coord 1` is surjective because `coord 1 e2 = 1`. -/
lemma coord_one_surjective : Function.Surjective (coord (1 : Fin 8) : AII F →ₗ[F] F) := by
  intro y
  refine ⟨y • (e2 : AII F), ?_⟩
  simp only [coord_apply, c_smul, Pi.smul_apply, smul_eq_mul, e2_c, v8_1, mul_one]

/-- The kernel of `coord 0` has dimension `7`. -/
lemma finrank_ker_coord_zero :
    Module.finrank F (LinearMap.ker (coord (0 : Fin 8) : AII F →ₗ[F] F)) = 7 := by
  have h := LinearMap.finrank_range_add_finrank_ker (coord (0 : Fin 8) : AII F →ₗ[F] F)
  rw [LinearMap.range_eq_top.mpr coord_zero_surjective, finrank_top, Module.finrank_self,
    finrank_eq_eight] at h
  rw [add_comm] at h
  have h' : Module.finrank F (LinearMap.ker (coord (0 : Fin 8) : AII F →ₗ[F] F)) + 1 =
      7 + 1 := h
  exact Nat.add_right_cancel h'

/-- The kernel of `coord 1` has dimension `7`. -/
lemma finrank_ker_coord_one :
    Module.finrank F (LinearMap.ker (coord (1 : Fin 8) : AII F →ₗ[F] F)) = 7 := by
  have h := LinearMap.finrank_range_add_finrank_ker (coord (1 : Fin 8) : AII F →ₗ[F] F)
  rw [LinearMap.range_eq_top.mpr coord_one_surjective, finrank_top, Module.finrank_self,
    finrank_eq_eight] at h
  rw [add_comm] at h
  have h' : Module.finrank F (LinearMap.ker (coord (1 : Fin 8) : AII F →ₗ[F] F)) + 1 =
      7 + 1 := h
  exact Nat.add_right_cancel h'

/-- The range of the tensor multiplication map of `m2` has dimension `7`. -/
theorem finrank_range_m2 :
    Module.finrank F (LinearMap.range (tensorMul (μ := m2 (F := F)))) = 7 := by
  rw [range_tensorMul_m2]
  exact finrank_ker_coord_zero

/-- The range of the tensor multiplication map of `m1` has dimension `7`. -/
theorem finrank_range_m1 :
    Module.finrank F (LinearMap.range (tensorMul (μ := m1 (F := F)))) = 7 := by
  rw [range_tensorMul_m1]
  exact finrank_ker_coord_one

/-- The kernel of the tensor multiplication map of `m2` has dimension `57`. -/
theorem finrank_ker_m2 :
    Module.finrank F (LinearMap.ker (tensorMul (μ := m2 (F := F)))) = 57 := by
  have h := LinearMap.finrank_range_add_finrank_ker
    (tensorMul (μ := m2 (F := F)))
  rw [finrank_range_m2, finrank_tensor_square] at h
  rw [add_comm] at h
  rw [show (64 : ℕ) = 57 + 7 from rfl] at h
  exact Nat.add_right_cancel h

/-- The kernel of the tensor multiplication map of `m1` has dimension `57`. -/
theorem finrank_ker_m1 :
    Module.finrank F (LinearMap.ker (tensorMul (μ := m1 (F := F)))) = 57 := by
  have h := LinearMap.finrank_range_add_finrank_ker
    (tensorMul (μ := m1 (F := F)))
  rw [finrank_range_m1, finrank_tensor_square] at h
  rw [add_comm] at h
  rw [show (64 : ℕ) = 57 + 7 from rfl] at h
  exact Nat.add_right_cancel h

/-- The zero-product span of `m2` has dimension `56`. -/
theorem finrank_Z2_m2 :
    Module.finrank F (Z2 (μ := m2 (F := F))) = 56 := by
  have h := finrank_vanishingForms_add_finrank_Z2 (μ := m2 (F := F))
  rw [show Module.finrank F (vanishingForms (m2 (F := F))) = 8 from finrank_W2,
    finrank_tensor_square] at h
  rw [add_comm] at h
  rw [show (64 : ℕ) = 56 + 8 from rfl] at h
  exact Nat.add_right_cancel h

/-- The zero-product span of `m1` has dimension `56`. -/
theorem finrank_Z2_m1 :
    Module.finrank F (Z2 (μ := m1 (F := F))) = 56 := by
  have h := finrank_vanishingForms_add_finrank_Z2 (μ := m1 (F := F))
  rw [show Module.finrank F (vanishingForms (m1 (F := F))) = 8 from finrank_W1,
    finrank_tensor_square] at h
  rw [add_comm] at h
  rw [show (64 : ℕ) = 56 + 8 from rfl] at h
  exact Nat.add_right_cancel h

/-- The reduced defect of `m2` is `1`. -/
theorem defect_m2 :
    Module.finrank F (LinearMap.ker (tensorMul (μ := m2 (F := F)))) -
      Module.finrank F (Z2 (μ := m2 (F := F))) = 1 := by
  rw [finrank_ker_m2, finrank_Z2_m2]

/-- The reduced defect of `m1` is `1`. -/
theorem defect_m1 :
    Module.finrank F (LinearMap.ker (tensorMul (μ := m1 (F := F)))) -
      Module.finrank F (Z2 (μ := m1 (F := F))) = 1 := by
  rw [finrank_ker_m1, finrank_Z2_m1]

end AII
end AIIPaper
end Zpd

/- ===== GeneralBilin.lean ===== -/

open scoped TensorProduct
open LinearMap

namespace Zpd
namespace MunnAII

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

universe u v w

variable {F : Type*} [Field F]
variable {V : Type*} [AddCommGroup V] [Module F V]

/-- Bilinear forms on a vector space `V`. -/
abbrev BilinF (F : Type*) [Field F] (V : Type*) [AddCommGroup V] [Module F V] :=
  V →ₗ[F] V →ₗ[F] F

/-- Pure zero-product tensors of a bilinear map `μ : V × V → W`. -/
def zeroProductSetOf {W : Type*} [AddCommGroup W] [Module F W]
    (μ : V →ₗ[F] V →ₗ[F] W) : Set (V ⊗[F] V) :=
  {t | ∃ x y : V, μ x y = 0 ∧ t = x ⊗ₜ[F] y}

/-- The span of zero-product tensors of `μ`. -/
noncomputable def Z2Of {W : Type*} [AddCommGroup W] [Module F W]
    (μ : V →ₗ[F] V →ₗ[F] W) : Submodule F (V ⊗[F] V) :=
  Submodule.span F (zeroProductSetOf μ)

lemma tmul_mem_Z2Of {W : Type*} [AddCommGroup W] [Module F W]
    {μ : V →ₗ[F] V →ₗ[F] W} {x y : V} (h : μ x y = 0) :
    x ⊗ₜ[F] y ∈ Z2Of μ :=
  Submodule.subset_span ⟨x, y, h, rfl⟩

/-- The linearization `V ⊗ V → W` of a bilinear map `μ`. -/
noncomputable def tensorMulOf {W : Type*} [AddCommGroup W] [Module F W]
    (μ : V →ₗ[F] V →ₗ[F] W) : V ⊗[F] V →ₗ[F] W :=
  TensorProduct.lift μ

@[simp] lemma tensorMulOf_tmul {W : Type*} [AddCommGroup W] [Module F W]
    (μ : V →ₗ[F] V →ₗ[F] W) (x y : V) :
    tensorMulOf μ (x ⊗ₜ[F] y) = μ x y := rfl

lemma Z2Of_le_ker_tensorMulOf {W : Type*} [AddCommGroup W] [Module F W]
    (μ : V →ₗ[F] V →ₗ[F] W) : Z2Of μ ≤ LinearMap.ker (tensorMulOf μ) := by
  rw [Z2Of, Submodule.span_le]
  rintro t ⟨x, y, hxy, rfl⟩
  simp only [SetLike.mem_coe, LinearMap.mem_ker, tensorMulOf_tmul, hxy]

/-- Bilinear forms on `V` vanishing on all zero pairs of `μ`. -/
def vanishingFormsOf {W : Type*} [AddCommGroup W] [Module F W]
    (μ : V →ₗ[F] V →ₗ[F] W) : Submodule F (BilinF F V) where
  carrier := {φ | ∀ x y : V, μ x y = 0 → φ x y = 0}
  zero_mem' := by
    intro x y h
    rfl
  add_mem' := by
    intro φ ψ hφ hψ x y h
    simp only [LinearMap.add_apply, hφ x y h, hψ x y h, add_zero]
  smul_mem' := by
    intro c φ hφ x y h
    simp only [LinearMap.smul_apply, hφ x y h, smul_zero]

@[simp] lemma mem_vanishingFormsOf {W : Type*} [AddCommGroup W] [Module F W]
    {μ : V →ₗ[F] V →ₗ[F] W} {φ : BilinF F V} :
    φ ∈ vanishingFormsOf μ ↔ ∀ x y : V, μ x y = 0 → φ x y = 0 := Iff.rfl

/-- Identification of bilinear forms on `V` with duals of `V ⊗ V`. -/
noncomputable def bilinToDualV :
    BilinF F V ≃ₗ[F] Module.Dual F (V ⊗[F] V) :=
  TensorProduct.lift.equiv (RingHom.id F) V V F

@[simp] lemma bilinToDualV_tmul (φ : BilinF F V) (x y : V) :
    bilinToDualV φ (x ⊗ₜ[F] y) = φ x y := by
  simp only [bilinToDualV, TensorProduct.lift.equiv_apply]

@[simp] lemma bilinToDualV_symm_tmul (g : Module.Dual F (V ⊗[F] V)) (x y : V) :
    (bilinToDualV (F := F)).symm g x y = g (x ⊗ₜ[F] y) := by
  simp only [bilinToDualV, TensorProduct.lift.equiv_symm_apply]

/-- The linear map from vanishing forms to the dual annihilator of `Z2Of μ`. -/
noncomputable def vanishingFormsToDualV {W : Type*} [AddCommGroup W] [Module F W]
    (μ : V →ₗ[F] V →ₗ[F] W) :
    vanishingFormsOf μ →ₗ[F] Module.Dual F (V ⊗[F] V) :=
  (bilinToDualV (F := F) (V := V)).toLinearMap.comp (vanishingFormsOf μ).subtype

lemma vanishingFormsToDualV_mem {W : Type*} [AddCommGroup W] [Module F W]
    (μ : V →ₗ[F] V →ₗ[F] W) (φ : vanishingFormsOf μ) :
    vanishingFormsToDualV μ φ ∈ (Z2Of μ).dualAnnihilator := by
  rw [Submodule.mem_dualAnnihilator]
  intro z hz
  refine Submodule.span_induction (p := fun z _ => vanishingFormsToDualV μ φ z = 0)
    ?_ ?_ ?_ ?_ hz
  · rintro t ⟨x, y, hxy, rfl⟩
    simp only [vanishingFormsToDualV, LinearMap.comp_apply, Submodule.coe_subtype,
      bilinToDualV_tmul]
    exact φ.2 x y hxy
  · simp only [map_zero]
  · intro x y hx hy ihx ihy
    simp only [map_add, ihx, ihy, add_zero]
  · intro c x hx ihx
    simp only [map_smul, ihx, smul_zero]

/-- The restricted map into the dual annihilator. -/
noncomputable def vanishingFormsToAnnV {W : Type*} [AddCommGroup W] [Module F W]
    (μ : V →ₗ[F] V →ₗ[F] W) :
    vanishingFormsOf μ →ₗ[F] (Z2Of μ).dualAnnihilator :=
  LinearMap.codRestrict ((Z2Of μ).dualAnnihilator) (vanishingFormsToDualV μ)
    (vanishingFormsToDualV_mem μ)

/-- Inverse map from the dual annihilator to vanishing forms. -/
noncomputable def dualAnnToVanishingFormsV {W : Type*} [AddCommGroup W] [Module F W]
    (μ : V →ₗ[F] V →ₗ[F] W) :
    (Z2Of μ).dualAnnihilator →ₗ[F] vanishingFormsOf μ :=
  LinearMap.codRestrict (vanishingFormsOf μ)
    (((bilinToDualV (F := F) (V := V)).symm.toLinearMap).comp
      (Submodule.subtype ((Z2Of μ).dualAnnihilator)))
    (by
      intro f x y hxy
      have hmem : x ⊗ₜ[F] y ∈ Z2Of μ := tmul_mem_Z2Of hxy
      have hf : (f : Module.Dual F (V ⊗[F] V)) (x ⊗ₜ[F] y) = 0 :=
        (Submodule.mem_dualAnnihilator (f : Module.Dual F (V ⊗[F] V))).mp f.2
          (x ⊗ₜ[F] y) hmem
      change (bilinToDualV (F := F) (V := V)).symm (f : Module.Dual F (V ⊗[F] V)) x y = 0
      rw [bilinToDualV_symm_tmul]
      exact hf)

/-- Linear equivalence `vanishingFormsOf μ ≃ (Z2Of μ)ᵀ`. -/
noncomputable def vanishingFormsEquivDualAnnV {W : Type*} [AddCommGroup W] [Module F W]
    (μ : V →ₗ[F] V →ₗ[F] W) :
    vanishingFormsOf μ ≃ₗ[F] (Z2Of μ).dualAnnihilator :=
  LinearEquiv.mk (vanishingFormsToAnnV μ) (dualAnnToVanishingFormsV μ)
    (fun φ => by
      apply Subtype.ext
      change (bilinToDualV (F := F) (V := V)).symm
        (bilinToDualV (F := F) (V := V) φ.1) = φ.1
      exact (bilinToDualV (F := F) (V := V)).symm_apply_apply φ.1)
    (fun f => by
      apply Subtype.ext
      change bilinToDualV (F := F) (V := V)
        ((bilinToDualV (F := F) (V := V)).symm f.1) = f.1
      exact (bilinToDualV (F := F) (V := V)).apply_symm_apply f.1)

/-- Dimension formula `dim W + dim Z2 = dim(V ⊗ V)` for `V` finite-dimensional. -/
theorem finrank_vanishingFormsOf_add_finrank_Z2Of [FiniteDimensional F V]
    {W : Type*} [AddCommGroup W] [Module F W]
    (μ : V →ₗ[F] V →ₗ[F] W) :
    Module.finrank F (vanishingFormsOf μ) + Module.finrank F (Z2Of μ) =
      Module.finrank F (V ⊗[F] V) := by
  have h := Subspace.finrank_add_finrank_dualAnnihilator_eq (Z2Of μ)
  have he := (vanishingFormsEquivDualAnnV μ).finrank_eq
  rw [← he] at h
  simpa only [add_comm] using h


/-- The defect of `μ` is `dim vanishingForms - dim range`. -/
theorem defect_eq_vanishingForms_sub_range [FiniteDimensional F V]
    {W : Type*} [AddCommGroup W] [Module F W] [FiniteDimensional F W]
    (μ : V →ₗ[F] V →ₗ[F] W) :
    Module.finrank F (LinearMap.ker (tensorMulOf μ)) - Module.finrank F (Z2Of μ) =
      Module.finrank F (vanishingFormsOf μ) -
        Module.finrank F (LinearMap.range (tensorMulOf μ)) := by
  have h1 := LinearMap.finrank_range_add_finrank_ker (tensorMulOf μ)
  have h2 := finrank_vanishingFormsOf_add_finrank_Z2Of μ
  have hz_le_k : Module.finrank F (Z2Of μ) ≤
      Module.finrank F (LinearMap.ker (tensorMulOf μ)) :=
    Submodule.finrank_mono (Z2Of_le_ker_tensorMulOf μ)
  have hEq : Module.finrank F (LinearMap.range (tensorMulOf μ)) +
      Module.finrank F (LinearMap.ker (tensorMulOf μ)) =
      Module.finrank F (vanishingFormsOf μ) + Module.finrank F (Z2Of μ) :=
    h1.trans h2.symm
  have hkz : Module.finrank F (LinearMap.ker (tensorMulOf μ)) =
      (Module.finrank F (LinearMap.ker (tensorMulOf μ)) - Module.finrank F (Z2Of μ)) +
        Module.finrank F (Z2Of μ) := (Nat.sub_add_cancel hz_le_k).symm
  rw [hkz] at hEq
  have hEq' : (Module.finrank F (LinearMap.range (tensorMulOf μ)) +
      (Module.finrank F (LinearMap.ker (tensorMulOf μ)) - Module.finrank F (Z2Of μ))) +
      Module.finrank F (Z2Of μ) =
      Module.finrank F (vanishingFormsOf μ) + Module.finrank F (Z2Of μ) := by
    rw [add_assoc]
    exact hEq
  have hEq'' : Module.finrank F (LinearMap.range (tensorMulOf μ)) +
      (Module.finrank F (LinearMap.ker (tensorMulOf μ)) - Module.finrank F (Z2Of μ)) =
      Module.finrank F (vanishingFormsOf μ) := Nat.add_right_cancel hEq'
  have hsum : (Module.finrank F (LinearMap.ker (tensorMulOf μ)) -
      Module.finrank F (Z2Of μ)) +
      Module.finrank F (LinearMap.range (tensorMulOf μ)) =
      Module.finrank F (vanishingFormsOf μ) := by
    rw [add_comm]
    exact hEq''
  exact (Nat.sub_eq_of_eq_add hsum.symm).symm

end MunnAII
end Zpd

/- ===== MunnAlgDef.lean ===== -/

open scoped TensorProduct
open LinearMap

namespace Zpd
namespace MunnAII

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

/-- The Munn algebra with square size `n`, coefficient algebra `B`, and
sandwich matrix `P` on the underlying matrix space. -/
structure MunnAlg (F : Type*) [Field F] (n : ℕ) (B : Type*) [Ring B] [Algebra F B]
    (P : Matrix (Fin n) (Fin n) B) where
  val : Matrix (Fin n) (Fin n) B

namespace MunnAlg

variable {F : Type*} [Field F] {n : ℕ} {B : Type*} [Ring B] [Algebra F B]

/-- Extensionality for Munn algebra elements. -/
lemma ext_val {P : Matrix (Fin n) (Fin n) B} {X Y : MunnAlg F n B P}
    (h : X.val = Y.val) : X = Y := by
  cases X
  cases Y
  simp only at h
  rw [h]

/-- Underlying matrix of a Munn algebra element. -/
abbrev toMatrix {P : Matrix (Fin n) (Fin n) B} (X : MunnAlg F n B P) :
    Matrix (Fin n) (Fin n) B := X.val

instance zero {P} : Zero (MunnAlg F n B P) := ⟨⟨0⟩⟩
instance add {P} : Add (MunnAlg F n B P) := ⟨fun X Y => ⟨X.val + Y.val⟩⟩
instance neg {P} : Neg (MunnAlg F n B P) := ⟨fun X => ⟨-X.val⟩⟩
instance sub {P} : Sub (MunnAlg F n B P) := ⟨fun X Y => ⟨X.val - Y.val⟩⟩
instance smul {P} : SMul F (MunnAlg F n B P) := ⟨fun c X => ⟨c • X.val⟩⟩
instance mul {P} : Mul (MunnAlg F n B P) :=
  ⟨fun X Y => ⟨X.val * P * Y.val⟩⟩

@[simp] lemma val_zero {P} : (0 : MunnAlg F n B P).val = 0 := rfl
@[simp] lemma val_add {P} (X Y : MunnAlg F n B P) : (X + Y).val = X.val + Y.val := rfl
@[simp] lemma val_neg {P} (X : MunnAlg F n B P) : (-X).val = -X.val := rfl
@[simp] lemma val_sub {P} (X Y : MunnAlg F n B P) : (X - Y).val = X.val - Y.val := rfl
@[simp] lemma val_smul {P} (c : F) (X : MunnAlg F n B P) : (c • X).val = c • X.val := rfl
@[simp] lemma val_mul {P} (X Y : MunnAlg F n B P) : (X * Y).val = X.val * P * Y.val := rfl

instance addCommGroup {P} : AddCommGroup (MunnAlg F n B P) where
  add_assoc X Y Z := by apply ext_val; simp only [val_add]; abel
  zero_add X := by apply ext_val; simp only [val_add, val_zero, zero_add]
  add_zero X := by apply ext_val; simp only [val_add, val_zero, add_zero]
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel X := by apply ext_val; simp only [val_add, val_neg, val_zero, neg_add_cancel]
  sub_eq_add_neg X Y := by apply ext_val; simp only [val_sub, val_add, val_neg]; abel
  add_comm X Y := by apply ext_val; simp only [val_add]; exact add_comm _ _

instance module {P} : Module F (MunnAlg F n B P) where
  smul_add c X Y := by apply ext_val; simp only [val_smul, val_add]; exact smul_add _ _ _
  add_smul c d X := by apply ext_val; simp only [val_smul, val_add]; exact add_smul _ _ _
  zero_smul X := by apply ext_val; simp only [val_smul, val_zero]; exact zero_smul _ _
  one_smul X := by apply ext_val; simp only [val_smul]; exact one_smul _ _
  smul_zero c := by apply ext_val; simp only [val_smul, val_zero]; exact smul_zero _
  mul_smul c d X := by apply ext_val; simp only [val_smul]; exact mul_smul _ _ _

instance nonUnitalNonAssocRing {P} : NonUnitalNonAssocRing (MunnAlg F n B P) where
  left_distrib X Y Z := by
    apply ext_val
    simp only [val_mul, val_add, Matrix.add_mul, Matrix.mul_add]
  right_distrib X Y Z := by
    apply ext_val
    simp only [val_mul, val_add, Matrix.add_mul, Matrix.mul_add]
  zero_mul X := by
    apply ext_val
    simp only [val_mul, val_zero, Matrix.zero_mul, Matrix.mul_zero]
  mul_zero X := by
    apply ext_val
    simp only [val_mul, val_zero, Matrix.zero_mul, Matrix.mul_zero]

instance isScalarTower {P} : IsScalarTower F (MunnAlg F n B P) (MunnAlg F n B P) where
  smul_assoc c X Y := by
    apply ext_val
    change ((c • X) * Y).val = (c • (X * Y)).val
    simp only [val_smul, val_mul]
    rw [Matrix.smul_mul, Matrix.smul_mul]

instance sMulCommClass {P} : SMulCommClass F (MunnAlg F n B P) (MunnAlg F n B P) where
  smul_comm c X Y := by
    apply ext_val
    change (c • (X * Y)).val = (X * (c • Y)).val
    simp only [val_smul, val_mul]
    rw [Matrix.mul_smul]

/-- The linearization of the Munn product is `X ⊗ Y ↦ X P Y`. -/
def mulBilin (P : Matrix (Fin n) (Fin n) B) :
    MunnAlg F n B P →ₗ[F] MunnAlg F n B P →ₗ[F] MunnAlg F n B P :=
  LinearMap.mk₂ F (fun X Y => X * Y)
    (by intro X₁ X₂ Y; apply ext_val; simp only [val_add, val_mul, Matrix.add_mul])
    (by intro c X Y; apply ext_val; simp only [val_smul, val_mul, Matrix.smul_mul])
    (by intro X Y₁ Y₂; apply ext_val; simp only [val_add, val_mul, Matrix.mul_add])
    (by intro c X Y; apply ext_val; simp only [val_smul, val_mul, Matrix.mul_smul])

end MunnAlg

end MunnAII
end Zpd

/- ===== MunnBilin.lean ===== -/

open scoped TensorProduct
open LinearMap

namespace Zpd
namespace MunnAII

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

variable {F : Type*} [Field F]
variable {n : ℕ}
variable {B : Type*} [Ring B] [Algebra F B]

/-- The bilinear sandwich map `F_P(x,y) = ∑_{j,k} x_j P_{jk} y_k`. -/
def FSandwich (P : Matrix (Fin n) (Fin n) B) :
    (Fin n → B) →ₗ[F] (Fin n → B) →ₗ[F] B :=
  LinearMap.mk₂ F (fun x y => ∑ j : Fin n, ∑ k : Fin n, x j * P j k * y k)
    (by
      intro x₁ x₂ y
      simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib])
    (by
      intro c x y
      simp only [Pi.smul_apply, Algebra.smul_def, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro k _
      rw [mul_assoc (algebraMap F B c) (x j) (P j k), mul_assoc (algebraMap F B c) (x j * P j k) (y k)])
    (by
      intro x y₁ y₂
      simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib])
    (by
      intro c x y
      simp only [Pi.smul_apply, Algebra.smul_def, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro k _
      -- move the central scalar past `x j * P j k`
      rw [← mul_assoc, ← Algebra.commutes c (x j * P j k), mul_assoc])

@[simp] lemma FSandwich_apply (P : Matrix (Fin n) (Fin n) B) (x y : Fin n → B) :
    FSandwich (F := F) P x y = ∑ j : Fin n, ∑ k : Fin n, x j * P j k * y k := rfl

/-- The matrix with a single entry `p` at position `(j0,k0)`. -/
def singleEntry (p : B) (j0 k0 : Fin n) : Matrix (Fin n) (Fin n) B :=
  fun j k => if j = j0 ∧ k = k0 then p else 0

lemma singleEntry_apply (p : B) (j0 k0 j k : Fin n) :
    singleEntry p j0 k0 j k = if j = j0 ∧ k = k0 then p else 0 := rfl

/-- The sandwich form of a single-entry matrix is `m_p` on the two selected coordinates. -/
lemma FSandwich_singleEntry (p : B) (j0 k0 : Fin n) (x y : Fin n → B) :
    FSandwich (F := F) (singleEntry p j0 k0) x y = x j0 * p * y k0 := by
  rw [FSandwich_apply]
  rw [Finset.sum_eq_single j0]
  · rw [Finset.sum_eq_single k0]
    · rw [singleEntry_apply, ite_eq_left (show j0 = j0 ∧ k0 = k0 from ⟨rfl, rfl⟩)]
    · intro k _ hk
      rw [singleEntry_apply, ite_eq_right (fun h : j0 = j0 ∧ k = k0 => hk h.2)]
      simp only [mul_zero, zero_mul]
    · intro h
      exact absurd (Finset.mem_univ k0) h
  · intro j _ hj
    apply Finset.sum_eq_zero
    intro k _
    simp only [singleEntry_apply, ite_eq_right (fun h : j = j0 ∧ k = k0 => hj h.1),
      zero_mul, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ j0) h

/-- Left multiplication by a single-entry matrix. -/
lemma mul_singleEntry_left (p : B) (j0 k0 : Fin n) (X : Matrix (Fin n) (Fin n) B)
    (i k : Fin n) :
    (X * singleEntry p j0 k0) i k = if k = k0 then X i j0 * p else 0 := by
  rw [Matrix.mul_apply]
  by_cases hk : k = k0
  · rw [ite_eq_left hk]
    rw [Finset.sum_eq_single j0]
    · rw [singleEntry_apply, ite_eq_left (show j0 = j0 ∧ k = k0 from ⟨rfl, hk⟩)]
    · intro j _ hj
      simp only [singleEntry_apply, ite_eq_right (fun h : j = j0 ∧ k = k0 => hj h.1),
        mul_zero]
    · intro h
      exact absurd (Finset.mem_univ j0) h
  · rw [ite_eq_right hk]
    apply Finset.sum_eq_zero
    intro j _
    simp only [singleEntry_apply, ite_eq_right (fun h : j = j0 ∧ k = k0 => hk h.2),
      mul_zero]

/-- Entry formula for the Munn product with a single-entry sandwich matrix. -/
lemma MunnAlg.val_mul_singleEntry {P : Matrix (Fin n) (Fin n) B}
    (p : B) (j0 k0 : Fin n) (hP : P = singleEntry p j0 k0)
    (X Y : MunnAlg F n B P) (i l : Fin n) :
    (X * Y).val i l = X.val i j0 * p * Y.val k0 l := by
  subst hP
  rw [MunnAlg.val_mul, Matrix.mul_apply]
  rw [Finset.sum_eq_single k0]
  · rw [mul_singleEntry_left]
    rw [ite_eq_left rfl]
  · intro k _ hk
    rw [mul_singleEntry_left]
    simp only [ite_eq_right hk, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ k0) h

end MunnAII
end Zpd

/- ===== AIIMunn.lean ===== -/

open scoped TensorProduct
open LinearMap

namespace Zpd
namespace MunnAII

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

variable {F : Type*} [Field F]
variable {B : Type*} [Ring B] [Algebra F B]

/-- The bilinear map `(a,b) ↦ a p b` associated to an element `p`. -/
def sandwichBilin (p : B) : B →ₗ[F] B →ₗ[F] B :=
  LinearMap.mk₂ F (fun a b => a * p * b)
    (by intro a1 a2 b; simp only [add_mul, mul_assoc])
    (by
      intro c a b
      simp only [Algebra.smul_def]
      rw [mul_assoc (algebraMap F B c) a p, mul_assoc (algebraMap F B c) (a * p) b])
    (by intro a b1 b2; simp only [mul_add, mul_assoc])
    (by
      intro c a b
      simp only [Algebra.smul_def]
      rw [← mul_assoc (a * p) (algebraMap F B c) b, ← Algebra.commutes c (a * p),
        mul_assoc (algebraMap F B c) (a * p) b])

@[simp] lemma sandwichBilin_apply (p a b : B) : sandwichBilin (F := F) p a b = a * p * b := rfl

/-- The zero sandwich map is zpd (all products vanish). -/
lemma isZPD_sandwich_zero : IsZPD (sandwichBilin (F := F) (0 : B)) := by
  intro φ hzero
  refine ⟨0, ?_⟩
  intro a b
  have h : sandwichBilin (F := F) (0 : B) a b = 0 := by
    simp only [sandwichBilin_apply, mul_zero, zero_mul]
  have hφ : φ a b = 0 := hzero a b (by simpa only [sandwichBilin_apply, mul_zero, zero_mul] using h)
  simp only [hφ, map_zero, LinearMap.zero_apply]

/-- If `p` is a unit and `B` is zpd, then the sandwich map by `p` is zpd. -/
lemma isZPD_sandwich_of_unit {p q : B} (hpq : p * q = 1) (hqp : q * p = 1)
    (hB : IsZPDAlgebra (K := F) (A := B)) : IsZPD (sandwichBilin (F := F) p) := by
  intro φ hzero
  let θ : B →ₗ[F] B →ₗ[F] F :=
    LinearMap.mk₂ F (fun a b => φ (a * q) b)
      (by intro a1 a2 b; simp only [add_mul, map_add, LinearMap.add_apply])
      (by
        intro c a b
        have harg : (c • a) * q = c • (a * q) := by
          rw [Algebra.smul_def, mul_assoc, ← Algebra.smul_def]
        rw [harg]
        simp only [LinearMap.map_smul, LinearMap.smul_apply, RingHom.id_apply])
      (by intro a b1 b2; simp only [map_add, LinearMap.add_apply])
      (by intro c a b; simp only [map_smul, LinearMap.smul_apply, RingHom.id_apply])
  have hθzero : ∀ a b : B, a * b = 0 → θ a b = 0 := by
    intro a b hab
    change φ (a * q) b = 0
    apply hzero
    calc (a * q) * p * b = a * (q * p) * b := by rw [mul_assoc a q p]
      _ = a * 1 * b := by rw [hqp]
      _ = a * b := by rw [mul_one]
      _ = 0 := hab
  unfold IsZPDAlgebra at hB
  obtain ⟨τ, hτ⟩ := hB θ hθzero
  refine ⟨τ, ?_⟩
  intro a b
  have hval : φ a b = θ (a * p) b := by
    change φ a b = φ ((a * p) * q) b
    rw [mul_assoc, hpq, mul_one]
  rw [hval, hτ (a * p) b]
  rfl

end MunnAII
end Zpd

/- ===== AIIUnit.lean ===== -/

open scoped TensorProduct
open LinearMap

namespace Zpd
namespace AIIPaper
namespace AII

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

variable {F : Type*} [Field F]

/-- A local macro for coordinate checks on products of the eight basis vectors. -/
local macro "basis_mul_simp_unit" : tactic =>
  `(tactic| (apply ext; funext k; match k with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
        simp only [c_mul, mulC, c_zero, Pi.zero_apply, e1_c, e2_c, a1_c, a2_c, b1_c, b2_c,
          gamma_c, delta_c, v8_0, v8_1, v8_2, v8_3, v8_4, v8_5, v8_6, v8_7] <;> ring))

/-- `e1 * e2 = 0`. -/
lemma e1_mul_e2 : (e1 : AII F) * (e2 : AII F) = 0 := by basis_mul_simp_unit

/-- `e2 * e1 = 0`. -/
lemma e2_mul_e1 : (e2 : AII F) * (e1 : AII F) = 0 := by basis_mul_simp_unit

/-- `1 = e1 + e2` in `A(I,I)`. -/
lemma one_eq_e1_add_e2 : (1 : AII F) = (e1 : AII F) + (e2 : AII F) := by
  apply ext; funext k
  match k with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [c_one, c_add, Pi.add_apply, e1_c, e2_c, v8_0, v8_1, v8_2, v8_3, v8_4,
        v8_5, v8_6, v8_7]
      norm_num -- explicit-proof-exempt: concrete 8-coordinate computation in A(I,I)

/-- The scalar combination `α e1 + β e2` in `A(I,I)`. -/
def pComb (α β : F) : AII F := α • (e1 : AII F) + β • (e2 : AII F)

/-- Multiplication of two scalar combinations. -/
lemma pComb_mul (α β γ δ : F) :
    pComb α β * pComb γ δ = pComb (α * γ) (β * δ) := by
  unfold pComb
  rw [add_mul, mul_add, mul_add]
  simp only [smul_mul_smul, e1_idem, e2_idem, e1_mul_e2, e2_mul_e1, smul_zero, add_zero,
    zero_add]

/-- The product of two scalar multiples of `x` and `y`. -/
lemma smul_mul_smul' (c d : F) (x y : AII F) :
    (c • x) * (d • y) = (c * d) • (x * y) := by
  rw [mul_smul, smul_mul, smul_smul, mul_comm d c]

/-- `pComb 1 1 = 1`. -/
lemma pComb_one_one : pComb (1 : F) 1 = 1 := by
  rw [one_eq_e1_add_e2]
  unfold pComb
  simp only [one_smul]

/-- `pComb α β` is a unit when `α β ≠ 0`. -/
lemma pComb_isUnit {α β : F} (hα : α ≠ 0) (hβ : β ≠ 0) :
    ∃ q : AII F, pComb α β * q = 1 ∧ q * pComb α β = 1 := by
  refine ⟨pComb α⁻¹ β⁻¹, ?_, ?_⟩
  · rw [pComb_mul, mul_inv_cancel₀ hα, mul_inv_cancel₀ hβ, pComb_one_one]
  · rw [pComb_mul, inv_mul_cancel₀ hα, inv_mul_cancel₀ hβ, pComb_one_one]

/-- `m2` is the sandwich map by `e2`. -/
lemma sandwichBilin_e2 :
    Zpd.MunnAII.sandwichBilin (F := F) (e2 : AII F) = (m2 (F := F)) := by
  apply LinearMap.ext; intro a
  apply LinearMap.ext; intro b
  rfl

/-- `m1` is the sandwich map by `e1`. -/
lemma sandwichBilin_e1 :
    Zpd.MunnAII.sandwichBilin (F := F) (e1 : AII F) = (m1 (F := F)) := by
  apply LinearMap.ext; intro a
  apply LinearMap.ext; intro b
  rfl

/-- The sandwich map by a scalar multiple is a scalar multiple of the sandwich map. -/
lemma sandwichBilin_smul (c : F) (p : AII F) :
    Zpd.MunnAII.sandwichBilin (F := F) (c • p) =
      c • Zpd.MunnAII.sandwichBilin (F := F) p := by
  apply LinearMap.ext; intro a
  apply LinearMap.ext; intro b
  simp only [Zpd.MunnAII.sandwichBilin_apply, LinearMap.smul_apply, RingHom.id_apply]
  rw [mul_smul, smul_mul]

end AII
end AIIPaper
end Zpd

namespace Zpd
namespace MunnAII

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

variable {F : Type*} [Field F]
variable {V : Type*} [AddCommGroup V] [Module F V]
variable {W : Type*} [AddCommGroup W] [Module F W]

/-- Range is unchanged by scalar multiplication by a nonzero scalar. -/
lemma range_smul_eq (f : V →ₗ[F] W) {c : F} (hc : c ≠ 0) :
    LinearMap.range (c • f) = LinearMap.range f := by
  apply le_antisymm
  · rintro y ⟨x, rfl⟩
    refine ⟨c • x, ?_⟩
    simp only [LinearMap.smul_apply, RingHom.id_apply, map_smul]
  · rintro y ⟨x, rfl⟩
    refine ⟨c⁻¹ • x, ?_⟩
    simp only [LinearMap.smul_apply, RingHom.id_apply, map_smul, smul_smul,
      inv_mul_cancel₀ hc, one_smul]

/-- The linearization of a scalar multiple of a bilinear map. -/
lemma tensorMulOf_smul (μ : V →ₗ[F] V →ₗ[F] W) (c : F) :
    tensorMulOf (c • μ) = c • tensorMulOf μ := by
  apply LinearMap.ext
  intro t
  induction t using TensorProduct.induction_on with
  | zero => simp only [map_zero, smul_zero]
  | tmul x y =>
      simp only [tensorMulOf_tmul, LinearMap.smul_apply, RingHom.id_apply]
  | add x y hx hy => simp only [map_add, hx, hy, smul_add]

/-- Vanishing forms are unchanged by scalar multiplication by a nonzero scalar. -/
lemma vanishingFormsOf_smul_eq (μ : V →ₗ[F] V →ₗ[F] W) {c : F} (hc : c ≠ 0) :
    vanishingFormsOf (c • μ) = vanishingFormsOf μ := by
  apply le_antisymm
  · intro φ hφ
    rw [mem_vanishingFormsOf] at hφ ⊢
    intro x y hxy
    apply hφ x y
    simp only [LinearMap.smul_apply, RingHom.id_apply, hxy, smul_zero]
  · intro φ hφ
    rw [mem_vanishingFormsOf] at hφ ⊢
    intro x y hxy
    apply hφ x y
    have hzero : c • μ x y = 0 := by
      simpa only [LinearMap.smul_apply, RingHom.id_apply] using hxy
    rcases smul_eq_zero.mp hzero with h | h
    · exact absurd h hc
    · exact h

/-- The defect is unchanged by scalar multiplication by a nonzero scalar. -/
lemma defect_smul_eq [FiniteDimensional F V] [FiniteDimensional F W]
    (μ : V →ₗ[F] V →ₗ[F] W) {c : F} (hc : c ≠ 0) :
    Module.finrank F (LinearMap.ker (tensorMulOf (c • μ))) -
        Module.finrank F (Z2Of (c • μ)) =
      Module.finrank F (LinearMap.ker (tensorMulOf μ)) -
        Module.finrank F (Z2Of μ) := by
  rw [defect_eq_vanishingForms_sub_range (c • μ),
    defect_eq_vanishingForms_sub_range μ, vanishingFormsOf_smul_eq μ hc,
    tensorMulOf_smul μ c, range_smul_eq (tensorMulOf μ) hc]

end MunnAII
end Zpd

namespace Zpd
namespace AIIPaper
namespace AII

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

variable {F : Type*} [Field F]

/-- The general zero-product span agrees with the Foundation one on `m2`. -/
lemma Z2Of_m2_eq : MunnAII.Z2Of (μ := m2 (F := F)) = Z2 (μ := m2 (F := F)) := rfl

/-- The general zero-product span agrees with the Foundation one on `m1`. -/
lemma Z2Of_m1_eq : MunnAII.Z2Of (μ := m1 (F := F)) = Z2 (μ := m1 (F := F)) := rfl

/-- The reduced defect of the sandwich map by `e2` is one. -/
theorem defect_sandwich_e2 :
    Module.finrank F (LinearMap.ker (MunnAII.tensorMulOf
        (MunnAII.sandwichBilin (F := F) (e2 : AII F)))) -
      Module.finrank F (MunnAII.Z2Of (MunnAII.sandwichBilin (F := F) (e2 : AII F))) = 1 := by
  rw [sandwichBilin_e2]
  change Module.finrank F (LinearMap.ker (tensorMul (μ := m2 (F := F)))) -
    Module.finrank F (MunnAII.Z2Of (μ := m2 (F := F))) = 1
  rw [Z2Of_m2_eq]
  exact defect_m2

/-- The reduced defect of the sandwich map by `e1` is one. -/
theorem defect_sandwich_e1 :
    Module.finrank F (LinearMap.ker (MunnAII.tensorMulOf
        (MunnAII.sandwichBilin (F := F) (e1 : AII F)))) -
      Module.finrank F (MunnAII.Z2Of (MunnAII.sandwichBilin (F := F) (e1 : AII F))) = 1 := by
  rw [sandwichBilin_e1]
  change Module.finrank F (LinearMap.ker (tensorMul (μ := m1 (F := F)))) -
    Module.finrank F (MunnAII.Z2Of (μ := m1 (F := F))) = 1
  rw [Z2Of_m1_eq]
  exact defect_m1

/-- The reduced defect of `a ↦ a (c e2) b` is one for `c ≠ 0`. -/
theorem defect_sandwich_smul_e2 {c : F} (hc : c ≠ 0) :
    Module.finrank F (LinearMap.ker (MunnAII.tensorMulOf
        (MunnAII.sandwichBilin (F := F) (c • (e2 : AII F))))) -
      Module.finrank F (MunnAII.Z2Of
        (MunnAII.sandwichBilin (F := F) (c • (e2 : AII F)))) = 1 := by
  rw [sandwichBilin_smul,
    MunnAII.defect_smul_eq (F := F) (V := AII F) (W := AII F)
      (μ := MunnAII.sandwichBilin (F := F) (e2 : AII F)) (c := c) hc]
  exact defect_sandwich_e2

/-- The reduced defect of `a ↦ a (c e1) b` is one for `c ≠ 0`. -/
theorem defect_sandwich_smul_e1 {c : F} (hc : c ≠ 0) :
    Module.finrank F (LinearMap.ker (MunnAII.tensorMulOf
        (MunnAII.sandwichBilin (F := F) (c • (e1 : AII F))))) -
      Module.finrank F (MunnAII.Z2Of
        (MunnAII.sandwichBilin (F := F) (c • (e1 : AII F)))) = 1 := by
  rw [sandwichBilin_smul,
    MunnAII.defect_smul_eq (F := F) (V := AII F) (W := AII F)
      (μ := MunnAII.sandwichBilin (F := F) (e1 : AII F)) (c := c) hc]
  exact defect_sandwich_e1

/-- The sandwich map by `α e1 + β e2` with `α β ≠ 0` is zpd. -/
theorem isZPD_sandwich_pComb {α β : F} (hα : α ≠ 0) (hβ : β ≠ 0) :
    IsZPD (MunnAII.sandwichBilin (F := F) (pComb α β)) := by
  obtain ⟨q, hpq, hqp⟩ := pComb_isUnit hα hβ
  exact MunnAII.isZPD_sandwich_of_unit hpq hqp (paper_lem_aii_zpd (F := F))

/-- The zero sandwich map is zpd. -/
theorem isZPD_sandwich_zero : IsZPD (MunnAII.sandwichBilin (F := F) (0 : AII F)) :=
  MunnAII.isZPD_sandwich_zero (F := F) (B := AII F)

end AII
end AIIPaper
end Zpd

/- ===== MunnDecomp.lean ===== -/

open scoped TensorProduct
open LinearMap

namespace Zpd
namespace MunnAII

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

variable {F : Type*} [Field F]
variable {n : ℕ}
variable {B : Type*} [Ring B] [Algebra F B]

/-- Row `i` of a matrix, as a vector in `B^n`. -/
def rowFun {P : Matrix (Fin n) (Fin n) B} (X : MunnAlg F n B P) (i : Fin n) :
    Fin n → B := fun j => X.val i j

/-- Column `l` of a matrix, as a vector in `B^n`. -/
def colFun {P : Matrix (Fin n) (Fin n) B} (Y : MunnAlg F n B P) (l : Fin n) :
    Fin n → B := fun k => Y.val k l

/-- The matrix supported in row `i` with row vector `x`. -/
def rowMat (i : Fin n) (x : Fin n → B) : Matrix (Fin n) (Fin n) B :=
  fun r c => if r = i then x c else 0

/-- The matrix supported in column `l` with column vector `y`. -/
def colMat (l : Fin n) (y : Fin n → B) : Matrix (Fin n) (Fin n) B :=
  fun r c => if c = l then y r else 0

/-- Row vector map `X ↦ row_i X` as a linear map. -/
def rowLin {P : Matrix (Fin n) (Fin n) B} (i : Fin n) :
    MunnAlg F n B P →ₗ[F] (Fin n → B) where
  toFun X := rowFun X i
  map_add' X Y := by
    funext j
    simp only [rowFun, MunnAlg.val_add, Matrix.add_apply, Pi.add_apply]
  map_smul' c X := by
    funext j
    simp only [rowFun, MunnAlg.val_smul, Matrix.smul_apply, Pi.smul_apply, RingHom.id_apply]

/-- Column vector map `Y ↦ col_l Y` as a linear map. -/
def colLin {P : Matrix (Fin n) (Fin n) B} (l : Fin n) :
    MunnAlg F n B P →ₗ[F] (Fin n → B) where
  toFun Y := colFun Y l
  map_add' X Y := by
    funext j
    simp only [colFun, MunnAlg.val_add, Matrix.add_apply, Pi.add_apply]
  map_smul' c X := by
    funext j
    simp only [colFun, MunnAlg.val_smul, Matrix.smul_apply, Pi.smul_apply, RingHom.id_apply]

/-- Matrix with row `i` equal to `x`, viewed in the Munn algebra. -/
def rowMunn {P : Matrix (Fin n) (Fin n) B} (i : Fin n) (x : Fin n → B) :
    MunnAlg F n B P := ⟨rowMat i x⟩

/-- Matrix with column `l` equal to `y`, viewed in the Munn algebra. -/
def colMunn {P : Matrix (Fin n) (Fin n) B} (l : Fin n) (y : Fin n → B) :
    MunnAlg F n B P := ⟨colMat l y⟩

@[simp] lemma rowMunn_val {P} (i : Fin n) (x : Fin n → B) :
    (rowMunn (F := F) (P := P) i x).val = rowMat i x := rfl

@[simp] lemma colMunn_val {P} (l : Fin n) (y : Fin n → B) :
    (colMunn (F := F) (P := P) l y).val = colMat l y := rfl

@[simp] lemma rowFun_rowMunn {P} (i : Fin n) (x : Fin n → B) :
    rowFun (rowMunn (F := F) (P := P) i x) i = x := by
  funext j
  simp only [rowFun, rowMunn_val, rowMat, ite_eq_left rfl, ite_true]

@[simp] lemma colFun_colMunn {P} (l : Fin n) (y : Fin n → B) :
    colFun (colMunn (F := F) (P := P) l y) l = y := by
  funext j
  simp only [colFun, colMunn_val, colMat, ite_eq_left rfl, ite_true]

/-- Row decomposition of a matrix. -/
lemma val_row_decomp {P} (X : MunnAlg F n B P) :
    X.val = ∑ i : Fin n, rowMat i (rowFun X i) := by
  ext r c
  rw [Matrix.sum_apply]
  rw [Finset.sum_eq_single r]
  · simp only [rowMat, ite_eq_left rfl, rowFun, ite_true]
  · intro i _ hi
    simp only [rowMat, ite_eq_right (fun h : r = i => hi h.symm), ite_false]
  · intro h
    exact absurd (Finset.mem_univ r) h

/-- Column decomposition of a matrix. -/
lemma val_col_decomp {P} (Y : MunnAlg F n B P) :
    Y.val = ∑ l : Fin n, colMat l (colFun Y l) := by
  ext r c
  rw [Matrix.sum_apply]
  rw [Finset.sum_eq_single c]
  · simp only [colMat, ite_eq_left rfl, colFun, ite_true]
  · intro l _ hl
    simp only [colMat, ite_eq_right (fun h : c = l => hl h.symm), ite_false]
  · intro h
    exact absurd (Finset.mem_univ c) h

/-- Entry formula for the Munn product: `(X*Y)_{i,l} = F_P(row_i X, col_l Y)`. -/
lemma val_mul_entry {P} (X Y : MunnAlg F n B P) (i l : Fin n) :
    (X * Y).val i l = FSandwich (F := F) P (rowFun X i) (colFun Y l) := by
  rw [MunnAlg.val_mul, FSandwich_apply (F := F)]
  simp only [Matrix.mul_apply, rowFun, colFun, Finset.sum_mul]
  rw [Finset.sum_comm]

end MunnAII
end Zpd

/- ===== MunnForms.lean ===== -/

open scoped TensorProduct
open LinearMap

namespace Zpd
namespace MunnAII

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

variable {F : Type*} [Field F]
variable {n : ℕ}
variable {B : Type*} [Ring B] [Algebra F B]

/-- The underlying-matrix linear map of a Munn algebra element. -/
def valLin (P : Matrix (Fin n) (Fin n) B) :
    MunnAlg F n B P →ₗ[F] Matrix (Fin n) (Fin n) B where
  toFun X := X.val
  map_add' X Y := by simp only [MunnAlg.val_add]
  map_smul' c X := by simp only [MunnAlg.val_smul, RingHom.id_apply]

@[simp] lemma valLin_apply (P : Matrix (Fin n) (Fin n) B) (X : MunnAlg F n B P) :
    valLin P X = X.val := rfl


@[simp] lemma rowFun_add {P} (X Y : MunnAlg F n B P) (i : Fin n) :
    rowFun (X + Y) i = rowFun X i + rowFun Y i := by
  funext j
  simp only [rowFun, MunnAlg.val_add, Matrix.add_apply, Pi.add_apply]

@[simp] lemma rowFun_smul {P} (c : F) (X : MunnAlg F n B P) (i : Fin n) :
    rowFun (c • X) i = c • rowFun X i := by
  funext j
  simp only [rowFun, MunnAlg.val_smul, Matrix.smul_apply, Pi.smul_apply]

@[simp] lemma colFun_add {P} (X Y : MunnAlg F n B P) (l : Fin n) :
    colFun (X + Y) l = colFun X l + colFun Y l := by
  funext j
  simp only [colFun, MunnAlg.val_add, Matrix.add_apply, Pi.add_apply]

@[simp] lemma colFun_smul {P} (c : F) (X : MunnAlg F n B P) (l : Fin n) :
    colFun (c • X) l = c • colFun X l := by
  funext j
  simp only [colFun, MunnAlg.val_smul, Matrix.smul_apply, Pi.smul_apply]

@[simp] lemma rowFun_rowMunn_apply {P} (i i' : Fin n) (x : Fin n → B) :
    rowFun (rowMunn (F := F) (P := P) i x) i' = if i' = i then x else 0 := by
  by_cases h : i' = i
  · subst h
    funext j
    simp only [rowFun, rowMunn_val, rowMat, ite_eq_left rfl, ite_true]
  · rw [if_neg h]
    funext j
    simp only [rowFun, rowMunn_val, rowMat, ite_eq_right (fun hh : i' = i => h hh),
      ite_false, Pi.zero_apply]

@[simp] lemma colFun_colMunn_apply {P} (l l' : Fin n) (y : Fin n → B) :
    colFun (colMunn (F := F) (P := P) l y) l' = if l' = l then y else 0 := by
  by_cases h : l' = l
  · subst h
    funext j
    simp only [colFun, colMunn_val, colMat, ite_eq_left rfl, ite_true]
  · rw [if_neg h]
    funext j
    simp only [colFun, colMunn_val, colMat, ite_eq_right (fun hh : l' = l => h hh),
      ite_false, Pi.zero_apply]

/-- Row decomposition of a Munn algebra element. -/
lemma sum_rowMunn {P} (X : MunnAlg F n B P) :
    (∑ i : Fin n, rowMunn (F := F) (P := P) i (rowFun X i)) = X := by
  apply MunnAlg.ext_val
  change valLin P (∑ i : Fin n, rowMunn (F := F) (P := P) i (rowFun X i)) = valLin P X
  rw [map_sum]
  simp only [valLin_apply, rowMunn_val]
  exact (val_row_decomp X).symm

/-- Column decomposition of a Munn algebra element. -/
lemma sum_colMunn {P} (Y : MunnAlg F n B P) :
    (∑ l : Fin n, colMunn (F := F) (P := P) l (colFun Y l)) = Y := by
  apply MunnAlg.ext_val
  change valLin P (∑ l : Fin n, colMunn (F := F) (P := P) l (colFun Y l)) = valLin P Y
  rw [map_sum]
  simp only [valLin_apply, colMunn_val]
  exact (val_col_decomp Y).symm

@[simp] lemma rowMunn_add {P} (i : Fin n) (x y : Fin n → B) :
    rowMunn (F := F) (P := P) i (x + y) =
      rowMunn (F := F) (P := P) i x + rowMunn (F := F) (P := P) i y := by
  apply MunnAlg.ext_val
  ext r c
  simp only [MunnAlg.val_add, Matrix.add_apply, rowMunn_val, rowMat, Pi.add_apply]
  split_ifs <;> simp only [add_zero, zero_add]

@[simp] lemma rowMunn_smul {P} (c : F) (i : Fin n) (x : Fin n → B) :
    rowMunn (F := F) (P := P) i (c • x) =
      c • rowMunn (F := F) (P := P) i x := by
  apply MunnAlg.ext_val
  ext r j
  simp only [MunnAlg.val_smul, Matrix.smul_apply, rowMunn_val, rowMat, Pi.smul_apply]
  split_ifs <;> simp only [smul_zero]

@[simp] lemma colMunn_add {P} (l : Fin n) (x y : Fin n → B) :
    colMunn (F := F) (P := P) l (x + y) =
      colMunn (F := F) (P := P) l x + colMunn (F := F) (P := P) l y := by
  apply MunnAlg.ext_val
  ext r c
  simp only [MunnAlg.val_add, Matrix.add_apply, colMunn_val, colMat, Pi.add_apply]
  split_ifs <;> simp only [add_zero, zero_add]

@[simp] lemma colMunn_smul {P} (c : F) (l : Fin n) (x : Fin n → B) :
    colMunn (F := F) (P := P) l (c • x) =
      c • colMunn (F := F) (P := P) l x := by
  apply MunnAlg.ext_val
  ext r j
  simp only [MunnAlg.val_smul, Matrix.smul_apply, colMunn_val, colMat, Pi.smul_apply]
  split_ifs <;> simp only [smul_zero]

/-- The block bilinear form `ψ_{i,l}(x,y) = φ(row_i(x), col_l(y))`. -/
def psiOf {P} (φ : BilinF F (MunnAlg F n B P)) (i l : Fin n) :
    BilinF F (Fin n → B) :=
  LinearMap.mk₂ F (fun x y => φ (rowMunn (F := F) i x) (colMunn (F := F) l y))
    (by
      intro x₁ x₂ y
      simp only [rowMunn_add, map_add, LinearMap.add_apply])
    (by
      intro c x y
      simp only [rowMunn_smul, map_smul, LinearMap.smul_apply, RingHom.id_apply])
    (by
      intro x y₁ y₂
      simp only [colMunn_add, map_add, LinearMap.add_apply])
    (by
      intro c x y
      simp only [colMunn_smul, map_smul, LinearMap.smul_apply, RingHom.id_apply])

@[simp] lemma psiOf_apply {P} (φ : BilinF F (MunnAlg F n B P)) (i l : Fin n)
    (x y : Fin n → B) :
    psiOf φ i l x y = φ (rowMunn (F := F) i x) (colMunn (F := F) l y) := rfl

/-- Assemble a bilinear form from an `n × n` family of block forms. -/
def phiOfFamily {P} (ψ : Fin n → Fin n → BilinF F (Fin n → B)) :
    BilinF F (MunnAlg F n B P) :=
  LinearMap.mk₂ F (fun X Y => ∑ i : Fin n, ∑ l : Fin n,
      ψ i l (rowFun X i) (colFun Y l))
    (by
      intro X₁ X₂ Y
      simp only [rowFun_add, map_add, LinearMap.add_apply, Finset.sum_add_distrib])
    (by
      intro c X Y
      simp only [rowFun_smul, map_smul, LinearMap.smul_apply, RingHom.id_apply, smul_eq_mul,
        Finset.mul_sum])
    (by
      intro X Y₁ Y₂
      simp only [colFun_add, map_add, LinearMap.add_apply, Finset.sum_add_distrib])
    (by
      intro c X Y
      simp only [colFun_smul, map_smul, LinearMap.smul_apply, RingHom.id_apply, smul_eq_mul,
        Finset.mul_sum])

@[simp] lemma phiOfFamily_apply {P} (ψ : Fin n → Fin n → BilinF F (Fin n → B))
    (X Y : MunnAlg F n B P) :
    phiOfFamily ψ X Y = ∑ i : Fin n, ∑ l : Fin n,
      ψ i l (rowFun X i) (colFun Y l) := rfl

/-- Left inverse: assembling blocks recovers the block forms. -/
lemma psiOf_phiOfFamily {P} (ψ : Fin n → Fin n → BilinF F (Fin n → B))
    (i l : Fin n) :
    psiOf (phiOfFamily (P := P) ψ) i l = ψ i l := by
  apply LinearMap.ext; intro x
  apply LinearMap.ext; intro y
  simp only [psiOf_apply, phiOfFamily_apply, rowFun_rowMunn_apply, colFun_colMunn_apply]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single l]
    · simp only [ite_eq_left rfl, ite_true]
    · intro l' _ hl'
      simp only [ite_eq_right (fun h : l' = l => hl' h), ite_false]
      rw [map_zero]
    · intro h
      exact absurd (Finset.mem_univ l) h
  · intro i' _ hi'
    apply Finset.sum_eq_zero
    intro l' _
    rw [if_neg (fun h : i' = i => hi' h)]
    simp only [map_zero, LinearMap.zero_apply]
  · intro h
    exact absurd (Finset.mem_univ i) h


/-- Bilinearity over a double finite sum. -/
lemma bilin_sum_sum {V : Type*} [AddCommGroup V] [Module F V]
    (φ : BilinF F V) {ι κ : Type*} [Fintype ι] [Fintype κ]
    (x : ι → V) (y : κ → V) :
    φ (∑ i, x i) (∑ j, y j) = ∑ i, ∑ j, φ (x i) (y j) := by
  have h1 : φ (∑ i, x i) = ∑ i, φ (x i) := by
    simpa only using map_sum φ x Finset.univ
  calc
    φ (∑ i, x i) (∑ j, y j) = (∑ i, φ (x i)) (∑ j, y j) := by rw [h1]
    _ = ∑ i, (φ (x i)) (∑ j, y j) := by rw [LinearMap.sum_apply]
    _ = ∑ i, ∑ j, φ (x i) (y j) := by
      apply Finset.sum_congr rfl
      intro i _
      simpa only using map_sum (φ (x i)) y Finset.univ

/-- Right inverse: decomposing a form recovers the form. -/
lemma phiOfFamily_psiOf {P} (φ : BilinF F (MunnAlg F n B P)) :
    phiOfFamily (P := P) (psiOf φ) = φ := by
  apply LinearMap.ext; intro X
  apply LinearMap.ext; intro Y
  simp only [phiOfFamily_apply, psiOf_apply]
  have hX : X = ∑ i : Fin n, rowMunn (F := F) (P := P) i (rowFun X i) :=
    (sum_rowMunn (P := P) X).symm
  have hY : Y = ∑ l : Fin n, colMunn (F := F) (P := P) l (colFun Y l) :=
    (sum_colMunn (P := P) Y).symm
  calc
    (∑ i : Fin n, ∑ l : Fin n,
        φ (rowMunn (F := F) i (rowFun X i)) (colMunn (F := F) l (colFun Y l)))
        = φ (∑ i : Fin n, rowMunn (F := F) (P := P) i (rowFun X i))
            (∑ l : Fin n, colMunn (F := F) (P := P) l (colFun Y l)) :=
          (bilin_sum_sum φ (fun i : Fin n => rowMunn (F := F) (P := P) i (rowFun X i))
            (fun l : Fin n => colMunn (F := F) (P := P) l (colFun Y l))).symm
    _ = φ X Y := by rw [sum_rowMunn X, sum_colMunn Y]

/-- Linear equivalence between bilinear forms on `M_n(B)` and `n × n` families of
bilinear forms on `B^n`. -/
noncomputable def bilinDecompEquiv (P : Matrix (Fin n) (Fin n) B) :
    BilinF F (MunnAlg F n B P) ≃ₗ[F] (Fin n → Fin n → BilinF F (Fin n → B)) where
  toFun φ := fun i l => psiOf φ i l
  map_add' φ₁ φ₂ := by
    funext i l
    apply LinearMap.ext; intro x
    apply LinearMap.ext; intro y
    simp only [psiOf_apply, Pi.add_apply, LinearMap.add_apply, map_add]
  map_smul' c φ := by
    funext i l
    apply LinearMap.ext; intro x
    apply LinearMap.ext; intro y
    simp only [psiOf_apply, Pi.smul_apply, LinearMap.smul_apply, RingHom.id_apply, map_smul,
      smul_eq_mul]
  invFun ψ := phiOfFamily ψ
  left_inv φ := phiOfFamily_psiOf φ
  right_inv ψ := by
    funext i l
    exact psiOf_phiOfFamily ψ i l

end MunnAII
end Zpd

/- ===== MunnVF.lean ===== -/

open scoped TensorProduct
open LinearMap

namespace Zpd
namespace MunnAII

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false


variable {F : Type*} [Field F]
variable {n : ℕ}
variable {B : Type*} [Ring B] [Algebra F B]

@[simp] lemma FSandwich_zero_left (P : Matrix (Fin n) (Fin n) B) (y : Fin n → B) :
    FSandwich (F := F) P 0 y = 0 := by
  rw [FSandwich_apply]
  apply Finset.sum_eq_zero
  intro j _
  apply Finset.sum_eq_zero
  intro k _
  simp only [Pi.zero_apply, zero_mul]

@[simp] lemma FSandwich_zero_right (P : Matrix (Fin n) (Fin n) B) (x : Fin n → B) :
    FSandwich (F := F) P x 0 = 0 := by
  rw [FSandwich_apply]
  apply Finset.sum_eq_zero
  intro j _
  apply Finset.sum_eq_zero
  intro k _
  simp only [Pi.zero_apply, mul_zero]

/-- A product of a row-supported and column-supported matrix with zero
sandwich value is zero. -/
lemma rowMunn_mul_colMunn_zero {P} (i l : Fin n) (x y : Fin n → B)
    (h : FSandwich (F := F) P x y = 0) :
    rowMunn (F := F) (P := P) i x * colMunn (F := F) (P := P) l y = 0 := by
  apply MunnAlg.ext_val
  ext r c
  change (rowMunn (F := F) (P := P) i x * colMunn (F := F) (P := P) l y).val r c = 0
  rw [val_mul_entry, rowFun_rowMunn_apply, colFun_colMunn_apply]
  by_cases hr : r = i
  · rw [ite_eq_left hr]
    by_cases hc : c = l
    · rw [ite_eq_left hc, h]
    · rw [ite_eq_right hc, FSandwich_zero_right]
  · rw [ite_eq_right hr, FSandwich_zero_left]

/-- A block form belongs to `vanishingFormsOf (FSandwich P)` if it comes from a
vanishing form on the Munn algebra. -/
lemma psiOf_mem_vanishingForms {P : Matrix (Fin n) (Fin n) B}
    (φ : vanishingFormsOf (MunnAlg.mulBilin (F := F) P)) (i l : Fin n) :
    psiOf (F := F) φ.1 i l ∈ vanishingFormsOf (FSandwich (F := F) P) := by
  rw [mem_vanishingFormsOf]
  intro x y hxy
  change φ.1 (rowMunn (F := F) i x) (colMunn (F := F) l y) = 0
  apply φ.2
  exact rowMunn_mul_colMunn_zero i l x y hxy

/-- Assembling a family of block vanishing forms gives a vanishing form on the
Munn algebra. -/
lemma phiOfFamily_mem_vanishingForms {P : Matrix (Fin n) (Fin n) B}
    (ψ : Fin n → Fin n → vanishingFormsOf (FSandwich (F := F) P)) :
    phiOfFamily (P := P) (fun i l => (ψ i l).1) ∈
      vanishingFormsOf (MunnAlg.mulBilin (F := F) P) := by
  rw [mem_vanishingFormsOf]
  intro X Y hXY
  change X * Y = 0 at hXY
  have hval : (X * Y).val = 0 := by
    have := congrArg MunnAlg.val hXY
    simpa only [MunnAlg.val_zero] using this
  rw [phiOfFamily_apply]
  apply Finset.sum_eq_zero
  intro i _
  apply Finset.sum_eq_zero
  intro l _
  have hentry : (X * Y).val i l = 0 := by
    rw [hval]
    rfl
  rw [val_mul_entry] at hentry
  exact (ψ i l).2 (rowFun X i) (colFun Y l) hentry

/-- Linear equivalence decomposing vanishing forms on the Munn algebra into
`n × n` families of vanishing forms for the sandwich map. -/
noncomputable def vanishingFormsDecomp (P : Matrix (Fin n) (Fin n) B) :
    vanishingFormsOf (MunnAlg.mulBilin (F := F) P) ≃ₗ[F]
      (Fin n → Fin n → vanishingFormsOf (FSandwich (F := F) P)) where
  toFun φ i l := ⟨psiOf (F := F) φ.1 i l, psiOf_mem_vanishingForms φ i l⟩
  map_add' φ₁ φ₂ := by
    funext i l
    apply Subtype.ext
    apply LinearMap.ext; intro x
    apply LinearMap.ext; intro y
    simp only [psiOf_apply, Submodule.coe_add, Pi.add_apply, LinearMap.add_apply, map_add]
  map_smul' c φ := by
    funext i l
    apply Subtype.ext
    apply LinearMap.ext; intro x
    apply LinearMap.ext; intro y
    simp only [psiOf_apply, Submodule.coe_smul, Pi.smul_apply, LinearMap.smul_apply,
      RingHom.id_apply, map_smul, smul_eq_mul]
  invFun ψ := ⟨phiOfFamily (P := P) (fun i l => (ψ i l).1),
    phiOfFamily_mem_vanishingForms ψ⟩
  left_inv φ := by
    apply Subtype.ext
    exact phiOfFamily_psiOf (P := P) φ.1
  right_inv ψ := by
    funext i l
    apply Subtype.ext
    exact psiOf_phiOfFamily (P := P) (fun i l => (ψ i l).1) i l

/-- Dimension of the vanishing-form space on `M_n(B)` for `FSandwich P`. -/
theorem finrank_vanishingForms_munn [FiniteDimensional F B]
    (P : Matrix (Fin n) (Fin n) B) :
    Module.finrank F (vanishingFormsOf (MunnAlg.mulBilin (F := F) P)) =
      n * n * Module.finrank F (vanishingFormsOf (FSandwich (F := F) P)) := by
  rw [(vanishingFormsDecomp P).finrank_eq]
  letI hAC : AddCommGroup ↥(vanishingFormsOf (FSandwich (F := F) P)) :=
    @Submodule.addCommGroup F (BilinF F (Fin n → B)) _ _ _
      (vanishingFormsOf (FSandwich (F := F) P))
  letI hMod : Module F ↥(vanishingFormsOf (FSandwich (F := F) P)) :=
    @Submodule.module F (BilinF F (Fin n → B)) _ _ _
      (vanishingFormsOf (FSandwich (F := F) P))
  letI hFree : Module.Free F ↥(vanishingFormsOf (FSandwich (F := F) P)) :=
    @Module.Free.of_divisionRing F ↥(vanishingFormsOf (FSandwich (F := F) P))
      inferInstance hAC hMod
  rw [Module.finrank_pi_fintype]
  simp only [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_id]
  rw [mul_assoc]

end MunnAII
end Zpd

/- ===== MunnRange.lean ===== -/

open scoped TensorProduct
open LinearMap

namespace Zpd
namespace MunnAII

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

variable {F : Type*} [Field F]
variable {n : ℕ}
variable {B : Type*} [Ring B] [Algebra F B]

/-- The range of the linearized sandwich map, a subspace of `B`. -/
noncomputable def rangeSandwich (P : Matrix (Fin n) (Fin n) B) : Submodule F B :=
  LinearMap.range (tensorMulOf (FSandwich (F := F) P))

/-- Entry formula for a product of a row-supported and column-supported matrix. -/
lemma rowMunn_mul_colMunn_entry {P} (i l : Fin n) (x y : Fin n → B) (r c : Fin n) :
    ((rowMunn (F := F) (P := P) i x * colMunn (F := F) (P := P) l y).val) r c =
      if r = i ∧ c = l then FSandwich (F := F) P x y else 0 := by
  rw [val_mul_entry, rowFun_rowMunn_apply, colFun_colMunn_apply]
  by_cases hr : r = i
  · by_cases hc : c = l
    · rw [if_pos (show r = i ∧ c = l from ⟨hr, hc⟩)]
      rw [ite_eq_left hr, ite_eq_left hc]
    · rw [if_neg (show ¬ (r = i ∧ c = l) from fun h => hc h.2)]
      rw [ite_eq_left hr, ite_eq_right hc]
      simp only [FSandwich_zero_right]
  · rw [if_neg (show ¬ (r = i ∧ c = l) from fun h => hr h.1)]
    rw [ite_eq_right hr]
    simp only [FSandwich_zero_left]

/-- A matrix with a single entry `z` at `(i,l)`. -/
def singleMat (z : B) (i l : Fin n) : Matrix (Fin n) (Fin n) B :=
  fun r c => if r = i ∧ c = l then z else 0

/-- The single-entry matrix viewed in the Munn algebra. -/
def singleMunn {P} (z : B) (i l : Fin n) : MunnAlg F n B P := ⟨singleMat z i l⟩

@[simp] lemma singleMunn_val {P} (z : B) (i l : Fin n) :
    (singleMunn (F := F) (P := P) z i l).val = singleMat z i l := rfl

/-- A single-entry matrix is in the range of the Munn multiplication map. -/
lemma singleMunn_mem_range {P} (i l : Fin n) (z : B)
    (hz : z ∈ rangeSandwich (F := F) P) :
    singleMunn (F := F) (P := P) z i l ∈
      LinearMap.range (tensorMulOf (MunnAlg.mulBilin (F := F) P)) := by
  -- Write z as the image of a tensor under the sandwich linearization.
  rcases hz with ⟨t, ht⟩
  -- induction on the tensor `t` produces a preimage in A ⊗ A
  induction t using TensorProduct.induction_on generalizing z with
  | zero =>
      have hz0 : z = 0 := by simpa only [map_zero] using ht.symm
      subst hz0
      refine ⟨0, ?_⟩
      simp only [map_zero]
      apply MunnAlg.ext_val
      ext r c
      simp only [singleMunn_val, singleMat, MunnAlg.val_zero, Matrix.zero_apply]
      split_ifs <;> rfl
  | tmul x y =>
      refine ⟨rowMunn (F := F) (P := P) i x ⊗ₜ[F] colMunn (F := F) (P := P) l y, ?_⟩
      rw [tensorMulOf_tmul]
      apply MunnAlg.ext_val
      ext r c
      change ((rowMunn (F := F) (P := P) i x * colMunn (F := F) (P := P) l y).val) r c =
        (singleMat z i l) r c
      rw [rowMunn_mul_colMunn_entry]
      have hz : z = FSandwich (F := F) P x y := by
        simpa only [map_zero, tensorMulOf_tmul] using ht.symm
      rw [hz]
      simp only [singleMat]
  | add t₁ t₂ h₁ h₂ =>
      -- linearity: split the target tensor value
      have ht' : z = tensorMulOf (FSandwich (F := F) P) t₁ +
          tensorMulOf (FSandwich (F := F) P) t₂ := by
        simpa only [map_add] using ht.symm
      rw [ht']
      have hz₁ := h₁ (tensorMulOf (FSandwich (F := F) P) t₁) rfl
      have hz₂ := h₂ (tensorMulOf (FSandwich (F := F) P) t₂) rfl
      rcases hz₁ with ⟨u₁, hu₁⟩
      rcases hz₂ with ⟨u₂, hu₂⟩
      refine ⟨u₁ + u₂, ?_⟩
      rw [map_add, hu₁, hu₂]
      apply MunnAlg.ext_val
      ext r c
      simp only [MunnAlg.val_add, Matrix.add_apply, singleMunn_val, singleMat]
      split_ifs <;> simp only [add_zero, zero_add]

/-- The submodule of matrices whose entries lie in `rangeSandwich P`. -/
def entryRangeSubmodule (P : Matrix (Fin n) (Fin n) B) :
    Submodule F (MunnAlg F n B P) where
  carrier := {Z | ∀ i l : Fin n, Z.val i l ∈ rangeSandwich (F := F) P}
  zero_mem' := by
    intro i l
    rw [MunnAlg.val_zero]
    exact Submodule.zero_mem _
  add_mem' := by
    intro X Y hX hY i l
    rw [MunnAlg.val_add, Matrix.add_apply]
    exact Submodule.add_mem _ (hX i l) (hY i l)
  smul_mem' := by
    intro c X hX i l
    rw [MunnAlg.val_smul, Matrix.smul_apply]
    exact Submodule.smul_mem _ c (hX i l)

end MunnAII
end Zpd

namespace Zpd
namespace MunnAII

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

variable {F : Type*} [Field F]
variable {n : ℕ}
variable {B : Type*} [Ring B] [Algebra F B]

/-- Matrix decomposition into single-entry matrices. -/
lemma val_eq_sum_singleMat (Z : Matrix (Fin n) (Fin n) B) :
    Z = ∑ i : Fin n, ∑ l : Fin n, singleMat (Z i l) i l := by
  ext r c
  rw [Matrix.sum_apply]
  rw [Finset.sum_eq_single r]
  · rw [Matrix.sum_apply]
    rw [Finset.sum_eq_single c]
    · simp only [singleMat, and_self, ite_true]
    · intro l _ hl
      rw [singleMat, ite_eq_right (fun h : r = r ∧ c = l => hl h.2.symm)]
    · intro h
      exact absurd (Finset.mem_univ c) h
  · intro i _ hi
    rw [Matrix.sum_apply]
    apply Finset.sum_eq_zero
    intro l _
    rw [singleMat, ite_eq_right (fun h : r = i ∧ c = l => hi h.1.symm)]
  · intro h
    exact absurd (Finset.mem_univ r) h

/-- Range of the Munn multiplication map equals matrices with entries in the
sandwich range. -/
theorem range_munn_mulBilin (P : Matrix (Fin n) (Fin n) B) :
    LinearMap.range (tensorMulOf (MunnAlg.mulBilin (F := F) P)) =
      entryRangeSubmodule (F := F) P := by
  apply le_antisymm
  · intro Z hZ
    rcases hZ with ⟨t, rfl⟩
    induction t using TensorProduct.induction_on with
    | zero =>
        intro i l
        simp only [map_zero, MunnAlg.val_zero, Matrix.zero_apply]
        exact Submodule.zero_mem _
    | tmul X Y =>
        intro i l
        change (X * Y).val i l ∈ rangeSandwich (F := F) P
        rw [val_mul_entry]
        exact LinearMap.mem_range.mpr
          ⟨rowFun X i ⊗ₜ[F] colFun Y l, by simp only [tensorMulOf_tmul]⟩
    | add t₁ t₂ h₁ h₂ =>
        intro i l
        rw [map_add, MunnAlg.val_add, Matrix.add_apply]
        exact Submodule.add_mem _ (h₁ i l) (h₂ i l)
  · intro Z hZ
    have hsum : (∑ i : Fin n, ∑ l : Fin n,
        singleMunn (F := F) (P := P) (Z.val i l) i l) = Z := by
      apply MunnAlg.ext_val
      change valLin P (∑ i : Fin n, ∑ l : Fin n,
        singleMunn (F := F) (P := P) (Z.val i l) i l) = valLin P Z
      simp only [map_sum, valLin_apply, singleMunn_val]
      exact (val_eq_sum_singleMat Z.val).symm
    rw [← hsum]
    apply Submodule.sum_mem
    intro i _
    apply Submodule.sum_mem
    intro l _
    exact singleMunn_mem_range i l (Z.val i l) (hZ i l)

/-- Linear equivalence between the range of the Munn product and `n × n`
matrices of entries in the sandwich range. -/
noncomputable def rangeMunnEquiv (P : Matrix (Fin n) (Fin n) B) :
    LinearMap.range (tensorMulOf (MunnAlg.mulBilin (F := F) P)) ≃ₗ[F]
      (Fin n → Fin n → ↥(rangeSandwich (F := F) P)) where
  toFun Z i l := ⟨Z.1.val i l, by
    let X : MunnAlg F n B P := Z.1
    have hX : X ∈ LinearMap.range (tensorMulOf (MunnAlg.mulBilin (F := F) P)) := Z.2
    rw [range_munn_mulBilin (F := F) P] at hX
    exact hX i l⟩
  map_add' Z W := by
    funext i l
    apply Subtype.ext
    simp only [Pi.add_apply, Submodule.coe_add, MunnAlg.val_add, Matrix.add_apply,
]
  map_smul' c Z := by
    funext i l
    apply Subtype.ext
    simp only [Pi.smul_apply, Submodule.coe_smul, MunnAlg.val_smul, Matrix.smul_apply,
      RingHom.id_apply]
  invFun f := ⟨⟨fun i l => (f i l : B)⟩, by
    rw [range_munn_mulBilin (F := F) P]
    intro i l
    exact (f i l).2⟩
  left_inv Z := by
    apply Subtype.ext
    apply MunnAlg.ext_val
    ext i l
    rfl
  right_inv f := by
    funext i l
    apply Subtype.ext
    rfl

/-- Dimension of the range of the Munn multiplication map. -/
theorem finrank_range_munn [FiniteDimensional F B]
    (P : Matrix (Fin n) (Fin n) B) :
    Module.finrank F (LinearMap.range (tensorMulOf (MunnAlg.mulBilin (F := F) P))) =
      n * n * Module.finrank F (rangeSandwich (F := F) P) := by
  rw [(rangeMunnEquiv (F := F) P).finrank_eq]
  letI hAC : AddCommGroup ↥(rangeSandwich (F := F) P) :=
    @Submodule.addCommGroup F B _ _ _ (rangeSandwich (F := F) P)
  letI hMod : Module F ↥(rangeSandwich (F := F) P) :=
    @Submodule.module F B _ _ _ (rangeSandwich (F := F) P)
  letI hFree : Module.Free F ↥(rangeSandwich (F := F) P) :=
    @Module.Free.of_divisionRing F ↥(rangeSandwich (F := F) P) inferInstance hAC hMod
  rw [Module.finrank_pi_fintype]
  simp only [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_id]
  rw [mul_assoc]

end MunnAII
end Zpd

/- ===== MunnPullback.lean ===== -/

open scoped TensorProduct
open LinearMap

namespace Zpd
namespace MunnAII

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

variable {F : Type*} [Field F]
variable {n : ℕ}
variable {B : Type*} [Ring B] [Algebra F B]

/-- Pull back a bilinear map on `B` along the two coordinate projections. -/
def coordPullback (μ : B →ₗ[F] B →ₗ[F] B) (j k : Fin n) :
    (Fin n → B) →ₗ[F] (Fin n → B) →ₗ[F] B :=
  LinearMap.mk₂ F (fun x y => μ (x j) (y k))
    (by intro x₁ x₂ y; simp only [Pi.add_apply, map_add, LinearMap.add_apply])
    (by intro c x y; simp only [Pi.smul_apply, map_smul, LinearMap.smul_apply,
      RingHom.id_apply])
    (by intro x y₁ y₂; simp only [Pi.add_apply, map_add, LinearMap.add_apply])
    (by intro c x y; simp only [Pi.smul_apply, map_smul, LinearMap.smul_apply,
      RingHom.id_apply])

@[simp] lemma coordPullback_apply (μ : B →ₗ[F] B →ₗ[F] B) (j k : Fin n)
    (x y : Fin n → B) :
    coordPullback (F := F) μ j k x y = μ (x j) (y k) := rfl

/-- The sandwich map of a single-entry matrix is the coordinate pullback of
the sandwich map in `B`. -/
lemma FSandwich_singleEntry_eq_coordPullback (p : B) (j k : Fin n) :
    FSandwich (F := F) (singleEntry p j k) =
      coordPullback (F := F) (sandwichBilin (F := F) p) j k := by
  apply LinearMap.ext; intro x
  apply LinearMap.ext; intro y
  simp only [FSandwich_singleEntry, coordPullback_apply, sandwichBilin_apply]

/-- Embed an element of `B` at coordinate `i`. -/
def singleCoord (i : Fin n) : B →ₗ[F] (Fin n → B) :=
  LinearMap.single F (fun _ : Fin n => B) i

@[simp] lemma singleCoord_apply (i : Fin n) (a : B) (i' : Fin n) :
    singleCoord (F := F) i a i' = if i' = i then a else 0 := by
  simp only [singleCoord, LinearMap.single_apply, Pi.single_apply]

@[simp] lemma singleCoord_self (i : Fin n) (a : B) :
    singleCoord (F := F) i a i = a := by
  simp only [singleCoord_apply, ite_eq_left rfl, ite_true]

/-- Pull back a bilinear form on `B^n` along the two coordinate projections. -/
def pullbackForm (j k : Fin n) (φ : BilinF F (Fin n → B)) : BilinF F B :=
  LinearMap.mk₂ F (fun a b => φ (singleCoord (F := F) j a) (singleCoord (F := F) k b))
    (by
      intro a₁ a₂ b
      simp only [map_add, singleCoord_apply, LinearMap.add_apply, Pi.add_apply])
    (by
      intro c a b
      simp only [map_smul, singleCoord_apply, LinearMap.smul_apply, Pi.smul_apply,
        RingHom.id_apply])
    (by
      intro a b₁ b₂
      simp only [map_add, singleCoord_apply, LinearMap.add_apply, Pi.add_apply])
    (by
      intro c a b
      simp only [map_smul, singleCoord_apply, LinearMap.smul_apply, Pi.smul_apply,
        RingHom.id_apply])

@[simp] lemma pullbackForm_apply (j k : Fin n) (φ : BilinF F (Fin n → B)) (a b : B) :
    pullbackForm (F := F) j k φ a b =
      φ (singleCoord (F := F) j a) (singleCoord (F := F) k b) := rfl

/-- Extend a bilinear form on `B` to `B^n` using two coordinates. -/
def extendForm (j k : Fin n) (ψ : BilinF F B) : BilinF F (Fin n → B) :=
  LinearMap.mk₂ F (fun x y => ψ (x j) (y k))
    (by intro x₁ x₂ y; simp only [Pi.add_apply, map_add, LinearMap.add_apply])
    (by intro c x y; simp only [Pi.smul_apply, map_smul, LinearMap.smul_apply,
      RingHom.id_apply])
    (by intro x y₁ y₂; simp only [Pi.add_apply, map_add, LinearMap.add_apply])
    (by intro c x y; simp only [Pi.smul_apply, map_smul, LinearMap.smul_apply,
      RingHom.id_apply])

@[simp] lemma extendForm_apply (j k : Fin n) (ψ : BilinF F B) (x y : Fin n → B) :
    extendForm (F := F) j k ψ x y = ψ (x j) (y k) := rfl

/-- Pulling back then extending recovers a form on `B`. -/
@[simp] lemma pullbackForm_extendForm (j k : Fin n) (ψ : BilinF F B) :
    pullbackForm (F := F) j k (extendForm (F := F) j k ψ) = ψ := by
  apply LinearMap.ext; intro a
  apply LinearMap.ext; intro b
  simp only [pullbackForm_apply, extendForm_apply, singleCoord_self]

/-- A form vanishing on zero pairs pulls back to a form vanishing on zero pairs. -/
lemma pullbackForm_mem_vanishing {μ : B →ₗ[F] B →ₗ[F] B} (j k : Fin n)
    {φ : vanishingFormsOf (coordPullback (F := F) μ j k)} :
    pullbackForm (F := F) j k φ.1 ∈ vanishingFormsOf μ := by
  rw [mem_vanishingFormsOf]
  intro a b hab
  change φ.1 (singleCoord (F := F) j a) (singleCoord (F := F) k b) = 0
  apply φ.2
  simp only [coordPullback_apply, singleCoord_self, hab]

/-- Extending a form vanishing on zero pairs gives a form vanishing on zero
pairs of the coordinate pullback. -/
lemma extendForm_mem_vanishing {μ : B →ₗ[F] B →ₗ[F] B} (j k : Fin n)
    {ψ : vanishingFormsOf μ} :
    extendForm (F := F) j k ψ.1 ∈ vanishingFormsOf (coordPullback (F := F) μ j k) := by
  rw [mem_vanishingFormsOf]
  intro x y hxy
  change ψ.1 (x j) (y k) = 0
  exact ψ.2 (x j) (y k) hxy

/-- A vanishing form equals its extension after pullback. -/
lemma extendForm_pullbackForm {μ : B →ₗ[F] B →ₗ[F] B} (j k : Fin n)
    {φ : vanishingFormsOf (coordPullback (F := F) μ j k)} :
    extendForm (F := F) j k (pullbackForm (F := F) j k φ.1) = φ.1 := by
  apply LinearMap.ext; intro x
  apply LinearMap.ext; intro y
  set sx : Fin n → B := singleCoord (F := F) j (x j)
  set sy : Fin n → B := singleCoord (F := F) k (y k)
  set dx : Fin n → B := x - sx
  set dy : Fin n → B := y - sy
  have hx : x = sx + dx := by
    simp only [dx]; abel
  have hy : y = sy + dy := by
    simp only [dy]; abel
  have hdx : dx j = 0 := by
    simp only [dx, Pi.sub_apply, sx, singleCoord_self, sub_self]
  have hdy : dy k = 0 := by
    simp only [dy, Pi.sub_apply, sy, singleCoord_self, sub_self]
  have vz1 : φ.1 sx dy = 0 := by
    apply φ.2
    simp only [coordPullback_apply, hdy, map_zero, LinearMap.zero_apply]
  have vz2 : φ.1 dx sy = 0 := by
    apply φ.2
    simp only [coordPullback_apply, hdx, map_zero, LinearMap.zero_apply]
  have vz3 : φ.1 dx dy = 0 := by
    apply φ.2
    simp only [coordPullback_apply, hdx, map_zero, LinearMap.zero_apply]
  have hexp : φ.1 x y = φ.1 sx sy + φ.1 sx dy + φ.1 dx sy + φ.1 dx dy := by
    have h1 : φ.1 x y = φ.1 sx y + φ.1 dx y := by
      conv_lhs => rw [hx]
      simp only [map_add, LinearMap.add_apply]
    have h2 : φ.1 sx y = φ.1 sx sy + φ.1 sx dy := by
      conv_lhs => rw [hy]
      simp only [map_add, LinearMap.add_apply]
    have h3 : φ.1 dx y = φ.1 dx sy + φ.1 dx dy := by
      conv_lhs => rw [hy]
      simp only [map_add, LinearMap.add_apply]
    rw [h1, h2, h3]
    abel
  rw [extendForm_apply]
  change φ.1 sx sy = φ.1 x y
  rw [hexp, vz1, vz2, vz3]
  simp only [add_zero]

/-- Linear equivalence between vanishing forms of the coordinate pullback and
vanishing forms on `B`. -/
noncomputable def vanishingFormsPullbackEquiv (μ : B →ₗ[F] B →ₗ[F] B) (j k : Fin n) :
    vanishingFormsOf (coordPullback (F := F) μ j k) ≃ₗ[F] vanishingFormsOf μ where
  toFun φ := ⟨pullbackForm (F := F) j k φ.1, pullbackForm_mem_vanishing j k⟩
  map_add' φ₁ φ₂ := by
    apply Subtype.ext
    apply LinearMap.ext; intro a
    apply LinearMap.ext; intro b
    simp only [pullbackForm_apply, Submodule.coe_add, Pi.add_apply, LinearMap.add_apply,
      map_add]
  map_smul' c φ := by
    apply Subtype.ext
    apply LinearMap.ext; intro a
    apply LinearMap.ext; intro b
    simp only [pullbackForm_apply, Submodule.coe_smul, Pi.smul_apply, LinearMap.smul_apply,
      RingHom.id_apply, map_smul, smul_eq_mul]
  invFun ψ := ⟨extendForm (F := F) j k ψ.1, extendForm_mem_vanishing j k⟩
  left_inv φ := by
    apply Subtype.ext
    exact extendForm_pullbackForm j k
  right_inv ψ := by
    apply Subtype.ext
    exact pullbackForm_extendForm j k ψ.1

/-- The range of the linearization of a coordinate pullback equals the range
for `μ`. -/
theorem range_tensorMul_coordPullback (μ : B →ₗ[F] B →ₗ[F] B) (j k : Fin n) :
    LinearMap.range (tensorMulOf (coordPullback (F := F) μ j k)) =
      LinearMap.range (tensorMulOf μ) := by
  apply le_antisymm
  · intro z hz
    rcases hz with ⟨t, rfl⟩
    induction t using TensorProduct.induction_on with
    | zero => simp only [map_zero]; exact Submodule.zero_mem _
    | tmul x y =>
        rw [tensorMulOf_tmul, coordPullback_apply]
        exact LinearMap.mem_range.mpr ⟨x j ⊗ₜ[F] y k, by simp only [tensorMulOf_tmul]⟩
    | add t₁ t₂ h₁ h₂ =>
        rw [map_add]
        exact Submodule.add_mem _ h₁ h₂
  · intro z hz
    rcases hz with ⟨t, rfl⟩
    induction t using TensorProduct.induction_on with
    | zero => simp only [map_zero]; exact Submodule.zero_mem _
    | tmul a b =>
        refine ⟨singleCoord (F := F) j a ⊗ₜ[F] singleCoord (F := F) k b, ?_⟩
        rw [tensorMulOf_tmul, coordPullback_apply, singleCoord_self, singleCoord_self,
          tensorMulOf_tmul]
    | add t₁ t₂ h₁ h₂ =>
        rw [map_add]
        exact Submodule.add_mem _ h₁ h₂

/-- Dimension of vanishing forms is preserved by coordinate pullback. -/
theorem finrank_vanishingForms_coordPullback (μ : B →ₗ[F] B →ₗ[F] B) (j k : Fin n) :
    Module.finrank F (vanishingFormsOf (coordPullback (F := F) μ j k)) =
      Module.finrank F (vanishingFormsOf μ) :=
  (vanishingFormsPullbackEquiv μ j k).finrank_eq

/-- Dimension of the sandwich range is preserved by coordinate pullback. -/
theorem finrank_range_coordPullback (μ : B →ₗ[F] B →ₗ[F] B) (j k : Fin n) :
    Module.finrank F (LinearMap.range (tensorMulOf (coordPullback (F := F) μ j k))) =
      Module.finrank F (LinearMap.range (tensorMulOf μ)) := by
  rw [range_tensorMul_coordPullback]

end MunnAII
end Zpd

/- ===== MunnSingleZPD.lean ===== -/

open scoped TensorProduct
open LinearMap

namespace Zpd
namespace MunnAII

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

variable {F : Type*} [Field F]
variable {n : ℕ}
variable {B : Type*} [Ring B] [Algebra F B]

/-- Entry linear functional on a Munn algebra matrix. -/
def entryLin (P : Matrix (Fin n) (Fin n) B) (r c : Fin n) :
    MunnAlg F n B P →ₗ[F] B where
  toFun X := X.val r c
  map_add' X Y := by simp only [MunnAlg.val_add, Matrix.add_apply]
  map_smul' a X := by simp only [MunnAlg.val_smul, Matrix.smul_apply, RingHom.id_apply]

@[simp] lemma entryLin_apply (P : Matrix (Fin n) (Fin n) B) (r c : Fin n)
    (X : MunnAlg F n B P) :
    entryLin (F := F) P r c X = X.val r c := rfl

/-- The bilinear form `φ(X,Y)=ψ(X_{r,j}, Y_{k,c})` extracted from a form `ψ` on `B`. -/
def entryBilin (P : Matrix (Fin n) (Fin n) B) (r c j k : Fin n) (ψ : BilinF F B) :
    BilinF F (MunnAlg F n B P) :=
  LinearMap.mk₂ F (fun X Y => ψ (entryLin P r j X) (entryLin P k c Y))
    (by intro X₁ X₂ Y; simp only [map_add, LinearMap.add_apply])
    (by intro a X Y; simp only [map_smul, LinearMap.smul_apply, RingHom.id_apply])
    (by intro X Y₁ Y₂; simp only [map_add, LinearMap.add_apply])
    (by intro a X Y; simp only [map_smul, LinearMap.smul_apply, RingHom.id_apply])

@[simp] lemma entryBilin_apply (P : Matrix (Fin n) (Fin n) B) (r c j k : Fin n)
    (ψ : BilinF F B) (X Y : MunnAlg F n B P) :
    entryBilin (F := F) P r c j k ψ X Y =
      ψ (X.val r j) (Y.val k c) := rfl

/-- A product of two single-entry matrices at matching positions. -/
lemma singleMunn_mul_singleMunn (p : B) (j k : Fin n) (r c : Fin n) (a b : B) :
    singleMunn (F := F) (P := singleEntry p j k) a r j *
      singleMunn (F := F) (P := singleEntry p j k) b k c =
      singleMunn (F := F) (P := singleEntry p j k) (a * p * b) r c := by
  apply MunnAlg.ext_val
  ext r' c'
  change (singleMunn (F := F) (P := singleEntry p j k) a r j *
      singleMunn (F := F) (P := singleEntry p j k) b k c).val r' c' =
    (singleMat (a * p * b) r c) r' c'
  rw [MunnAlg.val_mul_singleEntry (p := p) (j0 := j) (k0 := k) rfl]
  simp only [singleMunn_val, singleMat, and_true, true_and]
  by_cases hr : r' = r
  · rw [ite_eq_left hr]
    by_cases hc : c' = c
    · rw [ite_eq_left hc]
      rw [ite_eq_left (show r' = r ∧ c' = c from ⟨hr, hc⟩)]
    · rw [ite_eq_right hc]
      rw [ite_eq_right (show ¬ (r' = r ∧ c' = c) from fun h => hc h.2)]
      rw [mul_zero]
  · rw [ite_eq_right hr]
    rw [ite_eq_right (show ¬ (r' = r ∧ c' = c) from fun h => hr h.1)]
    simp only [zero_mul]


end MunnAII
end Zpd

namespace Zpd
namespace MunnAII

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

variable {F : Type*} [Field F]
variable {n : ℕ}
variable {B : Type*} [Ring B] [Algebra F B]

/-- Single-entry reduction for zero product determination: if the sandwich map
`a ↦ a p b` is zero product determined, then every single-entry Munn algebra
with entry `p` is zero product determined. -/
theorem isZPDAlgebra_munn_singleEntry {p : B} {j k : Fin n}
    (hfac : IsZPD (sandwichBilin (F := F) p)) :
    IsZPDAlgebra (K := F) (A := MunnAlg F n B (singleEntry p j k)) := by
  intro φ hzero
  let P : Matrix (Fin n) (Fin n) B := singleEntry p j k
  have hφmem : φ ∈ vanishingFormsOf (MunnAlg.mulBilin (F := F) P) := by
    rw [mem_vanishingFormsOf]
    intro X Y hXY
    apply hzero
    change X * Y = 0 at hXY
    exact hXY
  let φsub : vanishingFormsOf (MunnAlg.mulBilin (F := F) P) := ⟨φ, hφmem⟩
  have hblock : ∀ i l : Fin n, ∃ lam : B →ₗ[F] F,
      ∀ x y : Fin n → B,
        psiOf (F := F) φ i l x y = lam (FSandwich (F := F) P x y) := by
    intro i l
    let ψ : BilinF F (Fin n → B) := psiOf (F := F) φ i l
    have hψvan0 : ψ ∈ vanishingFormsOf (FSandwich (F := F) P) :=
      psiOf_mem_vanishingForms φsub i l
    have hψvan : ψ ∈ vanishingFormsOf
        (coordPullback (F := F) (sandwichBilin (F := F) p) j k) := by
      rw [← FSandwich_singleEntry_eq_coordPullback (F := F) p j k]
      exact hψvan0
    let θ : BilinF F B := pullbackForm (F := F) j k ψ
    have hθzero : ∀ a b : B, sandwichBilin (F := F) p a b = 0 → θ a b = 0 := by
      intro a b hab
      have hmem : θ ∈ vanishingFormsOf (sandwichBilin (F := F) p) :=
        pullbackForm_mem_vanishing (μ := sandwichBilin (F := F) p) j k
          (φ := ⟨ψ, hψvan⟩)
      exact (mem_vanishingFormsOf.mp hmem) a b hab
    unfold IsZPD at hfac
    obtain ⟨lam, hlam⟩ := hfac θ hθzero
    refine ⟨lam, ?_⟩
    intro x y
    have hext : extendForm (F := F) j k θ x y = ψ x y := by
      have h := congrArg (fun F' : BilinF F (Fin n → B) => F' x y)
        (extendForm_pullbackForm (μ := sandwichBilin (F := F) p) j k
          (φ := ⟨ψ, hψvan⟩))
      exact h
    calc
      ψ x y = extendForm (F := F) j k θ x y := hext.symm
      _ = θ (x j) (y k) := rfl
      _ = lam (sandwichBilin (F := F) p (x j) (y k)) := hlam (x j) (y k)
      _ = lam (FSandwich (F := F) P x y) := by
            rw [FSandwich_singleEntry_eq_coordPullback, coordPullback_apply]
  choose lam hlam using hblock
  let τ : MunnAlg F n B P →ₗ[F] F :=
    { toFun := fun Z => ∑ i : Fin n, ∑ l : Fin n, lam i l (Z.val i l)
      map_add' := by
        intro X Y
        simp only [MunnAlg.val_add, Matrix.add_apply, map_add, Finset.sum_add_distrib]
      map_smul' := by
        intro c X
        simp only [MunnAlg.val_smul, Matrix.smul_apply, map_smul, RingHom.id_apply,
          smul_eq_mul, Finset.mul_sum] }
  refine ⟨τ, ?_⟩
  intro X Y
  have hdecomp : φ X Y = ∑ i : Fin n, ∑ l : Fin n,
      psiOf (F := F) φ i l (rowFun X i) (colFun Y l) := by
    have h_eq : phiOfFamily (P := P) (psiOf (F := F) φ) = φ :=
      phiOfFamily_psiOf (P := P) φ
    exact (congrArg (fun g : BilinF F (MunnAlg F n B P) => g X Y) h_eq).symm.trans
      (by rw [phiOfFamily_apply])
  rw [hdecomp]
  have hprod : ∀ i l : Fin n,
      psiOf (F := F) φ i l (rowFun X i) (colFun Y l) =
        lam i l ((X * Y).val i l) := by
    intro i l
    rw [hlam i l (rowFun X i) (colFun Y l)]
    congr 1
    rw [val_mul_entry]
  change (∑ i : Fin n, ∑ l : Fin n,
    psiOf (F := F) φ i l (rowFun X i) (colFun Y l)) = τ (X * Y)
  have hτapply : τ (X * Y) = ∑ i : Fin n, ∑ l : Fin n, lam i l ((X * Y).val i l) := rfl
  rw [hτapply]
  simp only [hprod]

/-- A separating bilinear form on `B` yields non-zpd for the single-entry Munn
algebra. -/
theorem not_isZPDAlgebra_munn_singleEntry_of_separating {p : B} {j k : Fin n}
    {ψ : BilinF F B}
    (hvan : ∀ a b : B, a * p * b = 0 → ψ a b = 0)
    (hex : ∃ a0 b0 a1 b1 : B,
      a0 * p * b0 = a1 * p * b1 ∧ ψ a0 b0 ≠ ψ a1 b1) :
    ¬ IsZPDAlgebra (K := F) (A := MunnAlg F n B (singleEntry p j k)) := by
  intro hzpd
  let P : Matrix (Fin n) (Fin n) B := singleEntry p j k
  let φ : BilinF F (MunnAlg F n B P) := entryBilin (F := F) P j k j k ψ
  have hφzero : ∀ X Y : MunnAlg F n B P,
      MunnAlg.mulBilin (F := F) P X Y = 0 → φ X Y = 0 := by
    intro X Y hXY
    change X * Y = 0 at hXY
    have hval : (X * Y).val j k = 0 := by
      rw [hXY]
      rfl
    rw [MunnAlg.val_mul_singleEntry (p := p) (j0 := j) (k0 := k) rfl] at hval
    exact hvan (X.val j j) (Y.val k k) hval
  obtain ⟨τ, hτ⟩ := hzpd φ hφzero
  rcases hex with ⟨a0, b0, a1, b1, hprod, hneq⟩
  let X0 : MunnAlg F n B P := singleMunn (F := F) a0 j j
  let Y0 : MunnAlg F n B P := singleMunn (F := F) b0 k k
  let X1 : MunnAlg F n B P := singleMunn (F := F) a1 j j
  let Y1 : MunnAlg F n B P := singleMunn (F := F) b1 k k
  have hp0 : X0 * Y0 = singleMunn (F := F) (a0 * p * b0) j k :=
    singleMunn_mul_singleMunn p j k j k a0 b0
  have hp1 : X1 * Y1 = singleMunn (F := F) (a1 * p * b1) j k :=
    singleMunn_mul_singleMunn p j k j k a1 b1
  have hsame : X0 * Y0 = X1 * Y1 := by rw [hp0, hp1, hprod]
  have hτeq : φ X0 Y0 = φ X1 Y1 := by
    have h0 := hτ X0 Y0
    have h1 := hτ X1 Y1
    rw [h0, h1]
    congr 1
  have hφ0 : φ X0 Y0 = ψ a0 b0 := by
    simp only [φ, entryBilin_apply, X0, Y0, singleMunn_val, singleMat, and_self, ite_true]
  have hφ1 : φ X1 Y1 = ψ a1 b1 := by
    simp only [φ, entryBilin_apply, X1, Y1, singleMunn_val, singleMat, and_self, ite_true]
  exact hneq (by rw [← hφ0, ← hφ1]; exact hτeq)

end MunnAII
end Zpd

/- ===== MunnFinal.lean ===== -/

open scoped TensorProduct
open LinearMap

namespace Zpd
namespace MunnAII

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

variable {F : Type*} [Field F]
variable {n : ℕ}
variable {B : Type*} [Ring B] [Algebra F B]

/-- The underlying matrix space as a linear equivalence. -/
noncomputable def valEquiv (P : Matrix (Fin n) (Fin n) B) :
    MunnAlg F n B P ≃ₗ[F] Matrix (Fin n) (Fin n) B where
  toFun X := X.val
  map_add' X Y := by simp only [MunnAlg.val_add]
  map_smul' c X := by simp only [MunnAlg.val_smul, RingHom.id_apply]
  invFun M := ⟨M⟩
  left_inv X := by cases X; rfl
  right_inv M := rfl

/-- A finite-dimensional coefficient algebra makes every Munn algebra finite-dimensional. -/
noncomputable instance munnFiniteDimensional [FiniteDimensional F B]
    (P : Matrix (Fin n) (Fin n) B) : FiniteDimensional F (MunnAlg F n B P) :=
  Module.Finite.equiv (valEquiv (F := F) P).symm

/-- Reduced defect of a sandwich matrix: `dim ker F_P - dim Z2(F_P)`. -/
noncomputable def reducedDefect (P : Matrix (Fin n) (Fin n) B) : ℕ :=
  Module.finrank F (LinearMap.ker (tensorMulOf (FSandwich (F := F) P))) -
    Module.finrank F (Z2Of (FSandwich (F := F) P))

/-- Lifted defect of a sandwich matrix: `dim ker μ_A - dim Z2(A)`. -/
noncomputable def liftedDefect (P : Matrix (Fin n) (Fin n) B) : ℕ :=
  Module.finrank F (LinearMap.ker (tensorMulOf (MunnAlg.mulBilin (F := F) P))) -
    Module.finrank F (Z2Of (MunnAlg.mulBilin (F := F) P))

/-- For every finite-dimensional `B`, the lifted defect is `n²` times the
reduced defect. -/
theorem liftedDefect_eq_mul_reducedDefect [FiniteDimensional F B]
    (P : Matrix (Fin n) (Fin n) B) :
    liftedDefect (F := F) P = n * n * reducedDefect (F := F) P := by
  unfold liftedDefect reducedDefect
  rw [defect_eq_vanishingForms_sub_range (MunnAlg.mulBilin (F := F) P)]
  rw [defect_eq_vanishingForms_sub_range (FSandwich (F := F) P)]
  rw [finrank_vanishingForms_munn P, finrank_range_munn P]
  rw [Nat.mul_sub_left_distrib]
  rfl

/-- The reduced defect of a single-entry sandwich matrix equals the defect of
the corresponding sandwich bilinear map on `B`. -/
theorem reducedDefect_singleEntry [FiniteDimensional F B] (p : B) (j k : Fin n) :
    reducedDefect (F := F) (singleEntry p j k) =
      Module.finrank F (LinearMap.ker (tensorMulOf (sandwichBilin (F := F) p))) -
        Module.finrank F (Z2Of (sandwichBilin (F := F) p)) := by
  unfold reducedDefect
  rw [FSandwich_singleEntry_eq_coordPullback (F := F) p j k]
  rw [defect_eq_vanishingForms_sub_range
        (coordPullback (F := F) (sandwichBilin (F := F) p) j k)]
  rw [defect_eq_vanishingForms_sub_range (sandwichBilin (F := F) p)]
  rw [finrank_vanishingForms_coordPullback, finrank_range_coordPullback]

end MunnAII
end Zpd

/- ===== MunnMain.lean ===== -/

open scoped TensorProduct
open LinearMap

open Zpd.MunnAII

namespace Zpd
namespace AIIPaper
namespace AII

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

variable {F : Type*} [Field F]

/-- The bilinear form `(a,b) ↦ a_i b_j` on `A(I,I)`. -/
def coordPairForm (F : Type*) [Field F] (i j : Fin 8) : BilinF F (AII F) :=
  LinearMap.mk₂ F (fun a b : AII F => a.c i * b.c j)
    (by intro a₁ a₂ b; simp only [c_add, Pi.add_apply, add_mul])
    (by
      intro c a b
      simp only [c_smul, Pi.smul_apply, smul_eq_mul]
      ring)
    (by intro a b₁ b₂; simp only [c_add, Pi.add_apply, mul_add])
    (by
      intro c a b
      simp only [c_smul, Pi.smul_apply, smul_eq_mul]
      ring)

@[simp] lemma coordPairForm_apply (i j : Fin 8) (a b : AII F) :
    coordPairForm (F := F) i j a b = a.c i * b.c j := rfl

/-- Coordinated products needed for the witnesses. -/
lemma delta_mul_e2 : (delta : AII F) * (e2 : AII F) = delta := by
  apply ext; funext k
  match k with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [c_mul, mulC, delta_c, e2_c, v8_0, v8_1, v8_2, v8_3, v8_4, v8_5,
        v8_6, v8_7] <;> ring

lemma gamma_mul_e1 : (gamma : AII F) * (e1 : AII F) = gamma := by
  apply ext; funext k
  match k with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [c_mul, mulC, gamma_c, e1_c, v8_0, v8_1, v8_2, v8_3, v8_4, v8_5,
        v8_6, v8_7] <;> ring

/-- Coordinates of `m1` at indices 0 and 6. -/
lemma m1_c0 (a b : AII F) : (m1 a b).c 0 = a.c 0 * b.c 0 := by
  rw [m1_apply_c]; simp only [v8_0]

lemma m1_c6 (a b : AII F) :
    (m1 a b).c 6 = a.c 0 * b.c 6 + a.c 6 * b.c 0 := by
  rw [m1_apply_c]; simp only [v8_6]

/-- The separating form `a_1 b_7` vanishes on zero products of `a ↦ a (c e2) b`. -/
lemma psi_e2_vanishes {c : F} (hc : c ≠ 0) (a b : AII F)
    (h : a * (c • (e2 : AII F)) * b = 0) :
    coordPairForm (F := F) 1 7 a b = 0 := by
  change a.c 1 * b.c 7 = 0
  have hm : a * (c • (e2 : AII F)) * b = c • (a * (e2 : AII F) * b) := by
    rw [mul_smul, smul_mul]
  rw [hm] at h
  have h2 : a * (e2 : AII F) * b = 0 := (smul_eq_zero.mp h).resolve_left hc
  have hm2 : m2 (F := F) a b = 0 := by simpa only [m2_apply] using h2
  rcases (m2_eq_zero_iff a b).mp hm2 with ⟨h1, _, _, _, _, _, h7⟩
  by_cases ha1 : a.c 1 = 0
  · rw [ha1, zero_mul]
  · have hb1 : b.c 1 = 0 := by
      rcases mul_eq_zero.mp h1 with h' | h'
      · exact absurd h' ha1
      · exact h'
    rw [hb1, mul_zero, add_zero] at h7
    exact h7

/-- The separating form `a_0 b_6` vanishes on zero products of `a ↦ a (c e1) b`. -/
lemma psi_e1_vanishes {c : F} (hc : c ≠ 0) (a b : AII F)
    (h : a * (c • (e1 : AII F)) * b = 0) :
    coordPairForm (F := F) 0 6 a b = 0 := by
  change a.c 0 * b.c 6 = 0
  have hm : a * (c • (e1 : AII F)) * b = c • (a * (e1 : AII F) * b) := by
    rw [mul_smul, smul_mul]
  rw [hm] at h
  have h2 : a * (e1 : AII F) * b = 0 := (smul_eq_zero.mp h).resolve_left hc
  have hc0 : (m1 (F := F) a b).c 0 = 0 := by
    rw [m1_apply, h2]; rfl
  have hc6 : (m1 (F := F) a b).c 6 = 0 := by
    rw [m1_apply, h2]; rfl
  rw [m1_c0] at hc0
  rw [m1_c6] at hc6
  by_cases ha0 : a.c 0 = 0
  · rw [ha0, zero_mul]
  · have hb0 : b.c 0 = 0 := by
      rcases mul_eq_zero.mp hc0 with h' | h'
      · exact absurd h' ha0
      · exact h'
    rw [hb0, mul_zero, add_zero] at hc6
    exact hc6

/-- The two witness pairs for the `e2` failure. -/
lemma sep_e2 {c : F} (hc : c ≠ 0) :
    ∃ a0 b0 a1 b1 : AII F,
      a0 * (c • (e2 : AII F)) * b0 = a1 * (c • (e2 : AII F)) * b1 ∧
      coordPairForm (F := F) 1 7 a0 b0 ≠ coordPairForm (F := F) 1 7 a1 b1 := by
  refine ⟨e2, delta, delta, e2, ?_, ?_⟩
  · have h1 : (e2 : AII F) * (c • (e2 : AII F)) * delta = c • (delta : AII F) := by
      simp only [mul_smul, smul_mul, e2_idem, e2_mul_delta]
    have h2 : (delta : AII F) * (c • (e2 : AII F)) * e2 = c • (delta : AII F) := by
      simp only [mul_smul, smul_mul, delta_mul_e2]
    rw [h1, h2]
  · have hv0 : coordPairForm (F := F) 1 7 (e2 : AII F) delta = 1 := by
      simp only [coordPairForm_apply, e2_c, delta_c, v8_1, v8_7]
      norm_num -- explicit-proof-exempt: concrete 8-coordinate computation in A(I,I)
    have hv1 : coordPairForm (F := F) 1 7 (delta : AII F) e2 = 0 := by
      simp only [coordPairForm_apply, e2_c, delta_c, v8_1, v8_7]
      norm_num -- explicit-proof-exempt: concrete 8-coordinate computation in A(I,I)
    rw [hv0, hv1]
    exact one_ne_zero

/-- The two witness pairs for the `e1` failure. -/
lemma sep_e1 {c : F} (hc : c ≠ 0) :
    ∃ a0 b0 a1 b1 : AII F,
      a0 * (c • (e1 : AII F)) * b0 = a1 * (c • (e1 : AII F)) * b1 ∧
      coordPairForm (F := F) 0 6 a0 b0 ≠ coordPairForm (F := F) 0 6 a1 b1 := by
  refine ⟨e1, gamma, gamma, e1, ?_, ?_⟩
  · have h1 : (e1 : AII F) * (c • (e1 : AII F)) * gamma = c • (gamma : AII F) := by
      simp only [mul_smul, smul_mul, e1_idem, e1_mul_gamma]
    have h2 : (gamma : AII F) * (c • (e1 : AII F)) * e1 = c • (gamma : AII F) := by
      simp only [mul_smul, smul_mul, gamma_mul_e1]
    rw [h1, h2]
  · have hv0 : coordPairForm (F := F) 0 6 (e1 : AII F) gamma = 1 := by
      simp only [coordPairForm_apply, e1_c, gamma_c, v8_0, v8_6]
      norm_num -- explicit-proof-exempt: concrete 8-coordinate computation in A(I,I)
    have hv1 : coordPairForm (F := F) 0 6 (gamma : AII F) e1 = 0 := by
      simp only [coordPairForm_apply, e1_c, gamma_c, v8_0, v8_6]
      norm_num -- explicit-proof-exempt: concrete 8-coordinate computation in A(I,I)
    rw [hv0, hv1]
    exact one_ne_zero

end AII
end AIIPaper
end Zpd

namespace Zpd
namespace AIIPaper
namespace AII

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

variable {F : Type*} [Field F]

/-- Theorem `thm:aii-failure`: single-entry Munn algebras over the split-basic
algebra `A(I,I)` fail with reduced defect `1` and lifted defect `n²`, while the
zero and unit-combination pass cases are zero product determined. -/
theorem paper_thm_aii_failure {n : ℕ} (j k : Fin n) :
    (∀ c : F, c ≠ 0 →
      ¬ IsZPDAlgebra (K := F)
          (A := MunnAlg F n (AII F) (singleEntry (c • (e2 : AII F)) j k)) ∧
      MunnAII.reducedDefect (F := F)
          (singleEntry (c • (e2 : AII F)) j k) = 1 ∧
      MunnAII.liftedDefect (F := F)
          (singleEntry (c • (e2 : AII F)) j k) = n * n) ∧
    (∀ c : F, c ≠ 0 →
      ¬ IsZPDAlgebra (K := F)
          (A := MunnAlg F n (AII F) (singleEntry (c • (e1 : AII F)) j k)) ∧
      MunnAII.reducedDefect (F := F)
          (singleEntry (c • (e1 : AII F)) j k) = 1 ∧
      MunnAII.liftedDefect (F := F)
          (singleEntry (c • (e1 : AII F)) j k) = n * n) ∧
    IsZPDAlgebra (K := F)
        (A := MunnAlg F n (AII F) (singleEntry (0 : AII F) j k)) ∧
    (∀ α β : F, α ≠ 0 → β ≠ 0 →
      IsZPDAlgebra (K := F)
        (A := MunnAlg F n (AII F) (singleEntry (pComb α β) j k))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro c hc
    refine ⟨?_, ?_, ?_⟩
    · exact MunnAII.not_isZPDAlgebra_munn_singleEntry_of_separating
        (p := c • (e2 : AII F)) (ψ := coordPairForm F 1 7)
        (fun a b h => psi_e2_vanishes hc a b h) (sep_e2 hc)
    · rw [MunnAII.reducedDefect_singleEntry (F := F) (B := AII F)
        (p := c • (e2 : AII F)) j k]
      exact defect_sandwich_smul_e2 hc
    · have hred : MunnAII.reducedDefect (F := F)
          (singleEntry (c • (e2 : AII F)) j k) = 1 := by
        rw [MunnAII.reducedDefect_singleEntry (F := F) (B := AII F)
          (p := c • (e2 : AII F)) j k]
        exact defect_sandwich_smul_e2 hc
      rw [MunnAII.liftedDefect_eq_mul_reducedDefect (F := F) (B := AII F)
        (P := singleEntry (c • (e2 : AII F)) j k), hred, mul_one]
  · intro c hc
    refine ⟨?_, ?_, ?_⟩
    · exact MunnAII.not_isZPDAlgebra_munn_singleEntry_of_separating
        (p := c • (e1 : AII F)) (ψ := coordPairForm F 0 6)
        (fun a b h => psi_e1_vanishes hc a b h) (sep_e1 hc)
    · rw [MunnAII.reducedDefect_singleEntry (F := F) (B := AII F)
        (p := c • (e1 : AII F)) j k]
      exact defect_sandwich_smul_e1 hc
    · have hred : MunnAII.reducedDefect (F := F)
          (singleEntry (c • (e1 : AII F)) j k) = 1 := by
        rw [MunnAII.reducedDefect_singleEntry (F := F) (B := AII F)
          (p := c • (e1 : AII F)) j k]
        exact defect_sandwich_smul_e1 hc
      rw [MunnAII.liftedDefect_eq_mul_reducedDefect (F := F) (B := AII F)
        (P := singleEntry (c • (e1 : AII F)) j k), hred, mul_one]
  · exact MunnAII.isZPDAlgebra_munn_singleEntry (p := (0 : AII F)) (j := j) (k := k)
      (isZPD_sandwich_zero (F := F))
  · intro α β hα hβ
    exact MunnAII.isZPDAlgebra_munn_singleEntry (p := pComb α β) (j := j) (k := k)
      (isZPD_sandwich_pComb hα hβ)

end AII
end AIIPaper
end Zpd
