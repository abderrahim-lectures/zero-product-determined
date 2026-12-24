import Mathlib

/-!
# Noncommutative Rings Satisfying the Balanced Tensor Identity

Formalization of `papers/zpd-balanced-tensor-ring.tex`.
The module defines the ring `R = (Q/Z) ⊕ (F₂)^2` with multiplication determined by
`e₁ e₂ = 1/2 + Z` and proves the balanced tensor identity, the general
divisible-torsion family, and the structural commutativity theorems.
-/

open scoped TensorProduct
open scoped DirectSum
open AddMonoidHom

set_option linter.unusedSectionVars false

namespace Zpd
namespace BalancedTensorRing

/-! ## General ring tensor-identity notions -/

section RingBasics

variable {R : Type*} [NonUnitalRing R]

/-- The balanced tensor identity `ab ⊗_Z c = a ⊗_Z bc` for a (nonunital) ring. -/
def BalancedTensorIdentity (R : Type*) [NonUnitalRing R] : Prop :=
  ∀ a b c : R, (a * b) ⊗ₜ[ℤ] c = a ⊗ₜ[ℤ] (b * c)

/-- The ℤ-linear multiplication map `R ⊗_Z R → R`. -/
abbrev mulMapRing (R : Type*) [NonUnitalRing R] : R ⊗[ℤ] R →ₗ[ℤ] R :=
  LinearMap.mul' ℤ R

@[simp]
lemma mulMapRing_tmul (x y : R) :
    mulMapRing R (x ⊗ₜ[ℤ] y) = x * y := rfl

/-- The zero-product tensor submodule `Z₂(R) = span_Z {u ⊗ v : uv = 0}`. -/
noncomputable def Z2Ring (R : Type*) [NonUnitalRing R] : Submodule ℤ (R ⊗[ℤ] R) :=
  Submodule.span ℤ {t : R ⊗[ℤ] R | ∃ u v : R, u * v = 0 ∧ t = u ⊗ₜ[ℤ] v}

lemma tmul_mem_Z2Ring {x y : R} (hxy : x * y = 0) :
    x ⊗ₜ[ℤ] y ∈ Z2Ring R :=
  Submodule.subset_span ⟨x, y, hxy, rfl⟩

lemma Z2Ring_le_ker_mulMapRing : Z2Ring R ≤ LinearMap.ker (mulMapRing R) := by
  rw [Z2Ring, Submodule.span_le]
  rintro t ⟨x, y, hxy, rfl⟩
  simp [hxy]

/-- Zero-product balancedness as a ring (over `ℤ`). -/
def IsZeroProductBalancedRing (R : Type*) [NonUnitalRing R] : Prop :=
  ∀ a b c : R, (a * b) ⊗ₜ[ℤ] c - a ⊗ₜ[ℤ] (b * c) ∈ Z2Ring R

/-- Zero-product determinedness as a ring, in the form of Gardella--Thiel:
every zero-product preserving biadditive map factors through the multiplication
map on its image `span_Z A²`. -/
def IsZPDRing (R : Type*) [NonUnitalRing R] : Prop :=
  ∀ (V : Type*) [AddCommGroup V] (φ : R →+ R →+ V),
    (∀ x y : R, x * y = 0 → φ x y = 0) →
    ∃ Φ : (LinearMap.range (mulMapRing R)) →+ V,
      ∀ x y : R, Φ ⟨x * y, ⟨x ⊗ₜ[ℤ] y, rfl⟩⟩ = φ x y

/-- A biadditive map into an abelian group induces an additive map on the
tensor product over `ℤ`. -/
noncomputable def liftBiadd {V : Type*} [AddCommGroup V]
    (φ : R →+ R →+ V) : R ⊗[ℤ] R →+ V :=
  TensorProduct.liftAddHom φ (by
    intro r m n
    change (φ ((r : ℤ) • m)) n = (φ m) ((r : ℤ) • n)
    rw [map_zsmul]
    exact (map_zsmul (φ m) r n).symm)

@[simp]
lemma liftBiadd_tmul {V : Type*} [AddCommGroup V] (φ : R →+ R →+ V) (x y : R) :
    liftBiadd φ (x ⊗ₜ[ℤ] y) = φ x y := rfl

/-- Lemma `lem:bilinear-consequence`: every biadditive map on a ring satisfying
the balanced tensor identity satisfies `φ(ab,c)=φ(a,bc)`. -/
theorem bilinear_consequence (hbal : BalancedTensorIdentity R)
    {V : Type*} [AddCommGroup V] (φ : R →+ R →+ V) (a b c : R) :
    φ (a * b) c = φ a (b * c) := by
  have h := congrArg (liftBiadd φ) (hbal a b c)
  simpa [liftBiadd_tmul] using h

/-- A ring satisfying the balanced tensor identity is zero-product balanced. -/
theorem isZeroProductBalancedRing_of_balanced (hbal : BalancedTensorIdentity R) :
    IsZeroProductBalancedRing R := by
  intro a b c
  have h := hbal a b c
  rw [h, sub_self]
  exact Submodule.zero_mem _

/-- If `ker(m) ⊆ Z₂(R)`, then `R` is zero-product determined as a ring. -/
theorem isZPDRing_of_ker_le_Z2 (hker : LinearMap.ker (mulMapRing R) ≤ Z2Ring R) :
    IsZPDRing R := by
  intro V _ φ hzero
  let Φ₀ : R ⊗[ℤ] R →+ V := liftBiadd φ
  have hZ2 : Z2Ring R ≤ LinearMap.ker (Φ₀.toIntLinearMap) := by
    rw [Z2Ring, Submodule.span_le]
    rintro t ⟨x, y, hxy, rfl⟩
    change (Φ₀.toIntLinearMap) (x ⊗ₜ[ℤ] y) = 0
    change Φ₀ (x ⊗ₜ[ℤ] y) = 0
    rw [liftBiadd_tmul]
    exact hzero x y hxy
  have hkerΦ : LinearMap.ker (mulMapRing R) ≤ LinearMap.ker (Φ₀.toIntLinearMap) :=
    le_trans hker hZ2
  let Φbar : (R ⊗[ℤ] R) ⧸ LinearMap.ker (mulMapRing R) →ₗ[ℤ] V :=
    (LinearMap.ker (mulMapRing R)).liftQ (Φ₀.toIntLinearMap) hkerΦ
  let e := (mulMapRing R).quotKerEquivRange
  let Φ : (LinearMap.range (mulMapRing R)) →+ V :=
    ((Φbar.comp e.symm.toLinearMap).toAddMonoidHom)
  refine ⟨Φ, ?_⟩
  intro x y
  let r : LinearMap.range (mulMapRing R) :=
    ⟨x * y, ⟨x ⊗ₜ[ℤ] y, rfl⟩⟩
  have he_apply : e (Submodule.Quotient.mk (x ⊗ₜ[ℤ] y)) = r := by
    ext
    rfl
  have he : e.symm r = Submodule.Quotient.mk (x ⊗ₜ[ℤ] y) := by
    apply e.injective
    rw [LinearEquiv.apply_symm_apply, he_apply]
  calc
    Φ r = Φbar (e.symm r) := rfl
    _ = Φbar (Submodule.Quotient.mk (x ⊗ₜ[ℤ] y)) := by rw [he]
    _ = Φ₀ (x ⊗ₜ[ℤ] y) := rfl
    _ = φ x y := liftBiadd_tmul φ x y

/-- If `ker(m) = Z₂(R)`, then `R` is zero-product determined as a ring. -/
theorem isZPDRing_of_ker_eq_Z2
    (hker : LinearMap.ker (mulMapRing R) = Z2Ring R) : IsZPDRing R :=
  isZPDRing_of_ker_le_Z2 (le_of_eq hker)

end RingBasics

/-! ## Tensor annihilation: divisible groups against torsion groups -/

section Annihilation

/-- A divisible abelian group tensored with a torsion abelian group vanishes. -/
theorem tmul_eq_zero_of_divisible_of_torsion {A B : Type*}
    [AddCommGroup A] [AddCommGroup B] [IsDivisibleBy A ℕ]
    (hB : ∀ y : B, ∃ n : ℕ, n ≠ 0 ∧ n • y = 0) (x : A) (y : B) :
    x ⊗ₜ[ℤ] y = 0 := by
  obtain ⟨n, hn, hny⟩ := hB y
  obtain ⟨x', hx'⟩ := IsDivisibleBy.exists_div x hn
  have hx'z : (n : ℤ) • x' = x := by
    rw [natCast_zsmul]
    exact hx'
  have hnyz : (n : ℤ) • y = 0 := by
    rw [natCast_zsmul]
    exact hny
  calc
    x ⊗ₜ[ℤ] y = ((n : ℤ) • x') ⊗ₜ[ℤ] y := by rw [hx'z]
    _ = x' ⊗ₜ[ℤ] ((n : ℤ) • y) := TensorProduct.smul_tmul (n : ℤ) x' y
    _ = 0 := by rw [hnyz, TensorProduct.tmul_zero]

theorem tmul_eq_zero_of_torsion_of_divisible {A B : Type*}
    [AddCommGroup A] [AddCommGroup B] [IsDivisibleBy B ℕ]
    (hA : ∀ x : A, ∃ n : ℕ, n ≠ 0 ∧ n • x = 0) (x : A) (y : B) :
    x ⊗ₜ[ℤ] y = 0 := by
  obtain ⟨n, hn, hnx⟩ := hA x
  obtain ⟨y', hy'⟩ := IsDivisibleBy.exists_div y hn
  have hy'z : (n : ℤ) • y' = y := by
    rw [natCast_zsmul]
    exact hy'
  have hnxz : (n : ℤ) • x = 0 := by
    rw [natCast_zsmul]
    exact hnx
  calc
    x ⊗ₜ[ℤ] y = x ⊗ₜ[ℤ] ((n : ℤ) • y') := by rw [hy'z]
    _ = ((n : ℤ) • x) ⊗ₜ[ℤ] y' := (TensorProduct.smul_tmul (n : ℤ) x y').symm
    _ = 0 := by rw [hnxz, TensorProduct.zero_tmul]

/-- `ZMod p` is an abelian group with exponent `p`. -/
lemma zmod_nsmul_self (p : ℕ) (a : ZMod p) : p • a = 0 := by
  rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]

/-- A torsion abelian group embedded in a larger group annihilates it in tensor
over `ℤ`, provided the embedded group is divisible. -/
lemma tensor_annihilation_embedded {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    [IsDivisibleBy A ℕ] (f : A →+ B)
    (hB : ∀ y : B, ∃ n : ℕ, n ≠ 0 ∧ n • y = 0) (x : A) (y : B) :
    f x ⊗ₜ[ℤ] y = 0 ∧ y ⊗ₜ[ℤ] f x = 0 := by
  obtain ⟨n, hn, hny⟩ := hB y
  obtain ⟨x', hx'⟩ := IsDivisibleBy.exists_div x hn
  have hx'z : (n : ℤ) • x' = x := by rw [natCast_zsmul]; exact hx'
  have hx'f : (n : ℤ) • f x' = f x := by
    rw [← map_zsmul, hx'z]
  have hnyz : (n : ℤ) • y = 0 := by rw [natCast_zsmul]; exact hny
  constructor
  · calc
      f x ⊗ₜ[ℤ] y = ((n : ℤ) • f x') ⊗ₜ[ℤ] y := by rw [hx'f]
      _ = f x' ⊗ₜ[ℤ] ((n : ℤ) • y) := TensorProduct.smul_tmul (n : ℤ) (f x') y
      _ = 0 := by rw [hnyz, TensorProduct.tmul_zero]
  · calc
      y ⊗ₜ[ℤ] f x = y ⊗ₜ[ℤ] ((n : ℤ) • f x') := by rw [hx'f]
      _ = ((n : ℤ) • y) ⊗ₜ[ℤ] f x' := (TensorProduct.smul_tmul (n : ℤ) y (f x')).symm
      _ = 0 := by rw [hnyz, TensorProduct.zero_tmul]

end Annihilation

/-! ## The ring `R = (Q/Z) ⊕ (F₂)^2` -/

section RingR

/-- `P = Q/Z`. -/
abbrev P : Type := AddCircle (1 : ℚ)

/-- `τ = 1/2 + Z ∈ Q/Z`. -/
abbrev tau : P := ((1/2 : ℚ) : P)

lemma two_nsmul_tau : (2 : ℕ) • tau = 0 := by
  rw [show tau = ((1/2 : ℚ) : P) from rfl, ← AddCircle.coe_nsmul]
  norm_num -- explicit-proof-exempt: rational scalar arithmetic 2 * (1/2) = 1

lemma tau_ne_zero : tau ≠ 0 := by
  intro h
  have h' : ((1/2 : ℚ) : P) = 0 := h
  rw [AddCircle.coe_eq_zero_iff] at h'
  obtain ⟨n, hn⟩ := h'
  have hq : (n : ℚ) = 1/2 := by simpa using hn
  have h2 : (2 : ℚ) * (n : ℚ) = 1 := by
    rw [hq]; norm_num
  have h2i : (2 : ℤ) * n = 1 := by exact_mod_cast h2
  have h1 := Int.eq_one_or_neg_one_of_mul_eq_one h2i
  rcases h1 with h1 | h1 <;> norm_num at h1

lemma P_divisible : IsDivisibleBy P ℕ where
  exists_div x n hn := by
    obtain ⟨q, rfl⟩ := QuotientAddGroup.mk_surjective x
    refine ⟨(q / (n : ℚ) : ℚ), ?_⟩
    rw [← AddCircle.coe_nsmul]
    congr 1
    rw [nsmul_eq_mul]
    have hnq : (n : ℚ) ≠ 0 := by exact_mod_cast hn
    field_simp -- explicit-proof-exempt: clear the nonzero rational denominator n

lemma P_torsion (x : P) : ∃ n : ℕ, n ≠ 0 ∧ n • x = 0 := by
  obtain ⟨q, rfl⟩ := QuotientAddGroup.mk_surjective x
  refine ⟨q.den, q.den_pos.ne', ?_⟩
  rw [← AddCircle.coe_nsmul]
  have hcalc : ((q.den : ℕ) • q : ℚ) = (q.num : ℚ) := by
    rw [nsmul_eq_mul, mul_comm]
    exact_mod_cast q.mul_den_eq_num
  rw [hcalc]
  change (((q.num : ℚ) : P)) = 0
  rw [AddCircle.coe_eq_zero_iff]
  exact ⟨q.num, by simp⟩

/-- `V = F₂^2`. -/
abbrev V : Type := ZMod 2 × ZMod 2

abbrev e1 : V := (1, 0)
abbrev e2 : V := (0, 1)

lemma zmod_proof {D : Type*} [AddCommGroup D] (p : ℕ) (d : D) (hd : p • d = 0) :
    ((zmultiplesHom D) d) (p : ℤ) = 0 := by
  rw [zmultiplesHom_apply, natCast_zsmul, hd]

/-- The additive hom `ZMod p →+ D` sending `1` to an element `d` killed by `p`. -/
noncomputable def zmodToD {D : Type*} [AddCommGroup D] (p : ℕ) (d : D) (hd : p • d = 0) :
    ZMod p →+ D :=
  (ZMod.lift p ⟨zmultiplesHom D d, zmod_proof p d hd⟩ : ZMod p →+ D)

lemma zmodToD_one {D : Type*} [AddCommGroup D] (p : ℕ) (d : D) (hd : p • d = 0) :
    zmodToD p d hd 1 = d := by
  have h := ZMod.lift_coe p (⟨zmultiplesHom D d, zmod_proof p d hd⟩ :
      { f : ℤ →+ D // f ↑p = 0 }) (1 : ℤ)
  rw [Int.cast_one] at h
  rw [show zmodToD p d hd 1 =
      (ZMod.lift p ⟨zmultiplesHom D d, zmod_proof p d hd⟩ : ZMod p →+ D) 1 from rfl]
  rw [h, zmultiplesHom_apply]
  simp only [one_zsmul]

-- The additive map `ZMod 2 → P` sending `1` to `τ`. -/

noncomputable def z2ToP : ZMod 2 →+ P :=
  zmodToD 2 tau two_nsmul_tau

lemma z2ToP_one : z2ToP 1 = tau := zmodToD_one 2 tau two_nsmul_tau

/-- The multiplication cocycle `β(v,w) = (a d) τ` for `v=(a,b)`, `w=(c,d)`. -/
noncomputable def beta (v w : V) : P := z2ToP (v.1 * w.2)

@[simp]
lemma beta_add_left (v v' w : V) : beta (v + v') w = beta v w + beta v' w := by
  simp only [beta, Prod.fst_add, add_mul, map_add]

@[simp]
lemma beta_add_right (v w w' : V) : beta v (w + w') = beta v w + beta v w' := by
  simp only [beta, Prod.snd_add, mul_add, map_add]

@[simp]
lemma beta_zero_left (w : V) : beta 0 w = 0 := by
  simp [beta]

@[simp]
lemma beta_zero_right (v : V) : beta v 0 = 0 := by
  simp [beta]

lemma beta_e1_e2 : beta e1 e2 = tau := by
  simp [beta, e1, e2, z2ToP_one]

lemma beta_e2_e1 : beta e2 e1 = 0 := by
  simp [beta, e2, e1]

/-- The additive group underlying `R = P ⊕ V`. -/
abbrev R : Type := P × V

/-- The multiplication `(x,v)(y,w) = (β(v,w),0)` on `R = P ⊕ V`. -/
noncomputable def R_mul (x y : R) : R :=
  (beta x.2 y.2, ((0 : ZMod 2), (0 : ZMod 2)))

lemma R_mul_assoc (x y z : R) : R_mul (R_mul x y) z = R_mul x (R_mul y z) := by
  simp only [R_mul]
  change (beta (0 : V) z.2, ((0 : ZMod 2), (0 : ZMod 2))) =
    (beta x.2 (0 : V), ((0 : ZMod 2), (0 : ZMod 2)))
  simp only [beta_zero_left, beta_zero_right]

lemma R_zero_mul (x : R) : R_mul 0 x = 0 := by
  simp only [R_mul]
  change (beta (0 : V) x.2, ((0 : ZMod 2), (0 : ZMod 2))) =
    ((0 : P), ((0 : ZMod 2), (0 : ZMod 2)))
  simp only [beta_zero_left]

lemma R_mul_zero (x : R) : R_mul x 0 = 0 := by
  simp only [R_mul]
  change (beta x.2 (0 : V), ((0 : ZMod 2), (0 : ZMod 2))) =
    ((0 : P), ((0 : ZMod 2), (0 : ZMod 2)))
  simp only [beta_zero_right]

lemma R_left_distrib (x y z : R) : R_mul x (y + z) = R_mul x y + R_mul x z := by
  simp only [R_mul]
  change (beta x.2 (y.2 + z.2), ((0 : ZMod 2), (0 : ZMod 2))) =
    (beta x.2 y.2 + beta x.2 z.2, ((0 : ZMod 2), (0 : ZMod 2)))
  rw [beta_add_right]

lemma R_right_distrib (x y z : R) : R_mul (x + y) z = R_mul x z + R_mul y z := by
  simp only [R_mul]
  change (beta (x.2 + y.2) z.2, ((0 : ZMod 2), (0 : ZMod 2))) =
    (beta x.2 z.2 + beta y.2 z.2, ((0 : ZMod 2), (0 : ZMod 2)))
  rw [beta_add_left]

/-- `R` with multiplication `(x,v)(y,w) = (β(v,w),0)`. -/
noncomputable instance : NonUnitalRing R where
  mul := R_mul
  mul_assoc := R_mul_assoc
  zero_mul := R_zero_mul
  mul_zero := R_mul_zero
  left_distrib := R_left_distrib
  right_distrib := R_right_distrib

@[simp]
lemma R_mul_def (x y : R) :
    x * y = (beta x.2 y.2, ((0 : ZMod 2), (0 : ZMod 2))) := rfl

/-- Embedding of the divisible summand `P` into `R`. -/
def inP (x : P) : R := (x, ((0 : ZMod 2), (0 : ZMod 2)))

/-- Embedding of `V` into `R`. -/
def inV (v : V) : R := ((0 : P), v)

lemma inP_add (x y : P) : inP (x + y) = inP x + inP y := rfl

lemma inV_add (v w : V) : inV (v + w) = inV v + inV w := by
  ext <;> simp [inV]

lemma add_inP_inV (x : P) (v : V) : inP x + inV v = (x, v) := by
  ext <;> simp [inP, inV]

lemma inP_mul_left_zero (x : P) (y : R) : inP x * y = 0 := by
  change (beta (0 : V) y.2, ((0 : ZMod 2), (0 : ZMod 2))) =
    ((0 : P), ((0 : ZMod 2), (0 : ZMod 2)))
  simp only [beta_zero_left]

lemma inP_mul_right_zero (x : P) (y : R) : y * inP x = 0 := by
  change (beta y.2 (0 : V), ((0 : ZMod 2), (0 : ZMod 2))) =
    ((0 : P), ((0 : ZMod 2), (0 : ZMod 2)))
  simp only [beta_zero_right]

lemma V_two_nsmul (v : V) : (2 : ℕ) • v = 0 := by
  apply Prod.ext
  · exact zmod_nsmul_self 2 v.1
  · exact zmod_nsmul_self 2 v.2

lemma R_torsion (y : R) : ∃ n : ℕ, n ≠ 0 ∧ n • y = 0 := by
  obtain ⟨m, hm0, hm⟩ := P_torsion y.1
  refine ⟨m * 2, by positivity, ?_⟩
  apply Prod.ext
  · change (m * 2) • y.1 = 0
    rw [mul_comm, mul_nsmul']
    rw [hm, smul_zero]
  · change (m * 2) • y.2 = 0
    rw [mul_comm, mul_nsmul', V_two_nsmul]

/-- Elements of `P` annihilate `R` in `R ⊗_Z R`. -/
lemma P_tensor_annihilation (x : P) (y : R) :
    inP x ⊗ₜ[ℤ] y = 0 ∧ y ⊗ₜ[ℤ] inP x = 0 := by
  let f : P →+ R :=
    { toFun := inP
      map_zero' := rfl
      map_add' := inP_add }
  exact tensor_annihilation_embedded f R_torsion x y

/-- Lemma `lem:tensor-annihilation` for `R`. -/
theorem lem_tensor_annihilation (x : P) (y : R) :
    inP x ⊗ₜ[ℤ] y = 0 ∧ y ⊗ₜ[ℤ] inP x = 0 :=
  P_tensor_annihilation x y

end RingR


/-! ## Properties of the ring `R` and the noncommutative solution -/

section RingRProps

/-- `e₁ = (0,(1,0)) ∈ R`. -/
def e1R : R := inV e1

/-- `e₂ = (0,(0,1)) ∈ R`. -/
def e2R : R := inV e2

/-- `τ = (1/2+Z,0) ∈ R`. -/
def tauR : R := inP tau

lemma e1R_mul_e2R : e1R * e2R = tauR := by
  simp [e1R, e2R, tauR, inV, inP, R_mul_def, beta_e1_e2]

lemma e2R_mul_e1R : e2R * e1R = 0 := by
  simp [e1R, e2R, inV, R_mul_def, beta_e2_e1]

lemma tauR_ne_zero : tauR ≠ 0 := by
  intro h
  have hfst : tauR.1 = (0 : R).1 := congrArg Prod.fst h
  change tau = 0 at hfst
  exact tau_ne_zero hfst

lemma R_no_unit : ¬ ∃ e : R, ∀ x : R, e * x = x ∧ x * e = x := by
  rintro ⟨e, he⟩
  have h := (he e1R).1
  have hsecond : (e * e1R).2 = 0 := rfl
  rw [h] at hsecond
  have hne : e1R.2 ≠ 0 := by
    intro hzero
    have : (1 : ZMod 2) = 0 := congrArg Prod.fst hzero
    exact one_ne_zero this
  exact hne hsecond

lemma R_mul_assoc_zero_left (a b c : R) : (a * b) * c = 0 := by
  simp only [R_mul_def]
  change (beta (0 : V) c.2, ((0 : ZMod 2), (0 : ZMod 2))) =
    ((0 : P), ((0 : ZMod 2), (0 : ZMod 2)))
  simp only [beta_zero_left]

lemma R_cube_zero (a b c : R) : a * (b * c) = 0 := by
  simp only [R_mul_def]
  change (beta a.2 (0 : V), ((0 : ZMod 2), (0 : ZMod 2))) =
    ((0 : P), ((0 : ZMod 2), (0 : ZMod 2)))
  simp only [beta_zero_right]

lemma R_noncommutative : ∃ a b : R, a * b ≠ b * a := by
  refine ⟨e1R, e2R, ?_⟩
  intro h
  have h' : e1R * e2R = e2R * e1R := h
  rw [e1R_mul_e2R, e2R_mul_e1R] at h'
  exact tauR_ne_zero h'

/-- Proposition `prop:ring-R`: `R` is associative, nonunital, `R³=0`,
`e₁e₂ = τ ≠ 0 = e₂e₁`, and it is noncommutative. -/
theorem prop_ring_R :
    (∀ a b c : R, (a * b) * c = a * (b * c)) ∧
    ((∀ a b c : R, (a * b) * c = 0) ∧ (∀ a b c : R, a * (b * c) = 0)) ∧
    (¬ ∃ e : R, ∀ x : R, e * x = x ∧ x * e = x) ∧
    (e1R * e2R = tauR ∧ tauR ≠ 0 ∧ e2R * e1R = 0) ∧
    (∃ a b : R, a * b ≠ b * a) :=
  ⟨fun a b c => R_mul_assoc a b c,
    ⟨R_mul_assoc_zero_left, R_cube_zero⟩, R_no_unit,
    ⟨e1R_mul_e2R, tauR_ne_zero, e2R_mul_e1R⟩, R_noncommutative⟩

lemma eq_inP_of_snd_zero (x : R) (hx : x.2 = 0) : x = inP x.1 := by
  rcases x with ⟨p, v⟩
  simp only at hx
  subst hx
  rfl

/-- Theorem `thm:noncommutative-solution`: `R` satisfies the balanced tensor
identity, answering Gardella--Thiel Question 6.4 positively. -/
theorem thm_noncommutative_solution : BalancedTensorIdentity R := by
  intro a b c
  have hab : a * b = inP (a * b).1 := eq_inP_of_snd_zero (a * b) rfl
  have hbc : b * c = inP (b * c).1 := eq_inP_of_snd_zero (b * c) rfl
  calc
    (a * b) ⊗ₜ[ℤ] c = inP (a * b).1 ⊗ₜ[ℤ] c :=
      congrArg (fun x : R => x ⊗ₜ[ℤ] c) hab
    _ = 0 := (P_tensor_annihilation (a * b).1 c).1
    _ = a ⊗ₜ[ℤ] inP (b * c).1 := (P_tensor_annihilation (b * c).1 a).2.symm
    _ = a ⊗ₜ[ℤ] (b * c) := congrArg (fun x : R => a ⊗ₜ[ℤ] x) hbc

end RingRProps


/-! ## Quotients of rings satisfying the identity -/

section Quotients

/-- A surjective nonunital ring homomorphism preserves the balanced tensor identity. -/
theorem balanced_of_surjective {R S : Type*} [NonUnitalRing R] [NonUnitalRing S]
    (f : R →ₙ+* S) (hf : Function.Surjective f)
    (hR : BalancedTensorIdentity R) : BalancedTensorIdentity S := by
  intro x y z
  obtain ⟨a, rfl⟩ := hf x
  obtain ⟨b, rfl⟩ := hf y
  obtain ⟨c, rfl⟩ := hf z
  let fZ : R →ₗ[ℤ] S := AddMonoidHom.toIntLinearMap f.toAddMonoidHom
  have h := congrArg (TensorProduct.map fZ fZ) (hR a b c)
  simpa [fZ, TensorProduct.map_tmul] using h

/-- The quotient map `R → R ⧸ c` as a nonunital ring homomorphism. -/
noncomputable def ringConMk {R : Type*} [NonUnitalRing R] (c : RingCon R) :
    R →ₙ+* c.Quotient where
  toFun := Quotient.mk''
  map_zero' := rfl
  map_add' := by intro x y; rfl
  map_mul' := by intro x y; rfl

lemma ringConMk_surjective {R : Type*} [NonUnitalRing R] (c : RingCon R) :
    Function.Surjective (ringConMk c) := Quotient.mk''_surjective

/-- Proposition `prop:quotients`: every quotient of a ring satisfying the
balanced tensor identity satisfies it. -/
theorem prop_quotients {R : Type*} [NonUnitalRing R]
    (hR : BalancedTensorIdentity R) (I : TwoSidedIdeal R) :
    BalancedTensorIdentity I.ringCon.Quotient :=
  balanced_of_surjective (ringConMk I.ringCon)
    (ringConMk_surjective I.ringCon) hR

end Quotients

/-! ## Algebras over a field -/

section FieldAlgebras

/-- The `K`-linear balanced tensor identity for a nonunital `K`-algebra. -/
def BalancedTensorIdentityK (K A : Type*) [Field K] [NonUnitalRing A] [Module K A]
    [SMulCommClass K A A] [IsScalarTower K A A] : Prop :=
  ∀ a b c : A, (a * b) ⊗ₜ[K] c = a ⊗ₜ[K] (b * c)

/-- The square submodule `A² = span_K {ab}` of a nonunital `K`-algebra. -/
noncomputable def squareSubmodule (K A : Type*) [Field K] [NonUnitalRing A] [Module K A]
    [SMulCommClass K A A] [IsScalarTower K A A] : Submodule K A :=
  Submodule.span K (Set.range (fun p : A × A => p.1 * p.2))

lemma mem_squareSubmodule_mul {K A : Type*} [Field K] [NonUnitalRing A] [Module K A]
    [SMulCommClass K A A] [IsScalarTower K A A] (a b : A) :
    a * b ∈ squareSubmodule K A :=
  Submodule.subset_span ⟨(a, b), rfl⟩

lemma bilinear_consequence_field {K A : Type*} [Field K] [NonUnitalRing A] [Module K A]
    [SMulCommClass K A A] [IsScalarTower K A A]
    (hbal : BalancedTensorIdentityK K A) {V : Type*} [AddCommGroup V] [Module K V]
    (φ : A →ₗ[K] A →ₗ[K] V) (a b c : A) :
    φ (a * b) c = φ a (b * c) := by
  let Φ : A ⊗[K] A →ₗ[K] V := TensorProduct.lift φ
  have h := congrArg Φ (hbal a b c)
  simpa [Φ] using h

lemma field_center {K A : Type*} [Field K] [NonUnitalRing A] [Module K A]
    [SMulCommClass K A A] [IsScalarTower K A A]
    (hbal : BalancedTensorIdentityK K A) (a b z : A) :
    (a * b) * z = z * (a * b) := by
  let φ : A →ₗ[K] A →ₗ[K] A := (LinearMap.mul K A).flip
  have h := bilinear_consequence_field hbal φ b z a
  simp only [φ, LinearMap.flip_apply, LinearMap.mul_apply'] at h
  rw [← mul_assoc a b z, mul_assoc z a b] at h
  exact h

lemma field_center_of_mem_square {K A : Type*} [Field K] [NonUnitalRing A] [Module K A]
    [SMulCommClass K A A] [IsScalarTower K A A]
    (hbal : BalancedTensorIdentityK K A) {x : A}
    (hx : x ∈ squareSubmodule K A) (z : A) : x * z = z * x := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
      rcases hx with ⟨⟨a, b⟩, rfl⟩
      exact field_center hbal a b z
  | zero => simp
  | add x y hx hy ihx ihy =>
      rw [add_mul, mul_add, ihx, ihy]
  | smul c x hx ih =>
      have h1 : (c • x) * z = c • (x * z) := by
        simpa using (IsScalarTower.smul_assoc c x z)
      have h2 : z * (c • x) = c • (z * x) := by
        simpa using (SMulCommClass.smul_comm c z x).symm
      rw [h1, h2, ih]

lemma field_algebra_either {K A : Type*} [Field K] [NonUnitalRing A] [Module K A]
    [SMulCommClass K A A] [IsScalarTower K A A]
    (hbal : BalancedTensorIdentityK K A) :
    (∀ a b : A, a * b = 0) ∨ (squareSubmodule K A = ⊤) := by
  by_cases hzero : ∀ a b : A, a * b = 0
  · exact Or.inl hzero
  · right
    by_contra htop
    have hex : ∃ a : A, a ∉ squareSubmodule K A := by
      by_contra h
      apply htop
      apply Submodule.eq_top_iff'.mpr
      intro x
      by_contra hx
      exact h ⟨x, hx⟩
    obtain ⟨a, ha⟩ := hex
    have hkill : ∀ b c : A, b * c = 0 := by
      intro b c
      have hqa : (squareSubmodule K A).mkQ a ≠ 0 := by
        intro h
        apply ha
        have h' : Submodule.Quotient.mk a = (0 : A ⧸ squareSubmodule K A) := by
          simpa [Submodule.mkQ_apply] using h
        exact (Submodule.Quotient.mk_eq_zero (squareSubmodule K A)).mp h'
      let q := (squareSubmodule K A).mkQ
      have hmap := congrArg (TensorProduct.map q (LinearMap.id : A →ₗ[K] A)) (hbal a b c)
      have h0 : q a ⊗ₜ[K] (b * c) = 0 := by
        have hqab : q (a * b) = 0 := by
          simp [q, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
            mem_squareSubmodule_mul]
        simpa [q, TensorProduct.map_tmul, hqab] using hmap.symm
      by_contra hbc
      obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one K hqa
      have hbc' : b * c ≠ 0 := hbc
      obtain ⟨g, hg⟩ := Module.Projective.exists_dual_eq_one K hbc'
      let ηB : (A ⧸ squareSubmodule K A) →ₗ[K] A →ₗ[K] K :=
        LinearMap.mk₂ K (fun v w => f v * g w)
          (by intro v1 v2 w; simp [add_mul])
          (by intro r v w; rw [map_smul, smul_eq_mul]; ring)
          (by intro v w1 w2; simp [mul_add])
          (by intro r v w; rw [map_smul, smul_eq_mul]; ring)
      let η : (A ⧸ squareSubmodule K A) ⊗[K] A →ₗ[K] K := TensorProduct.lift ηB
      have hη0 : η (q a ⊗ₜ[K] (b * c)) = 0 := by rw [h0, map_zero]
      have hη1 : η (q a ⊗ₜ[K] (b * c)) = 1 := by
        simp only [η, ηB, TensorProduct.lift.tmul, LinearMap.mk₂_apply]
        change f ((squareSubmodule K A).mkQ a) * g (b * c) = 1
        rw [hf, hg, one_mul]
      rw [hη1] at hη0
      exact one_ne_zero hη0
    apply hzero
    exact hkill

/-- Theorem `thm:field-algebras`: a nonunital `K`-algebra satisfying the
`K`-linear balanced tensor identity is commutative, and either `A²=0` or
`A=A² ⊆ Z(A)`. -/
theorem thm_field_algebras {K A : Type*} [Field K] [NonUnitalRing A] [Module K A]
    [SMulCommClass K A A] [IsScalarTower K A A]
    (hbal : BalancedTensorIdentityK K A) :
    (∀ a b : A, a * b = b * a) ∧
    ((∀ a b : A, a * b = 0) ∨
      (squareSubmodule K A = ⊤ ∧
        ∀ z ∈ squareSubmodule K A, ∀ x : A, z * x = x * z)) := by
  have heither := field_algebra_either hbal
  constructor
  · intro a b
    rcases heither with hzero | htop
    · rw [hzero a b, hzero b a]
    · have ha : a ∈ squareSubmodule K A := by rw [htop]; trivial
      exact field_center_of_mem_square hbal ha b
  · refine Or.imp id (fun htop => ⟨htop, ?_⟩) heither
    intro z hz x
    exact field_center_of_mem_square hbal hz x

/-- Corollary `cor:field-rings`: a ring satisfying the balanced tensor identity
that is an algebra over a field is commutative. -/
theorem cor_field_rings {K R : Type*} [Field K] [NonUnitalRing R] [Module K R]
    [SMulCommClass K R R] [IsScalarTower K R R]
    (hR : BalancedTensorIdentity R) : ∀ a b : R, a * b = b * a := by
  have hK : BalancedTensorIdentityK K R := by
    intro a b c
    let canon : R ⊗[ℤ] R →ₗ[ℤ] R ⊗[K] R :=
      TensorProduct.mapOfCompatibleSMul (R := K) (A := ℤ) (S := ℤ) (M := R) (N := R)
    have h := congrArg canon (hR a b c)
    simp only [canon, TensorProduct.mapOfCompatibleSMul_tmul] at h ⊢
    exact h
  exact (thm_field_algebras hK).1

end FieldAlgebras


/-! ## The tensor square `R ⊗_Z R` and zero-product determination -/

section RingRTensorSquare

/-- Coordinates identify `V = F₂²` with functions on `Fin 2`. -/
noncomputable def vEquiv : V ≃ₗ[ZMod 2] (Fin 2 → ZMod 2) where
  toFun v := ![v.1, v.2]
  invFun f := (f 0, f 1)
  map_add' := by intro x y; ext i; fin_cases i <;> rfl
  map_smul' := by intro c x; ext i; fin_cases i <;> rfl
  left_inv := by intro x; rfl
  right_inv := by intro f; ext i; fin_cases i <;> rfl

noncomputable def bV : Module.Basis (Fin 2) (ZMod 2) V :=
  (Pi.basisFun (ZMod 2) (Fin 2)).map vEquiv.symm

lemma bV_zero : bV 0 = e1 := by
  rw [show bV 0 = vEquiv.symm (Pi.basisFun (ZMod 2) (Fin 2) 0) from
    Module.Basis.map_apply _ _ _]
  rw [Pi.basisFun_apply]
  change ((Pi.single 0 (1 : ZMod 2) : Fin 2 → ZMod 2) 0,
      (Pi.single 0 (1 : ZMod 2) : Fin 2 → ZMod 2) 1) = (1, 0)
  have h10 : (1 : Fin 2) ≠ 0 := by
    intro h; exact Nat.one_ne_zero (congrArg Fin.val h)
  simp only [Pi.single_eq_same, Pi.single_eq_of_ne h10]

lemma bV_one : bV 1 = e2 := by
  rw [show bV 1 = vEquiv.symm (Pi.basisFun (ZMod 2) (Fin 2) 1) from
    Module.Basis.map_apply _ _ _]
  rw [Pi.basisFun_apply]
  change ((Pi.single 1 (1 : ZMod 2) : Fin 2 → ZMod 2) 0,
      (Pi.single 1 (1 : ZMod 2) : Fin 2 → ZMod 2) 1) = (0, 1)
  have h01 : (0 : Fin 2) ≠ 1 := by
    intro h; exact Nat.zero_ne_one (congrArg Fin.val h)
  simp only [Pi.single_eq_same, Pi.single_eq_of_ne h01]

instance : TensorProduct.CompatibleSMul ℤ (ZMod 2) V V where
  smul_tmul r m n := by
    have hcases : r = 0 ∨ r = 1 := by
      fin_cases r
      · left; rfl
      · right; rfl
    rcases hcases with rfl | rfl
    · rw [zero_smul, zero_smul, TensorProduct.zero_tmul, TensorProduct.tmul_zero]
    · rw [one_smul, one_smul]

noncomputable def eT : V ⊗[ℤ] V ≃ₗ[ℤ] V ⊗[ZMod 2] V :=
  (TensorProduct.equivOfCompatibleSMul (R := ℤ) (A := ZMod 2) (S := ℤ)
    (M := V) (N := V)).symm

lemma eT_tmul (x y : V) : eT (x ⊗ₜ[ℤ] y) = x ⊗ₜ[ZMod 2] y := by
  change (TensorProduct.equivOfCompatibleSMul (R := ℤ) (A := ZMod 2) (S := ℤ)
    (M := V) (N := V)).symm (x ⊗ₜ[ℤ] y) = x ⊗ₜ[ZMod 2] y
  simp [TensorProduct.equivOfCompatibleSMul]

noncomputable def eCoord : V ⊗[ℤ] V ≃ₗ[ℤ] (Fin 2 × Fin 2 → ZMod 2) :=
  eT.trans (((bV.tensorProduct bV).equivFun).restrictScalars ℤ)

lemma eCoord_bV_tmul_bV (i j : Fin 2) :
    eCoord (bV i ⊗ₜ[ℤ] bV j) = Pi.single (i, j) (1 : ZMod 2) := by
  simp only [eCoord, LinearEquiv.trans_apply, LinearEquiv.restrictScalars_apply, eT_tmul]
  rw [Module.Basis.equivFun_apply]
  ext p
  rw [Module.Basis.tensorProduct_repr_tmul_apply]
  rcases p with ⟨p1, p2⟩
  fin_cases i <;> fin_cases j <;> fin_cases p1 <;> fin_cases p2 <;>
    simp [Module.Basis.repr_self_apply, Pi.single_apply]

/-- `V` embedded linearly in `R = P ⊕ V`. -/
abbrev inVLin : V →ₗ[ℤ] R := LinearMap.inr ℤ P V

/-- The projection `R → V`. -/
abbrev sndLin : R →ₗ[ℤ] V := LinearMap.snd ℤ P V

lemma tmul_eq_inV_tmul_inV (r s : R) :
    r ⊗ₜ[ℤ] s = inV r.2 ⊗ₜ[ℤ] inV s.2 := by
  rcases r with ⟨p, v⟩
  rcases s with ⟨q, w⟩
  change (p, v) ⊗ₜ[ℤ] (q, w) = inV v ⊗ₜ[ℤ] inV w
  have hp : inP p + inV v = (p, v) := add_inP_inV p v
  have hq : inP q + inV w = (q, w) := add_inP_inV q w
  rw [← hp, ← hq]
  rw [TensorProduct.add_tmul, TensorProduct.tmul_add, TensorProduct.tmul_add]
  have h1 : inP p ⊗ₜ[ℤ] inP q = 0 := (P_tensor_annihilation p (inP q)).1
  have h2 : inP p ⊗ₜ[ℤ] inV w = 0 := (P_tensor_annihilation p (inV w)).1
  have h3 : inV v ⊗ₜ[ℤ] inP q = 0 := (P_tensor_annihilation q (inV v)).2
  rw [h1, h2, h3]
  simp only [add_zero, zero_add]

/-- `R ⊗_Z R ≃ V ⊗_Z V`, because the `P`-summand annihilates `R` in the tensor square. -/
noncomputable def tensorEquivR : R ⊗[ℤ] R ≃ₗ[ℤ] V ⊗[ℤ] V where
  toFun := TensorProduct.map sndLin sndLin
  invFun := TensorProduct.map inVLin inVLin
  map_add' := by intro x y; simp
  map_smul' := by intro c x; simp
  left_inv x := by
    induction x using TensorProduct.inductionOn with
    | tmul r s =>
        change TensorProduct.map inVLin inVLin
          (TensorProduct.map sndLin sndLin (r ⊗ₜ[ℤ] s)) = r ⊗ₜ[ℤ] s
        rw [TensorProduct.map_tmul, TensorProduct.map_tmul]
        exact (tmul_eq_inV_tmul_inV r s).symm
    | add x y ihx ihy =>
        simp only [map_add, ihx, ihy]
  right_inv x := by
    induction x using TensorProduct.inductionOn with
    | tmul v w =>
        change TensorProduct.map sndLin sndLin
          (TensorProduct.map inVLin inVLin (v ⊗ₜ[ℤ] w)) = v ⊗ₜ[ℤ] w
        rw [TensorProduct.map_tmul, TensorProduct.map_tmul]
        rfl
    | add x y ihx ihy =>
        simp only [map_add, ihx, ihy]

/-- The explicit isomorphism `R ⊗_Z R ≃ (F₂)^4`. -/
noncomputable def eR : R ⊗[ℤ] R ≃ₗ[ℤ] (Fin 2 × Fin 2 → ZMod 2) :=
  tensorEquivR.trans eCoord

lemma tensorEquivR_inV_tmul (v w : V) :
    tensorEquivR (inV v ⊗ₜ[ℤ] inV w) = v ⊗ₜ[ℤ] w := by
  rfl

lemma eR_inV_tmul (v w : V) :
    eR (inV v ⊗ₜ[ℤ] inV w) = eCoord (v ⊗ₜ[ℤ] w) := by
  simp [eR, tensorEquivR_inV_tmul]

/-- The basis element `e_i ∈ R` corresponding to `bV i`. -/
noncomputable def eiR (i : Fin 2) : R := inV (bV i)

lemma eiR_zero : eiR 0 = e1R := by
  simp [eiR, e1R, bV_zero, inV]

lemma eiR_one : eiR 1 = e2R := by
  simp [eiR, e2R, bV_one, inV]

lemma eR_ei_tmul (i j : Fin 2) :
    eR (eiR i ⊗ₜ[ℤ] eiR j) = Pi.single (i, j) (1 : ZMod 2) := by
  simp only [eiR]
  rw [eR_inV_tmul, eCoord_bV_tmul_bV]

lemma e1R_mul_e1R : e1R * e1R = 0 := by
  simp [e1R, inV, R_mul_def, beta]

lemma e2R_mul_e2R : e2R * e2R = 0 := by
  simp [e2R, inV, R_mul_def, beta]

end RingRTensorSquare


/-! ## The general divisible-torsion family `R_{p,D}` -/

section GeneralFamily

/-- The underlying type `R_{p,D} = D ⊕ (F_p)^2`. -/
abbrev RPD (p : ℕ) (D : Type*) [AddCommGroup D] (d : D) (_hd : p • d = 0) : Type _ :=
  D × (ZMod p × ZMod p)

lemma zmod_one_ne_zero (p : ℕ) (hp : Nat.Prime p) : (1 : ZMod p) ≠ 0 := by
  haveI : Fact (1 < p) := ⟨hp.one_lt⟩
  intro h
  have hv := congrArg ZMod.val h
  rw [ZMod.val_one, ZMod.val_zero] at hv
  exact Nat.one_ne_zero hv

noncomputable def RPD_mul (p : ℕ) {D : Type*} [AddCommGroup D] (d : D) (hd : p • d = 0)
    (x y : RPD p D d hd) : RPD p D d hd :=
  (zmodToD p d hd (x.2.1 * y.2.2), ((0 : ZMod p), (0 : ZMod p)))

lemma RPD_mul_assoc (p : ℕ) {D : Type*} [AddCommGroup D] (d : D) (hd : p • d = 0)
    (x y z : RPD p D d hd) :
    RPD_mul p d hd (RPD_mul p d hd x y) z =
      RPD_mul p d hd x (RPD_mul p d hd y z) := by
  simp only [RPD_mul]
  change (zmodToD p d hd ((0 : ZMod p) * z.2.2), ((0 : ZMod p), (0 : ZMod p))) =
    (zmodToD p d hd (x.2.1 * (0 : ZMod p)), ((0 : ZMod p), (0 : ZMod p)))
  simp only [zero_mul, mul_zero]

lemma RPD_zero_mul (p : ℕ) {D : Type*} [AddCommGroup D] (d : D) (hd : p • d = 0)
    (x : RPD p D d hd) : RPD_mul p d hd 0 x = 0 := by
  simp only [RPD_mul]
  change (zmodToD p d hd ((0 : ZMod p) * x.2.2), ((0 : ZMod p), (0 : ZMod p))) =
    ((0 : D), ((0 : ZMod p), (0 : ZMod p)))
  simp only [zero_mul, map_zero]

lemma RPD_mul_zero (p : ℕ) {D : Type*} [AddCommGroup D] (d : D) (hd : p • d = 0)
    (x : RPD p D d hd) : RPD_mul p d hd x 0 = 0 := by
  simp only [RPD_mul]
  change (zmodToD p d hd (x.2.1 * (0 : ZMod p)), ((0 : ZMod p), (0 : ZMod p))) =
    ((0 : D), ((0 : ZMod p), (0 : ZMod p)))
  simp only [mul_zero, map_zero]

lemma RPD_left_distrib (p : ℕ) {D : Type*} [AddCommGroup D] (d : D) (hd : p • d = 0)
    (x y z : RPD p D d hd) :
    RPD_mul p d hd x (y + z) = RPD_mul p d hd x y + RPD_mul p d hd x z := by
  apply Prod.ext
  · change zmodToD p d hd (x.2.1 * (y.2.2 + z.2.2)) =
      zmodToD p d hd (x.2.1 * y.2.2) + zmodToD p d hd (x.2.1 * z.2.2)
    rw [mul_add, map_add]
  · simp [RPD_mul]

lemma RPD_right_distrib (p : ℕ) {D : Type*} [AddCommGroup D] (d : D) (hd : p • d = 0)
    (x y z : RPD p D d hd) :
    RPD_mul p d hd (x + y) z = RPD_mul p d hd x z + RPD_mul p d hd y z := by
  apply Prod.ext
  · change zmodToD p d hd ((x.2.1 + y.2.1) * z.2.2) =
      zmodToD p d hd (x.2.1 * z.2.2) + zmodToD p d hd (y.2.1 * z.2.2)
    rw [add_mul, map_add]
  · simp [RPD_mul]

noncomputable instance RPD.instNonUnitalRing (p : ℕ) {D : Type*} [AddCommGroup D]
    (d : D) (hd : p • d = 0) : NonUnitalRing (RPD p D d hd) where
  mul := RPD_mul p d hd
  mul_assoc := RPD_mul_assoc p d hd
  zero_mul := RPD_zero_mul p d hd
  mul_zero := RPD_mul_zero p d hd
  left_distrib := RPD_left_distrib p d hd
  right_distrib := RPD_right_distrib p d hd

@[simp]
lemma RPD_mul_def (p : ℕ) {D : Type*} [AddCommGroup D] (d : D) (hd : p • d = 0)
    (x y : RPD p D d hd) :
    x * y = (zmodToD p d hd (x.2.1 * y.2.2), ((0 : ZMod p), (0 : ZMod p))) := rfl

def RPD.e1 (p : ℕ) {D : Type*} [AddCommGroup D] (d : D) (hd : p • d = 0) :
    RPD p D d hd :=
  (0, ((1 : ZMod p), 0))

def RPD.e2 (p : ℕ) {D : Type*} [AddCommGroup D] (d : D) (hd : p • d = 0) :
    RPD p D d hd :=
  (0, ((0 : ZMod p), 1))

lemma RPD_e1_mul_e2 (p : ℕ) {D : Type*} [AddCommGroup D] (d : D) (hd : p • d = 0) :
    RPD.e1 p d hd * RPD.e2 p d hd = (d, ((0 : ZMod p), (0 : ZMod p))) := by
  rw [RPD_mul_def]
  change (zmodToD p d hd (1 * 1), ((0 : ZMod p), (0 : ZMod p))) =
    (d, ((0 : ZMod p), (0 : ZMod p)))
  rw [mul_one, zmodToD_one]

lemma RPD_e2_mul_e1 (p : ℕ) {D : Type*} [AddCommGroup D] (d : D) (hd : p • d = 0) :
    RPD.e2 p d hd * RPD.e1 p d hd = 0 := by
  rw [RPD_mul_def]
  change (zmodToD p d hd (0 * 0), ((0 : ZMod p), (0 : ZMod p))) =
    ((0 : D), ((0 : ZMod p), (0 : ZMod p)))
  simp only [mul_zero, map_zero]

lemma RPD_no_identity (p : ℕ) (hp : Nat.Prime p) {D : Type*} [AddCommGroup D]
    (d : D) (hd : p • d = 0) :
    ¬ ∃ u : RPD p D d hd, ∀ x, u * x = x ∧ x * u = x := by
  rintro ⟨u, hu⟩
  have h := (hu (RPD.e1 p d hd)).1
  have h2 := congrArg (fun z : RPD p D d hd => z.2.1) h
  rw [RPD_mul_def] at h2
  change (0 : ZMod p) = 1 at h2
  exact zmod_one_ne_zero p hp h2.symm

lemma RPD_noncommutative (p : ℕ) (hp : Nat.Prime p) {D : Type*} [AddCommGroup D]
    (d : D) (hd : p • d = 0) (hdne : d ≠ 0) :
    ∃ x y : RPD p D d hd, x * y ≠ y * x := by
  refine ⟨RPD.e1 p d hd, RPD.e2 p d hd, ?_⟩
  rw [RPD_e1_mul_e2, RPD_e2_mul_e1]
  intro h
  exact hdne (congrArg Prod.fst h)

lemma RPD_mul_mul_eq_zero (p : ℕ) {D : Type*} [AddCommGroup D] (d : D) (hd : p • d = 0)
    (x y z : RPD p D d hd) : (x * y) * z = 0 := by
  rw [RPD_mul_def]
  change (zmodToD p d hd ((0 : ZMod p) * z.2.2), ((0 : ZMod p), (0 : ZMod p))) =
    ((0 : D), ((0 : ZMod p), (0 : ZMod p)))
  simp only [zero_mul, map_zero]

lemma RPD_mul_mul_right_eq_zero (p : ℕ) {D : Type*} [AddCommGroup D] (d : D) (hd : p • d = 0)
    (x y z : RPD p D d hd) : x * (y * z) = 0 := by
  rw [RPD_mul_def]
  change (zmodToD p d hd (x.2.1 * (0 : ZMod p)), ((0 : ZMod p), (0 : ZMod p))) =
    ((0 : D), ((0 : ZMod p), (0 : ZMod p)))
  simp only [mul_zero, map_zero]

lemma RPD_torsion (p : ℕ) (hp : Nat.Prime p) {D : Type*} [AddCommGroup D]
    (htor : ∀ x : D, ∃ n : ℕ, p ^ n • x = 0)
    (d : D) (hd : p • d = 0) (y : RPD p D d hd) :
    ∃ n : ℕ, n ≠ 0 ∧ n • y = 0 := by
  obtain ⟨k, hk⟩ := htor y.1
  refine ⟨p ^ (k + 1), pow_ne_zero _ hp.ne_zero, ?_⟩
  apply Prod.ext
  · change p ^ (k + 1) • y.1 = 0
    rw [pow_succ, mul_comm (p ^ k) p, mul_nsmul', hk, smul_zero]
  · change p ^ (k + 1) • y.2 = 0
    rw [pow_succ, mul_nsmul']
    have hv : p • y.2 = 0 := by
      apply Prod.ext
      · change p • y.2.1 = 0
        rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
      · change p • y.2.2 = 0
        rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
    rw [hv, smul_zero]

/-- Proposition `prop:general-family` of the paper. -/
theorem prop_general_family (p : ℕ) (hp : Nat.Prime p) {D : Type*} [AddCommGroup D]
    (hdiv : IsDivisibleBy D ℕ)
    (htor : ∀ x : D, ∃ n : ℕ, p ^ n • x = 0)
    (d : D) (hd : p • d = 0) (hdne : d ≠ 0) :
    (∀ x y z : RPD p D d hd, (x * y) * z = x * (y * z)) ∧
      (∀ x y z : RPD p D d hd, x * (y + z) = x * y + x * z) ∧
      (∀ x y z : RPD p D d hd, (x + y) * z = x * z + y * z) ∧
      (¬ ∃ u : RPD p D d hd, ∀ x, u * x = x ∧ x * u = x) ∧
      (∃ x y : RPD p D d hd, x * y ≠ y * x) ∧
      (RPD.e1 p d hd * RPD.e2 p d hd = (d, ((0 : ZMod p), (0 : ZMod p))) ∧
        RPD.e2 p d hd * RPD.e1 p d hd = 0) ∧
      (RPD.e1 p d hd * RPD.e2 p d hd ≠ 0) ∧
      (∀ x y z : RPD p D d hd, (x * y) * z = 0 ∧ x * (y * z) = 0) ∧
      (∀ a b c : RPD p D d hd, (a * b) ⊗ₜ[ℤ] c = a ⊗ₜ[ℤ] (b * c)) := by
  let f : D →+ RPD p D d hd :=
    { toFun := fun x => (x, ((0 : ZMod p), (0 : ZMod p)))
      map_zero' := rfl
      map_add' := by intro x y; apply Prod.ext <;> simp }
  have hann : ∀ (x : D) (y : RPD p D d hd),
      f x ⊗ₜ[ℤ] y = 0 ∧ y ⊗ₜ[ℤ] f x = 0 :=
    fun x y => tensor_annihilation_embedded f (RPD_torsion p hp htor d hd) x y
  refine ⟨fun x y z => mul_assoc x y z, fun x y z => left_distrib x y z,
    fun x y z => right_distrib x y z, RPD_no_identity p hp d hd,
    RPD_noncommutative p hp d hd hdne, ⟨RPD_e1_mul_e2 p d hd, RPD_e2_mul_e1 p d hd⟩,
    ?_, fun x y z => ⟨RPD_mul_mul_eq_zero p d hd x y z,
      RPD_mul_mul_right_eq_zero p d hd x y z⟩, ?_⟩
  · rw [RPD_e1_mul_e2 p d hd]
    intro h
    exact hdne (congrArg Prod.fst h)
  · intro a b c
    have hab : a * b = f (a * b).1 := by
      apply Prod.ext
      · rfl
      · exact RPD_mul_def p d hd a b ▸ rfl
    have hbc : b * c = f (b * c).1 := by
      apply Prod.ext
      · rfl
      · exact RPD_mul_def p d hd b c ▸ rfl
    calc
      (a * b) ⊗ₜ[ℤ] c = f (a * b).1 ⊗ₜ[ℤ] c := congrArg (fun x => x ⊗ₜ[ℤ] c) hab
      _ = 0 := (hann (a * b).1 c).1
      _ = a ⊗ₜ[ℤ] f (b * c).1 := (hann (b * c).1 a).2.symm
      _ = a ⊗ₜ[ℤ] (b * c) := congrArg (fun x => a ⊗ₜ[ℤ] x) hbc

end GeneralFamily


/-! ## Torsion-free rings -/

section TorsionFree

/-- The rational base change `ℚ ⊗[ℤ] R` of a nonunital ring `R`. -/
abbrev ratTensor (R : Type*) [NonUnitalRing R] : Type _ :=
  TensorProduct ℤ ℚ R

/-- The canonical map `R → ℚ ⊗[ℤ] R`, `r ↦ 1 ⊗ r`. -/
abbrev ratTensorIota (R : Type*) [NonUnitalRing R] : R →ₗ[ℤ] ratTensor R :=
  TensorProduct.mk ℤ ℚ R (1 : ℚ)

/-- The canonical map `R → ℚ ⊗[ℤ] R` is multiplicative. -/
lemma ratTensor_iota_mul {R : Type*} [NonUnitalRing R] (r s : R) :
    ratTensorIota R (r * s) = ratTensorIota R r * ratTensorIota R s := by
  change (1 : ℚ) ⊗ₜ[ℤ] (r * s) =
    ((1 : ℚ) ⊗ₜ[ℤ] r) * ((1 : ℚ) ⊗ₜ[ℤ] s)
  rw [Algebra.TensorProduct.tmul_mul_tmul]
  simp only [one_mul]

/-- If `R` satisfies the `ℤ`-balanced tensor identity, then its rational base
change `ℚ ⊗[ℤ] R` satisfies the `ℚ`-balanced tensor identity. -/
lemma ratTensor_balanced {R : Type*} [NonUnitalRing R]
    (h : ∀ a b c : R, (a * b) ⊗ₜ[ℤ] c = a ⊗ₜ[ℤ] (b * c)) :
    ∀ A B C : ratTensor R,
      (A * B) ⊗ₜ[ℚ] C = A ⊗ₜ[ℚ] (B * C) := by
  haveI hld : LeftDistribClass (ratTensor R) :=
    (inferInstance : NonUnitalNonAssocSemiring (ratTensor R)).toDistrib.toLeftDistribClass
  haveI hrd : RightDistribClass (ratTensor R) :=
    (inferInstance : NonUnitalNonAssocSemiring (ratTensor R)).toDistrib.toRightDistribClass
  let ι : R →ₗ[ℤ] ratTensor R := ratTensorIota R
  have iota_mul : ∀ r s : R, ι (r * s) = ι r * ι s := by
    intro r s
    exact ratTensor_iota_mul r s
  let ιQ : R →ₛₗ[(Int.castRingHom ℚ)] ratTensor R :=
    { toFun := fun r => (1 : ℚ) ⊗ₜ[ℤ] r
      map_add' := by
        intro x y
        exact (TensorProduct.mk ℤ ℚ R (1 : ℚ)).map_add x y
      map_smul' := by
        intro z r
        change (1 : ℚ) ⊗ₜ[ℤ] (z • r) =
          (Int.castRingHom ℚ z) • ((1 : ℚ) ⊗ₜ[ℤ] r)
        rw [TensorProduct.tmul_smul (R := ℤ) (R' := ℤ) z (1 : ℚ) r]
        rfl }
  have hι : ∀ a b c : R,
      (ι a * ι b) ⊗ₜ[ℚ] ι c = ι a ⊗ₜ[ℚ] (ι b * ι c) := by
    intro a b c
    have hmap :=
      congrArg (TensorProduct.map (σ₁₂ := Int.castRingHom ℚ) ιQ ιQ) (h a b c)
    rw [TensorProduct.map_tmul, TensorProduct.map_tmul] at hmap
    change ιQ (a * b) ⊗ₜ[ℚ] ιQ c = ιQ a ⊗ₜ[ℚ] ιQ (b * c) at hmap
    change (ι a * ι b) ⊗ₜ[ℚ] ι c = ι a ⊗ₜ[ℚ] (ι b * ι c)
    rw [← iota_mul a b, ← iota_mul b c]
    exact hmap
  have pure_eq : ∀ (q : ℚ) (r : R),
      (q ⊗ₜ[ℤ] r : ratTensor R) = q • ι r := by
    intro q r
    change q ⊗ₜ[ℤ] r = q • ((1 : ℚ) ⊗ₜ[ℤ] r)
    rw [TensorProduct.smul_tmul' (R := ℤ) (R' := ℚ) q (1 : ℚ) r,
      smul_eq_mul, mul_one]
  have tsmul_left : ∀ (q : ℚ) (X Y : ratTensor R),
      (q • X) ⊗ₜ[ℚ] Y = q • (X ⊗ₜ[ℚ] Y) := by
    intro q X Y
    exact (TensorProduct.smul_tmul' (R := ℚ) (R' := ℚ) q X Y).symm
  have tsmul_right : ∀ (q : ℚ) (X Y : ratTensor R),
      X ⊗ₜ[ℚ] (q • Y) = q • (X ⊗ₜ[ℚ] Y) := by
    intro q X Y
    exact TensorProduct.tmul_smul (R := ℚ) (R' := ℚ) q X Y
  have hpure : ∀ (q p r : ℚ) (a b c : R),
      ((q • ι a * (p • ι b)) ⊗ₜ[ℚ] (r • ι c)) =
        (q • ι a) ⊗ₜ[ℚ] ((p • ι b) * (r • ι c)) := by
    intro q p r a b c
    have hL : (q • ι a * (p • ι b)) = (p * q) • (ι a * ι b) := by
      rw [mul_smul_comm p (q • ι a) (ι b),
        smul_mul_assoc q (ι a) (ι b), smul_smul]
    have hR : (p • ι b) * (r • ι c) = (r * p) • (ι b * ι c) := by
      rw [mul_smul_comm r (p • ι b) (ι c),
        smul_mul_assoc p (ι b) (ι c), smul_smul]
    have hleft :
        ((q • ι a * (p • ι b)) ⊗ₜ[ℚ] (r • ι c)) =
          ((p * q) * r) • (ι a ⊗ₜ[ℚ] (ι b * ι c)) := by
      rw [hL]
      calc
        ((p * q) • (ι a * ι b)) ⊗ₜ[ℚ] (r • ι c)
            = (p * q) • ((ι a * ι b) ⊗ₜ[ℚ] (r • ι c)) :=
              tsmul_left (p * q) (ι a * ι b) (r • ι c)
        _ = (p * q) • (r • ((ι a * ι b) ⊗ₜ[ℚ] ι c)) := by
              rw [tsmul_right r (ι a * ι b) (ι c)]
        _ = ((p * q) * r) • ((ι a * ι b) ⊗ₜ[ℚ] ι c) := by
              rw [smul_smul]
        _ = ((p * q) * r) • (ι a ⊗ₜ[ℚ] (ι b * ι c)) := by
              rw [hι a b c]
    have hright :
        ((q • ι a) ⊗ₜ[ℚ] ((p • ι b) * (r • ι c))) =
          ((r * p) * q) • (ι a ⊗ₜ[ℚ] (ι b * ι c)) := by
      rw [hR]
      calc
        (q • ι a) ⊗ₜ[ℚ] ((r * p) • (ι b * ι c))
            = (r * p) • ((q • ι a) ⊗ₜ[ℚ] (ι b * ι c)) :=
              tsmul_right (r * p) (q • ι a) (ι b * ι c)
        _ = (r * p) • (q • (ι a ⊗ₜ[ℚ] (ι b * ι c))) := by
              rw [tsmul_left q (ι a) (ι b * ι c)]
        _ = ((r * p) * q) • (ι a ⊗ₜ[ℚ] (ι b * ι c)) := by
              rw [smul_smul]
    have hcoeff : (p * q) * r = (r * p) * q := by ring
    rw [hleft, hright, hcoeff]
  have hA : ∀ (a : R), ∀ B C : ratTensor R,
      (ι a * B) ⊗ₜ[ℚ] C = ι a ⊗ₜ[ℚ] (B * C) := by
    intro a B
    induction B using TensorProduct.inductionOn with
    | tmul p b =>
        intro C
        rw [pure_eq p b]
        induction C using TensorProduct.inductionOn with
        | tmul r c =>
            rw [pure_eq r c]
            simpa only [one_smul] using hpure (1 : ℚ) p r a b c
        | add C₁ C₂ ih₁ ih₂ =>
            rw [TensorProduct.tmul_add, mul_add, TensorProduct.tmul_add, ih₁, ih₂]
    | add B₁ B₂ ih₁ ih₂ =>
        intro C
        rw [mul_add, TensorProduct.add_tmul, add_mul,
          TensorProduct.tmul_add, ih₁ C, ih₂ C]
  intro A
  induction A using TensorProduct.inductionOn with
  | tmul q a =>
      intro B C
      rw [pure_eq q a]
      rw [smul_mul_assoc q (ι a) B, tsmul_left q (ι a * B) C,
        tsmul_left q (ι a) (B * C), hA a B C]
  | add A₁ A₂ ih₁ ih₂ =>
      intro B C
      rw [add_mul, TensorProduct.add_tmul, TensorProduct.add_tmul,
        ih₁ B C, ih₂ B C]

/-! ## Injectivity of `r ↦ 1 ⊗[ℤ] r` for torsion-free groups -/

/-- For a torsion-free ring `R`, the canonical map `R → ℚ ⊗[ℤ] R`,
`r ↦ 1 ⊗ r`, is injective. -/
lemma ratTensor_iota_injective {R : Type*} [NonUnitalRing R]
    [Module.IsTorsionFree ℤ R] :
    Function.Injective (fun r : R => (1 : ℚ) ⊗ₜ[ℤ] r) := by
  let S : Submonoid ℤ := nonZeroDivisors ℤ
  letI : Module ℤ (LocalizedModule S R) :=
    OreLocalization.instModuleOfIsScalarTower (R₀ := ℤ) (R := ℤ) (X := R)
  haveI hloc : IsLocalizedModule S (LocalizedModule.mkLinearMap S R) :=
    inferInstance
  letI : Module ℚ (LocalizedModule S R) :=
    LocalizedModule.moduleOfIsLocalization (R := ℤ) (S := S) (M := R) (T := ℚ)
  have hf_inj : Function.Injective (LocalizedModule.mkLinearMap S R) := by
    rw [IsLocalizedModule.injective_iff_isRegular
      (S := S) (f := LocalizedModule.mkLinearMap S R)]
    intro c
    change IsSMulRegular R (c : ℤ)
    apply Module.IsTorsionFree.isSMulRegular
    exact isRegular_iff_ne_zero.mpr
      (mem_nonZeroDivisors_iff_ne_zero.mp c.property)
  have hbase : IsBaseChange ℚ (LocalizedModule.mkLinearMap S R) :=
    IsLocalizedModule.isBaseChange S ℚ (LocalizedModule.mkLinearMap S R)
  intro r s hrs
  have h := congrArg hbase.equiv hrs
  rw [hbase.equiv_tmul, hbase.equiv_tmul] at h
  change (1 : ℚ) • LocalizedModule.mkLinearMap S R r =
    (1 : ℚ) • LocalizedModule.mkLinearMap S R s at h
  rw [one_smul, one_smul] at h
  exact hf_inj h

/-- `IsAddTorsionFree` is equivalent to the `ℤ`-module torsion-free class. -/
lemma moduleIsTorsionFree_int_of_isAddTorsionFree {R : Type*} [AddCommGroup R]
    [IsAddTorsionFree R] : Module.IsTorsionFree ℤ R := by
  apply Module.IsTorsionFree.of_smul_eq_zero
  intro z m hzm
  by_cases hz : z = 0
  · exact Or.inl hz
  · right
    by_contra hm
    exact hz ((IsAddTorsionFree.zsmul_eq_zero_iff_left (n := z) hm).mp hzm)

/-! ## Theorem `thm:torsion-free` -/

/-- Theorem `thm:torsion-free`: every torsion-free nonunital ring satisfying
`a * b ⊗[ℤ] c = a ⊗[ℤ] (b * c)` for all `a b c` is commutative. -/
theorem thm_torsion_free
    {R : Type*} [NonUnitalRing R] [Module.IsTorsionFree ℤ R]
    (h : ∀ a b c : R, (a * b) ⊗ₜ[ℤ] c = a ⊗ₜ[ℤ] (b * c)) :
    ∀ a b : R, a * b = b * a := by
  have hQ : ∀ A B C : ratTensor R,
      (A * B) ⊗ₜ[ℚ] C = A ⊗ₜ[ℚ] (B * C) :=
    ratTensor_balanced h
  have hQK : BalancedTensorIdentityK ℚ (ratTensor R) := fun A B C => hQ A B C
  have hcommQ : ∀ A B : ratTensor R, A * B = B * A :=
    (thm_field_algebras (K := ℚ) (A := ratTensor R) hQK).1
  have hinj : Function.Injective (ratTensorIota R) :=
    ratTensor_iota_injective
  intro a b
  apply hinj
  rw [ratTensor_iota_mul a b, ratTensor_iota_mul b a]
  exact hcommQ (ratTensorIota R a) (ratTensorIota R b)

/-- Statement of Theorem `thm:torsion-free` using Mathlib's additive
torsion-free class `IsAddTorsionFree`. -/
theorem thm_torsion_free_isAddTorsionFree
    {R : Type*} [NonUnitalRing R] [IsAddTorsionFree R]
    (h : ∀ a b c : R, (a * b) ⊗ₜ[ℤ] c = a ⊗ₜ[ℤ] (b * c)) :
    ∀ a b : R, a * b = b * a := by
  haveI : Module.IsTorsionFree ℤ R :=
    moduleIsTorsionFree_int_of_isAddTorsionFree
  exact thm_torsion_free h


end TorsionFree


/-! ## Kernel of multiplication and zero-product determinedness of `R` -/

section RingRZPD

noncomputable def muCoord : (Fin 2 × Fin 2 → ZMod 2) →ₗ[ℤ] R :=
  (mulMapRing R).comp eR.symm.toLinearMap

lemma eR_symm_single00 : eR.symm (Pi.single (0,0) (1 : ZMod 2)) = eiR 0 ⊗ₜ[ℤ] eiR 0 := by
  rw [← eR_ei_tmul 0 0, LinearEquiv.symm_apply_apply]
lemma eR_symm_single01 : eR.symm (Pi.single (0,1) (1 : ZMod 2)) = eiR 0 ⊗ₜ[ℤ] eiR 1 := by
  rw [← eR_ei_tmul 0 1, LinearEquiv.symm_apply_apply]
lemma eR_symm_single10 : eR.symm (Pi.single (1,0) (1 : ZMod 2)) = eiR 1 ⊗ₜ[ℤ] eiR 0 := by
  rw [← eR_ei_tmul 1 0, LinearEquiv.symm_apply_apply]
lemma eR_symm_single11 : eR.symm (Pi.single (1,1) (1 : ZMod 2)) = eiR 1 ⊗ₜ[ℤ] eiR 1 := by
  rw [← eR_ei_tmul 1 1, LinearEquiv.symm_apply_apply]

lemma muCoord_single (p : Fin 2 × Fin 2) :
    muCoord (Pi.single p (1 : ZMod 2)) = if p = (0,1) then tauR else 0 := by
  rcases p with ⟨i, j⟩
  fin_cases i <;> fin_cases j <;>
    simp [muCoord, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      eR_symm_single00, eR_symm_single01, eR_symm_single10, eR_symm_single11,
      mulMapRing_tmul, eiR_zero, eiR_one, e1R_mul_e1R, e1R_mul_e2R, e2R_mul_e1R,
      e2R_mul_e2R, e1R, e2R, e1, e2, inV, tauR, inP, beta, z2ToP_one]

lemma tauR_addOrderOf : addOrderOf tauR = 2 := by
  rw [addOrderOf_eq_iff (by norm_num : 0 < 2)]
  constructor
  · change (2 : ℕ) • tauR = 0
    apply Prod.ext
    · change (2 : ℕ) • tau = 0
      exact two_nsmul_tau
    · rfl
  · intro m hm hpos hne
    have hmle : m ≤ 1 := Nat.lt_succ_iff.mp hm
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hmle with rfl | rfl
    · exact (Nat.lt_irrefl 0 hpos).elim
    · exact tauR_ne_zero (by simpa using hne)

lemma coords_decomp (c : Fin 2 × Fin 2 → ZMod 2) :
    c = ∑ p : Fin 2 × Fin 2, (c p).val • (Pi.single p (1 : ZMod 2)) := by
  ext q
  rw [Finset.sum_apply, Finset.sum_eq_single q]
  · change c q = (c q).val • ((Pi.single q (1 : ZMod 2) : Fin 2 × Fin 2 → ZMod 2) q)
    rw [Pi.single_eq_same, nsmul_eq_mul, mul_one]
    exact (ZMod.natCast_zmod_val (c q)).symm
  · intro p _ hneq
    have hqp : q ≠ p := fun h => hneq h.symm
    simp [Pi.single_eq_of_ne hqp]
  · intro h
    exact (h (Finset.mem_univ q)).elim

lemma nsmul_tauR_eq_zero_iff (n : ℕ) : n • tauR = 0 ↔ (n : ZMod 2) = 0 := by
  rw [← addOrderOf_dvd_iff_nsmul_eq_zero]
  rw [show addOrderOf tauR = 2 from tauR_addOrderOf]
  rw [ZMod.natCast_eq_zero_iff_even, even_iff_two_dvd]

lemma muCoord_apply (c : Fin 2 × Fin 2 → ZMod 2) :
    muCoord c = (c (0,1)).val • tauR := by
  conv_lhs => rw [coords_decomp c]
  rw [map_sum]
  simp only [map_nsmul]
  rw [Finset.sum_eq_single (0, 1)]
  · simp [muCoord_single]
  · intro p _ hp
    simp [muCoord_single, hp]
  · intro h; exact (h (Finset.mem_univ (0, 1))).elim

lemma muCoord_eq_zero_iff (c : Fin 2 × Fin 2 → ZMod 2) :
    muCoord c = 0 ↔ c (0,1) = 0 := by
  rw [muCoord_apply]
  rw [nsmul_tauR_eq_zero_iff, ZMod.natCast_zmod_val]

lemma mem_ker_mu_iff_coord (x : R ⊗[ℤ] R) :
    x ∈ LinearMap.ker (mulMapRing R) ↔ eR x (0,1) = 0 := by
  have hx : mulMapRing R x = muCoord (eR x) := by
    simp [muCoord, LinearEquiv.symm_apply_apply]
  rw [LinearMap.mem_ker, hx]
  exact muCoord_eq_zero_iff (eR x)

def coordSpan : Submodule ℤ (Fin 2 × Fin 2 → ZMod 2) :=
  Submodule.span ℤ ({Pi.single (0,0) (1 : ZMod 2), Pi.single (1,0) (1 : ZMod 2),
    Pi.single (1,1) (1 : ZMod 2)} : Set (Fin 2 × Fin 2 → ZMod 2))

lemma coord_mem_coordSpan (c : Fin 2 × Fin 2 → ZMod 2) (h : c (0,1) = 0) :
    c ∈ coordSpan := by
  rw [coords_decomp c]
  apply Submodule.sum_mem
  intro p hp
  by_cases h01 : p = (0,1)
  · subst h01
    rw [h]
    simp only [ZMod.val_zero, zero_nsmul, Submodule.zero_mem]
  · have hp_eq : p = (0,0) ∨ p = (1,0) ∨ p = (1,1) := by
      rcases p with ⟨i, j⟩
      fin_cases i <;> fin_cases j <;> simp_all
    rcases hp_eq with rfl | rfl | rfl
    · exact nsmul_mem (Submodule.subset_span (by simp [coordSpan])) _
    · exact nsmul_mem (Submodule.subset_span (by simp [coordSpan])) _
    · exact nsmul_mem (Submodule.subset_span (by simp [coordSpan])) _

noncomputable def kerSpanR : Submodule ℤ (R ⊗[ℤ] R) :=
  Submodule.span ℤ ({e1R ⊗ₜ[ℤ] e1R, e2R ⊗ₜ[ℤ] e1R, e2R ⊗ₜ[ℤ] e2R} : Set (R ⊗[ℤ] R))

lemma kerSpanR_le_ker_mu : kerSpanR ≤ LinearMap.ker (mulMapRing R) := by
  apply Submodule.span_le.mpr
  rintro x (rfl | rfl | rfl)
  · change mulMapRing R (e1R ⊗ₜ[ℤ] e1R) = 0
    rw [mulMapRing_tmul, e1R_mul_e1R]
  · change mulMapRing R (e2R ⊗ₜ[ℤ] e1R) = 0
    rw [mulMapRing_tmul, e2R_mul_e1R]
  · change mulMapRing R (e2R ⊗ₜ[ℤ] e2R) = 0
    rw [mulMapRing_tmul, e2R_mul_e2R]

lemma eR_symm_mem_kerSpanR {c : Fin 2 × Fin 2 → ZMod 2} (hc : c ∈ coordSpan) :
    eR.symm c ∈ kerSpanR := by
  induction hc using Submodule.span_induction with
  | mem x hx =>
      rcases hx with rfl | rfl | rfl
      · rw [eR_symm_single00, eiR_zero]
        exact Submodule.subset_span (by simp)
      · rw [eR_symm_single10, eiR_zero, eiR_one]
        exact Submodule.subset_span (by simp)
      · rw [eR_symm_single11, eiR_one]
        exact Submodule.subset_span (by simp)
  | zero => simpa using kerSpanR.zero_mem
  | add x y hx hy ihx ihy =>
      rw [map_add]
      exact kerSpanR.add_mem ihx ihy
  | smul r x hx ih =>
      rw [map_smul]
      exact kerSpanR.smul_mem r ih

/-- The kernel of the multiplication map is spanned by
`e₁⊗e₁`, `e₂⊗e₁`, `e₂⊗e₂`. -/
theorem ker_mu_eq_span : LinearMap.ker (mulMapRing R) = kerSpanR := by
  apply le_antisymm _ kerSpanR_le_ker_mu
  intro x hx
  have hc : eR x ∈ coordSpan :=
    coord_mem_coordSpan (eR x) ((mem_ker_mu_iff_coord x).mp hx)
  have hx' : x = eR.symm (eR x) := (eR.symm_apply_apply x).symm
  rw [hx']
  exact eR_symm_mem_kerSpanR hc

/-- `Z₂(R) = ker(μ)`: the zero-product tensor space equals the kernel of
multiplication. -/
theorem Z2Ring_eq_ker_mulMapRing :
    Z2Ring R = LinearMap.ker (mulMapRing R) := by
  apply le_antisymm Z2Ring_le_ker_mulMapRing
  rw [ker_mu_eq_span]
  apply Submodule.span_le.mpr
  rintro x (rfl | rfl | rfl)
  · exact tmul_mem_Z2Ring e1R_mul_e1R
  · exact tmul_mem_Z2Ring e2R_mul_e1R
  · exact tmul_mem_Z2Ring e2R_mul_e2R

lemma R_zero_product_balanced : IsZeroProductBalancedRing R :=
  isZeroProductBalancedRing_of_balanced thm_noncommutative_solution

lemma R_isZPD : IsZPDRing R :=
  isZPDRing_of_ker_eq_Z2 Z2Ring_eq_ker_mulMapRing.symm

/-! ### Dimension three of the multiplication kernel -/

def idx3 : Fin 3 → Fin 2 × Fin 2
  | 0 => (0,0)
  | 1 => (1,0)
  | 2 => (1,1)

def toFin3 (p : Fin 2 × Fin 2) : Fin 3 :=
  if p = (0,0) then 0 else if p = (1,0) then 1 else 2

lemma toFin3_idx3 (k : Fin 3) : toFin3 (idx3 k) = k := by
  fin_cases k <;> simp [toFin3, idx3]

lemma idx3_toFin3 {p : Fin 2 × Fin 2} (hp : p ≠ (0,1)) : idx3 (toFin3 p) = p := by
  rcases p with ⟨i, j⟩
  fin_cases i <;> fin_cases j <;> simp_all [toFin3, idx3]

lemma idx3_ne01 (k : Fin 3) : idx3 k ≠ (0,1) := by
  fin_cases k <;> simp [idx3]

noncomputable def coord01Ker : Submodule ℤ (Fin 2 × Fin 2 → ZMod 2) :=
  LinearMap.ker (LinearMap.proj (0,1))

lemma mem_coord01Ker_iff (c : Fin 2 × Fin 2 → ZMod 2) :
    c ∈ coord01Ker ↔ c (0,1) = 0 := by
  simp [coord01Ker, LinearMap.proj]

noncomputable def coordEquivFin3 : coord01Ker ≃ₗ[ℤ] (Fin 3 → ZMod 2) where
  toFun c k := c.1 (idx3 k)
  invFun f := ⟨fun p => if h : p = (0,1) then 0 else f (toFin3 p), by
    rw [mem_coord01Ker_iff]
    simp⟩
  map_add' := by intro x y; ext k; rfl
  map_smul' := by intro r x; ext k; rfl
  left_inv := by
    intro c
    apply Subtype.ext
    ext p
    by_cases hp : p = (0,1)
    · have hc := (mem_coord01Ker_iff c.1).mp c.2
      simp [hp, hc]
    · simp [hp, idx3_toFin3 hp]
  right_inv := by
    intro f
    ext k
    have h : idx3 k ≠ (0,1) := idx3_ne01 k
    simp [h, toFin3_idx3 k]

noncomputable def kerEquivCoord01 : LinearMap.ker (mulMapRing R) ≃ₗ[ℤ] coord01Ker where
  toFun x := ⟨eR x.1, by
    rw [mem_coord01Ker_iff]
    exact (mem_ker_mu_iff_coord x.1).mp x.2⟩
  invFun c := ⟨eR.symm c.1, by
    rw [mem_ker_mu_iff_coord]
    rw [LinearEquiv.apply_symm_apply]
    exact (mem_coord01Ker_iff c.1).mp c.2⟩
  map_add' := by intro x y; ext p; simp
  map_smul' := by intro r x; ext p; simp
  left_inv := by intro x; apply Subtype.ext; simp
  right_inv := by intro c; apply Subtype.ext; simp

noncomputable def kerEquivFin3 :
    LinearMap.ker (mulMapRing R) ≃ₗ[ℤ] (Fin 3 → ZMod 2) :=
  kerEquivCoord01.trans coordEquivFin3

/-- The kernel of multiplication has dimension `3` (as a `ZMod 2`-vector space,
explicitly `≃ (ZMod 2)^3`). -/
theorem ker_mu_dim_three :
    Nonempty (LinearMap.ker (mulMapRing R) ≃ₗ[ℤ] (Fin 3 → ZMod 2)) :=
  ⟨kerEquivFin3⟩


/-- Proposition `prop:zpd`: `R⊗_Z R ≅ (F₂)^4`, `ker μ` is spanned by
`e₁⊗e₁, e₂⊗e₁, e₂⊗e₂`, `Z₂(R)=ker μ`, and `R` is zero-product balanced and
zero product determined as a ring. -/
theorem prop_zpd :
    (Nonempty (R ⊗[ℤ] R ≃ₗ[ℤ] (Fin 2 × Fin 2 → ZMod 2))) ∧
    (∀ i j : Fin 2, eR (eiR i ⊗ₜ[ℤ] eiR j) = Pi.single (i, j) (1 : ZMod 2)) ∧
    (Nonempty (LinearMap.ker (mulMapRing R) ≃ₗ[ℤ] (Fin 3 → ZMod 2))) ∧
    (LinearMap.ker (mulMapRing R) =
      Submodule.span ℤ ({e1R ⊗ₜ[ℤ] e1R, e2R ⊗ₜ[ℤ] e1R,
        e2R ⊗ₜ[ℤ] e2R} : Set (R ⊗[ℤ] R))) ∧
    (Z2Ring R = LinearMap.ker (mulMapRing R)) ∧
    IsZeroProductBalancedRing R ∧ IsZPDRing R :=
  ⟨⟨eR⟩, eR_ei_tmul, ker_mu_dim_three, ker_mu_eq_span, Z2Ring_eq_ker_mulMapRing,
    R_zero_product_balanced, R_isZPD⟩


end RingRZPD


/-! ## Torsion ideal, commutators, and the general reduction -/

universe u

section GeneralReduction

variable {R : Type*} [NonUnitalRing R]

lemma nsmul_mul_left_eq (n : ℕ) (x y : R) : n • (x * y) = x * (n • y) := by
  induction n with
  | zero => simp
  | succ n ih =>
      calc
        (n + 1) • (x * y) = n • (x * y) + x * y := succ_nsmul _ n
        _ = x * (n • y) + x * y := by rw [ih]
        _ = x * (n • y + y) := by rw [mul_add]
        _ = x * ((n + 1) • y) := by rw [succ_nsmul]

lemma nsmul_mul_right_eq (n : ℕ) (x y : R) : n • (x * y) = (n • x) * y := by
  induction n with
  | zero => simp
  | succ n ih =>
      calc
        (n + 1) • (x * y) = n • (x * y) + x * y := succ_nsmul _ n
        _ = (n • x) * y + x * y := by rw [ih]
        _ = (n • x + x) * y := by rw [add_mul]
        _ = ((n + 1) • x) * y := by rw [succ_nsmul]

lemma mem_torsion_add {x y : R} (hx : x ∈ AddCommGroup.torsion R)
    (hy : y ∈ AddCommGroup.torsion R) :
    x + y ∈ AddCommGroup.torsion R := by
  rw [AddCommGroup.mem_torsion] at hx hy ⊢
  obtain ⟨m, hmpos, hm⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp hx
  obtain ⟨n, hnpos, hn⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp hy
  exact isOfFinAddOrder_iff_nsmul_eq_zero.mpr
    ⟨m * n, Nat.mul_pos hmpos hnpos, by
      rw [nsmul_add]
      have h1 : (m * n) • x = 0 := by
        rw [mul_nsmul', nsmul_left_comm x n m, hm, nsmul_zero]
      have h2 : (m * n) • y = 0 := by
        rw [mul_nsmul, nsmul_left_comm y m n, hn, nsmul_zero]
      rw [h1, h2, add_zero]⟩

lemma mem_torsion_neg {x : R} (hx : x ∈ AddCommGroup.torsion R) :
    -x ∈ AddCommGroup.torsion R := by
  rw [AddCommGroup.mem_torsion] at hx ⊢
  obtain ⟨m, hmpos, hm⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp hx
  exact isOfFinAddOrder_iff_nsmul_eq_zero.mpr
    ⟨m, hmpos, by
      have : m • (-x) = -(m • x) := neg_nsmul x m
      rw [this, hm, neg_zero]⟩

lemma mem_torsion_mul_left (x y : R) (hy : y ∈ AddCommGroup.torsion R) :
    x * y ∈ AddCommGroup.torsion R := by
  rw [AddCommGroup.mem_torsion] at hy ⊢
  obtain ⟨m, hmpos, hm⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp hy
  exact isOfFinAddOrder_iff_nsmul_eq_zero.mpr
    ⟨m, hmpos, by
      rw [nsmul_mul_left_eq, hm, mul_zero]⟩

lemma mem_torsion_mul_right (x y : R) (hx : x ∈ AddCommGroup.torsion R) :
    x * y ∈ AddCommGroup.torsion R := by
  rw [AddCommGroup.mem_torsion] at hx ⊢
  obtain ⟨m, hmpos, hm⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp hx
  exact isOfFinAddOrder_iff_nsmul_eq_zero.mpr
    ⟨m, hmpos, by
      rw [nsmul_mul_right_eq, hm, zero_mul]⟩

/-- The torsion ideal `T(R)` of a nonunital ring. -/
noncomputable def torsionIdeal (R : Type*) [NonUnitalRing R] : TwoSidedIdeal R :=
  TwoSidedIdeal.mk' (AddCommGroup.torsion R : Set R)
    (by
      rw [SetLike.mem_coe, AddCommGroup.mem_torsion]
      exact IsOfFinAddOrder.zero)
    (fun hx hy => mem_torsion_add hx hy)
    (fun hx => mem_torsion_neg hx)
    (fun hx => mem_torsion_mul_left _ _ hx)
    (fun hx => mem_torsion_mul_right _ _ hx)

@[simp]
lemma mem_torsionIdeal (x : R) :
    x ∈ torsionIdeal R ↔ x ∈ AddCommGroup.torsion R := by
  rw [torsionIdeal, TwoSidedIdeal.mem_mk']
  exact Iff.rfl

lemma torsionIdeal_quotient_isAddTorsionFree :
    IsAddTorsionFree (torsionIdeal R).ringCon.Quotient := by
  refine IsAddTorsionFree.of_not_isOfFinAddOrder ?_
  intro q hq hfin
  obtain ⟨x, rfl⟩ := Quotient.exists_rep q
  obtain ⟨m, hmpos, hm⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp hfin
  have hx0 : (x : (torsionIdeal R).ringCon.Quotient) ≠ 0 := hq
  apply hx0
  have hmq : (x : (torsionIdeal R).ringCon.Quotient) = 0 := by
    have hrel : (torsionIdeal R).ringCon (m • x) 0 := by
      apply (RingCon.eq (c := (torsionIdeal R).ringCon)).mp
      rw [RingCon.coe_nsmul]
      exact hm
    have hmem : m • x ∈ torsionIdeal R :=
      (TwoSidedIdeal.mem_iff (torsionIdeal R) (m • x)).mpr hrel
    have htor : IsOfFinAddOrder (m • x : R) := (mem_torsionIdeal (m • x)).mp hmem
    obtain ⟨k, hkpos, hk⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp htor
    have hx_tor : x ∈ AddCommGroup.torsion R := by
      rw [AddCommGroup.mem_torsion]
      refine isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨k * m, Nat.mul_pos hkpos hmpos, ?_⟩
      rw [mul_nsmul', hk]
    have hrel0 : (torsionIdeal R).ringCon x 0 :=
      (TwoSidedIdeal.mem_iff (torsionIdeal R) x).mp
        ((mem_torsionIdeal x).mpr hx_tor)
    exact (RingCon.eq (c := (torsionIdeal R).ringCon)).mpr hrel0
  exact hmq

/-- The subgroup `nR = {n • x : x ∈ R}`. -/
def nRSet (R : Type*) [AddCommGroup R] (n : ℕ) : Set R :=
  {x | ∃ y : R, n • y = x}

lemma zero_mem_nRSet (n : ℕ) : (0 : R) ∈ nRSet R n := ⟨0, by simp⟩

lemma add_mem_nRSet {n : ℕ} {x z : R} (hx : x ∈ nRSet R n) (hz : z ∈ nRSet R n) :
    x + z ∈ nRSet R n := by
  obtain ⟨y, rfl⟩ := hx
  obtain ⟨w, rfl⟩ := hz
  exact ⟨y + w, by rw [nsmul_add]⟩

lemma neg_mem_nRSet {n : ℕ} {x : R} (hx : x ∈ nRSet R n) : -x ∈ nRSet R n := by
  obtain ⟨y, rfl⟩ := hx
  exact ⟨-y, by rw [neg_nsmul]⟩

lemma mul_mem_left_nRSet (n : ℕ) (x y : R) (hy : y ∈ nRSet R n) :
    x * y ∈ nRSet R n := by
  obtain ⟨z, rfl⟩ := hy
  exact ⟨x * z, by rw [nsmul_mul_left_eq]⟩

lemma mul_mem_right_nRSet (n : ℕ) (x y : R) (hx : x ∈ nRSet R n) :
    x * y ∈ nRSet R n := by
  obtain ⟨z, rfl⟩ := hx
  exact ⟨z * y, by rw [nsmul_mul_right_eq]⟩

/-- The two-sided ideal `nR`. -/
noncomputable def nR_twoSidedIdeal (R : Type*) [NonUnitalRing R] (n : ℕ) :
    TwoSidedIdeal R :=
  TwoSidedIdeal.mk' (nRSet R n)
    (zero_mem_nRSet n)
    (fun hx hy => add_mem_nRSet hx hy)
    (fun hx => neg_mem_nRSet hx)
    (fun hy => mul_mem_left_nRSet n _ _ hy)
    (fun hx => mul_mem_right_nRSet n _ _ hx)

lemma mem_nR_twoSidedIdeal (n : ℕ) (x : R) :
    x ∈ nR_twoSidedIdeal R n ↔ ∃ y : R, n • y = x := by
  rw [nR_twoSidedIdeal, TwoSidedIdeal.mem_mk']
  exact Iff.rfl

lemma quotient_nR_boundedExponent (n : ℕ) :
    ∀ q : (nR_twoSidedIdeal R n).ringCon.Quotient, n • q = 0 := by
  intro q
  obtain ⟨x, rfl⟩ := Quotient.exists_rep q
  have hrel : (nR_twoSidedIdeal R n).ringCon (n • x) 0 := by
    apply (TwoSidedIdeal.mem_iff (nR_twoSidedIdeal R n) (n • x)).mp
    exact (mem_nR_twoSidedIdeal n (n • x)).mpr ⟨x, rfl⟩
  apply (RingCon.eq (c := (nR_twoSidedIdeal R n).ringCon)).mpr hrel

/-- The commutator additive subgroup `[R,R]`. -/
def commutatorSubgroup (R : Type*) [NonUnitalRing R] : AddSubgroup R :=
  AddSubgroup.closure (Set.range (fun p : R × R => p.1 * p.2 - p.2 * p.1))

lemma commutator_sub_mem (a b : R) :
    a * b - b * a ∈ commutatorSubgroup R :=
  AddSubgroup.subset_closure ⟨(a, b), rfl⟩

/-- A bounded-exponent ring satisfying (1.1) is commutative (the part of
Corollary `cor:finite` needed here). -/
def BoundedExponentCommutative : Prop :=
  ∀ (S : Type u) [NonUnitalRing S], BalancedTensorIdentity S →
    (∃ n : ℕ, 1 ≤ n ∧ ∀ x : S, n • x = 0) →
      ∀ x y : S, x * y = y * x

lemma commutator_mem_torsionIdeal (h : BalancedTensorIdentity R) (a b : R) :
    a * b - b * a ∈ torsionIdeal R := by
  let J := torsionIdeal R
  let S := J.ringCon.Quotient
  have hS : BalancedTensorIdentity S := prop_quotients h J
  have hTF : IsAddTorsionFree S := torsionIdeal_quotient_isAddTorsionFree
  have hcomm : ∀ x y : S, x * y = y * x :=
    thm_torsion_free_isAddTorsionFree hS
  have hq : ((a * b : R) : S) = ((b * a : R) : S) := by
    calc
      ((a * b : R) : S) = (a : S) * (b : S) := rfl
      _ = (b : S) * (a : S) := hcomm (a : S) (b : S)
      _ = ((b * a : R) : S) := rfl
  have hzero : ((a * b - b * a : R) : S) = 0 := by
    rw [RingCon.coe_sub, hq, sub_self]
  have hrel : J.ringCon (a * b - b * a) 0 :=
    (RingCon.eq (c := J.ringCon)).mp hzero
  exact (TwoSidedIdeal.mem_iff J (a * b - b * a)).mpr hrel

lemma commutator_mem_torsionIdeal_subgroup (h : BalancedTensorIdentity R) {x : R}
    (hx : x ∈ commutatorSubgroup R) : x ∈ torsionIdeal R := by
  unfold commutatorSubgroup at hx
  refine AddSubgroup.closure_induction (p := fun y _ => y ∈ torsionIdeal R) ?_ ?_ ?_ ?_ hx
  · intro y hy
    rcases hy with ⟨⟨a, b⟩, rfl⟩
    exact commutator_mem_torsionIdeal h a b
  · exact (torsionIdeal R).zero_mem
  · intro x y hx hy ihx ihy
    exact (torsionIdeal R).add_mem ihx ihy
  · intro x hx ih
    exact (torsionIdeal R).neg_mem ih

lemma commutator_mem_nR_of_bounded {R : Type u} [NonUnitalRing R]
    (hBounded : BoundedExponentCommutative.{u})
    (h : BalancedTensorIdentity R) (a b : R) (n : ℕ) (hn : 1 ≤ n) :
    ∃ y : R, n • y = a * b - b * a := by
  let J := nR_twoSidedIdeal R n
  let S := J.ringCon.Quotient
  have hS : BalancedTensorIdentity S := prop_quotients h J
  have hexp : ∃ m : ℕ, 1 ≤ m ∧ ∀ x : S, m • x = 0 :=
    ⟨n, hn, quotient_nR_boundedExponent n⟩
  have hcommS : ∀ x y : S, x * y = y * x := hBounded S hS hexp
  have hcomm : ((a * b : R) : S) = ((b * a : R) : S) := by
    calc
      ((a * b : R) : S) = (a : S) * (b : S) := rfl
      _ = (b : S) * (a : S) := hcommS (a : S) (b : S)
      _ = ((b * a : R) : S) := rfl
  have hzero : ((a * b - b * a : R) : S) = 0 := by
    rw [RingCon.coe_sub, hcomm, sub_self]
  have hrel : J.ringCon (a * b - b * a) 0 :=
    (RingCon.eq (c := J.ringCon)).mp hzero
  have hmem : a * b - b * a ∈ J :=
    (TwoSidedIdeal.mem_iff J (a * b - b * a)).mpr hrel
  exact (mem_nR_twoSidedIdeal n (a * b - b * a)).mp hmem

/-- Proposition `prop:general-reduction`, conditional on the bounded-exponent
corollary. -/
theorem prop_general_reduction_of_bounded {R : Type u} [NonUnitalRing R]
    (hBounded : BoundedExponentCommutative.{u})
    (h : BalancedTensorIdentity R) :
    (∀ a b : R, a * b - b * a ∈ torsionIdeal R) ∧
    (∀ a b : R, ∀ n : ℕ, 1 ≤ n → ∃ y : R, n • y = a * b - b * a) ∧
    ((∀ x : R, x ∈ torsionIdeal R →
        (∀ n : ℕ, 1 ≤ n → ∃ y : R, n • y = x) → x = 0) →
      ∀ a b : R, a * b = b * a) := by
  refine ⟨fun a b => commutator_mem_torsionIdeal h a b, ?_, ?_⟩
  · intro a b n hn
    exact commutator_mem_nR_of_bounded hBounded h a b n hn
  · intro hred a b
    have hmem : a * b - b * a ∈ torsionIdeal R := commutator_mem_torsionIdeal h a b
    have hdiv : ∀ n : ℕ, 1 ≤ n → ∃ y : R, n • y = a * b - b * a :=
      fun n hn => commutator_mem_nR_of_bounded hBounded h a b n hn
    have hzero : a * b - b * a = 0 := hred _ hmem hdiv
    exact sub_eq_zero.mp hzero

end GeneralReduction


/-! ## Diagonal theorem on direct sums of cyclic groups -/

namespace BalancedDiagonal


set_option linter.unusedSectionVars false

/-! ## The balanced tensor identity and periodic direct-sum model -/

/-- Identity (1.1): `a * b ⊗[ℤ] c = a ⊗[ℤ] (b * c)` for all `a, b, c`. -/
def balancedTensorIdentity (R : Type*) [AddCommGroup R] [Mul R] : Prop :=
  ∀ a b c : R, (a * b) ⊗ₜ[ℤ] c = a ⊗ₜ[ℤ] (b * c)

section CyclicSum

variable {I : Type*} [DecidableEq I] (n : I → ℕ)

/-- The direct sum of cyclic groups `ℤ/n_i` (with `n_i = 0` meaning `ℤ`). -/
abbrev CyclicSum (I : Type*) (n : I → ℕ) := ⨁ i, ZMod (n i)

/-- The canonical basis element `e_i` of `⊕_i Z/n_i`. -/
def basisVec (i : I) : CyclicSum I n :=
  DirectSum.of (fun i => ZMod (n i)) i (1 : ZMod (n i))

@[simp]
lemma basisVec_apply (i j : I) : basisVec n i j = if i = j then 1 else 0 := by
  unfold basisVec
  rw [DirectSum.of_apply]
  split_ifs with h
  · subst h
    rfl
  · rfl

lemma of_eq_zsmul_basisVec (i : I) (a : ZMod (n i)) :
    DirectSum.of (fun i => ZMod (n i)) i a = (ZMod.cast a : ℤ) • basisVec n i := by
  calc
    DirectSum.of (fun i => ZMod (n i)) i a
        = DirectSum.of (fun i => ZMod (n i)) i
            ((ZMod.cast a : ℤ) • (1 : ZMod (n i))) := by
              congr 1
              simp [zsmul_eq_mul]
    _ = (ZMod.cast a : ℤ) • DirectSum.of (fun i => ZMod (n i)) i 1 := by
          rw [map_zsmul]
    _ = (ZMod.cast a : ℤ) • basisVec n i := rfl

lemma mem_span_basisVec (x : CyclicSum I n) :
    x ∈ Submodule.span ℤ (Set.range (basisVec n)) := by
  rw [← DirectSum.sum_support_of (β := fun i => ZMod (n i)) x]
  refine Submodule.sum_mem _ ?_
  intro i _hi
  rw [of_eq_zsmul_basisVec]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

lemma linearMap_eq_zero_of_basisVec {M : Type*} [AddCommMonoid M] [Module ℤ M]
    (f : CyclicSum I n →ₗ[ℤ] M) (hf : ∀ i, f (basisVec n i) = 0) : f = 0 := by
  apply LinearMap.ext
  intro x
  have hx := mem_span_basisVec n x
  refine Submodule.span_induction (p := fun y _ => f y = 0) ?_ ?_ ?_ ?_ hx
  · intro y hy
    rcases hy with ⟨i, rfl⟩
    exact hf i
  · exact map_zero f
  · intro y z _ _ ihy ihz
    rw [map_add, ihy, ihz, add_zero]
  · intro a y _ ihy
    rw [map_smul, ihy, smul_zero]

/-- Diagonal multiplication on `⊕_i ℤ/n_i` with constants `c_i : ℤ`. -/
noncomputable def diagMul (c : I → ℤ) (x y : CyclicSum I n) : CyclicSum I n :=
  DirectSum.mk (fun i => ZMod (n i)) (x.support ∪ y.support)
    (fun i => x i * y i * (c i : ZMod (n i)))

lemma diagMul_coord (c : I → ℤ) (x y : CyclicSum I n) (i : I) :
    (diagMul n c x y) i = x i * y i * (c i : ZMod (n i)) := by
  unfold diagMul
  by_cases h : i ∈ x.support ∪ y.support
  · rw [DirectSum.mk_apply_of_mem h]
  · rw [DirectSum.mk_apply_of_notMem h]
    have hx : x i = 0 := by
      have : i ∉ x.support := fun hx => h (Finset.mem_union_left _ hx)
      exact DFinsupp.notMem_support_iff.mp this
    have hy : y i = 0 := by
      have : i ∉ y.support := fun hy => h (Finset.mem_union_right _ hy)
      exact DFinsupp.notMem_support_iff.mp this
    rw [hx, zero_mul, zero_mul]

lemma diagMul_assoc (c : I → ℤ) (x y z : CyclicSum I n) :
    diagMul n c (diagMul n c x y) z = diagMul n c x (diagMul n c y z) := by
  ext i
  rw [diagMul_coord, diagMul_coord, diagMul_coord, diagMul_coord]
  ring

lemma diagMul_comm (c : I → ℤ) (x y : CyclicSum I n) :
    diagMul n c x y = diagMul n c y x := by
  ext i
  rw [diagMul_coord, diagMul_coord]
  ring

lemma diagMul_add_left (c : I → ℤ) (x y z : CyclicSum I n) :
    diagMul n c (x + y) z = diagMul n c x z + diagMul n c y z := by
  ext i
  simp only [diagMul_coord, DirectSum.add_apply]
  ring

lemma diagMul_add_right (c : I → ℤ) (x y z : CyclicSum I n) :
    diagMul n c x (y + z) = diagMul n c x y + diagMul n c x z := by
  ext i
  simp only [diagMul_coord, DirectSum.add_apply]
  ring

lemma diagMul_basisVec (c : I → ℤ) (i j : I) :
    diagMul n c (basisVec n i) (basisVec n j) =
      if i = j then (c i : ℤ) • basisVec n i else 0 := by
  by_cases hij : i = j
  · subst j
    ext k
    rw [diagMul_coord, if_pos rfl]
    by_cases hki : k = i
    · subst k
      have h1 : (basisVec n i) i = 1 := by rw [basisVec_apply]; simp only [↓reduceIte]
      have hscalar : (((c i : ℤ) • basisVec n i) i) = (c i : ZMod (n i)) := by
        rw [DFinsupp.zsmul_apply, h1]
        simp [zsmul_eq_mul]
      rw [hscalar, h1, mul_one, one_mul]
    · have hik : i ≠ k := fun h => hki h.symm
      have h2 : (basisVec n i) k = 0 := by rw [basisVec_apply]; simp [hik]
      have hscalar : (((c i : ℤ) • basisVec n i) k) = 0 := by
        rw [DFinsupp.zsmul_apply, h2, smul_zero]
      rw [hscalar, h2, mul_zero, zero_mul]
  · ext k
    rw [diagMul_coord, if_neg hij, DirectSum.zero_apply]
    by_cases hki : k = i
    · subst k
      have hkj : i ≠ j := hij
      have h1 : (basisVec n i) i = 1 := by rw [basisVec_apply]; simp only [↓reduceIte]
      have hji : j ≠ i := fun h => hkj h.symm
      have h2 : (basisVec n j) i = 0 := by rw [basisVec_apply]; simp [hji]
      rw [h1, h2, one_mul, zero_mul]
    · have hik : i ≠ k := fun h => hki h.symm
      have h1 : (basisVec n i) k = 0 := by rw [basisVec_apply]; simp [hik]
      rw [h1, zero_mul, zero_mul]

lemma nsmul_basisVec_eq_zero (i : I) : (n i) • basisVec n i = 0 := by
  unfold basisVec
  rw [← map_nsmul]
  have hcoe : (n i) • (1 : ZMod (n i)) = 0 := by
    simp [nsmul_eq_mul]
  rw [hcoe, map_zero]

/-- `(ℤ/g) · (e_i ⊗ e_j) = 0`, where `g = gcd(n_i, n_j)`. -/
lemma gcd_nsmul_tmul_basisVec (i j : I) :
    Nat.gcd (n i) (n j) • (basisVec n i ⊗ₜ[ℤ] basisVec n j) = 0 := by
  have h1 : (n i) • (basisVec n i ⊗ₜ[ℤ] basisVec n j) = 0 := by
    rw [TensorProduct.smul_tmul', nsmul_basisVec_eq_zero n i, TensorProduct.zero_tmul]
  have h2 : (n j) • (basisVec n i ⊗ₜ[ℤ] basisVec n j) = 0 := by
    rw [← TensorProduct.tmul_smul, nsmul_basisVec_eq_zero n j, TensorProduct.tmul_zero]
  exact (gcd_nsmul_eq_zero (a := basisVec n i ⊗ₜ[ℤ] basisVec n j)
    (m := n i) (n := n j)).mpr ⟨h1, h2⟩

/-- If `gcd(n_i, n_j)` divides `c`, then `c • (e_i ⊗ e_j) = 0`. -/
lemma zsmul_tmul_basisVec_eq_zero {i j : I} {c : ℤ}
    (hc : (Nat.gcd (n i) (n j) : ℤ) ∣ c) :
    c • (basisVec n i ⊗ₜ[ℤ] basisVec n j) = 0 := by
  rcases hc with ⟨q, rfl⟩
  rw [mul_zsmul, smul_comm, natCast_zsmul, gcd_nsmul_tmul_basisVec n i j, smul_zero]

/-- The balanced identity holds on basis triples for the diagonal multiplication. -/
lemma diagMul_basis_balanced (c : I → ℤ)
    (hc : ∀ i j : I, i ≠ j → (Nat.gcd (n i) (n j) : ℤ) ∣ c i)
    (i j k : I) :
    (diagMul n c (basisVec n i) (basisVec n j)) ⊗ₜ[ℤ] basisVec n k =
      basisVec n i ⊗ₜ[ℤ] (diagMul n c (basisVec n j) (basisVec n k)) := by
  by_cases hij : i = j <;> by_cases hjk : j = k
  · subst j
    subst k
    simp only [diagMul_basisVec, if_pos rfl, ↓reduceIte]
    exact (TensorProduct.smul_tmul' (c i) (basisVec n i) (basisVec n i)).symm.trans
      (TensorProduct.tmul_smul (c i) (basisVec n i) (basisVec n i)).symm
  · subst j
    have hik : i ≠ k := hjk
    simp only [diagMul_basisVec, if_pos rfl, if_neg hik, ↓reduceIte, TensorProduct.tmul_zero]
    rw [(TensorProduct.smul_tmul' (c i) (basisVec n i) (basisVec n k)).symm]
    exact zsmul_tmul_basisVec_eq_zero n (hc i k hik)
  · subst k
    have hji : j ≠ i := fun h => hij h.symm
    simp only [diagMul_basisVec, if_neg hij, if_pos rfl, ↓reduceIte, TensorProduct.zero_tmul, TensorProduct.tmul_smul]
    have hc' : (Nat.gcd (n i) (n j) : ℤ) ∣ c j := by
      have := hc j i hji
      rwa [Nat.gcd_comm] at this
    exact (zsmul_tmul_basisVec_eq_zero n (i := i) (j := j) hc').symm
  · simp only [diagMul_basisVec, if_neg hij, if_neg hjk, ↓reduceIte, mul_zero, zero_mul,
      TensorProduct.zero_tmul, TensorProduct.tmul_zero]


lemma diagMul_zsmul_left (c : I → ℤ) (k : ℤ) (x y : CyclicSum I n) :
    diagMul n c (k • x) y = k • diagMul n c x y := by
  ext i
  rw [diagMul_coord, DFinsupp.zsmul_apply]
  rw [DFinsupp.zsmul_apply, diagMul_coord]
  rw [zsmul_eq_mul, zsmul_eq_mul]
  ring

lemma diagMul_zsmul_right (c : I → ℤ) (k : ℤ) (x y : CyclicSum I n) :
    diagMul n c x (k • y) = k • diagMul n c x y := by
  ext i
  rw [diagMul_coord, DFinsupp.zsmul_apply]
  rw [DFinsupp.zsmul_apply, diagMul_coord]
  rw [zsmul_eq_mul, zsmul_eq_mul]
  ring

noncomputable def tensorLeftLinear (z : CyclicSum I n) :
    CyclicSum I n →ₗ[ℤ] CyclicSum I n ⊗[ℤ] CyclicSum I n where
  toFun x := x ⊗ₜ[ℤ] z
  map_add' x y := by rw [TensorProduct.add_tmul]
  map_smul' r x := (TensorProduct.smul_tmul' r x z).symm

noncomputable def tensorRightLinear (x : CyclicSum I n) :
    CyclicSum I n →ₗ[ℤ] CyclicSum I n ⊗[ℤ] CyclicSum I n where
  toFun z := x ⊗ₜ[ℤ] z
  map_add' z w := by rw [TensorProduct.tmul_add]
  map_smul' r z := TensorProduct.tmul_smul r x z

noncomputable def diagMulLeftLinear (c : I → ℤ) (y : CyclicSum I n) :
    CyclicSum I n →ₗ[ℤ] CyclicSum I n where
  toFun x := diagMul n c x y
  map_add' x₁ x₂ := diagMul_add_left n c x₁ x₂ y
  map_smul' r x := diagMul_zsmul_left n c r x y

noncomputable def diagMulRightLinear (c : I → ℤ) (x : CyclicSum I n) :
    CyclicSum I n →ₗ[ℤ] CyclicSum I n where
  toFun y := diagMul n c x y
  map_add' y₁ y₂ := diagMul_add_right n c x y₁ y₂
  map_smul' r y := diagMul_zsmul_right n c r x y

lemma diagMul_balanced_basis_left (c : I → ℤ)
    (hc : ∀ i j : I, i ≠ j → (Nat.gcd (n i) (n j) : ℤ) ∣ c i)
    (i j : I) (z : CyclicSum I n) :
    diagMul n c (basisVec n i) (basisVec n j) ⊗ₜ[ℤ] z =
      basisVec n i ⊗ₜ[ℤ] diagMul n c (basisVec n j) z := by
  let F : CyclicSum I n →ₗ[ℤ] CyclicSum I n ⊗[ℤ] CyclicSum I n :=
    tensorRightLinear n (diagMul n c (basisVec n i) (basisVec n j))
  let G : CyclicSum I n →ₗ[ℤ] CyclicSum I n ⊗[ℤ] CyclicSum I n :=
    (tensorRightLinear n (basisVec n i)).comp (diagMulRightLinear n c (basisVec n j))
  have hFG : F - G = 0 := by
    apply linearMap_eq_zero_of_basisVec n (F - G)
    intro k
    dsimp only [F, G, tensorRightLinear, diagMulRightLinear, LinearMap.sub_apply,
      LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk]
    rw [diagMul_basis_balanced n c hc i j k, sub_self]
  have hz : (F - G) z = 0 := by simpa using congrArg (fun g => g z) hFG
  have hFGz : F z = G z := sub_eq_zero.mp (by simpa [LinearMap.sub_apply] using hz)
  simpa [F, G, tensorRightLinear, diagMulRightLinear, LinearMap.comp_apply] using hFGz

lemma diagMul_balanced_basis_left₂ (c : I → ℤ)
    (hc : ∀ i j : I, i ≠ j → (Nat.gcd (n i) (n j) : ℤ) ∣ c i)
    (i : I) (y z : CyclicSum I n) :
    diagMul n c (basisVec n i) y ⊗ₜ[ℤ] z =
      basisVec n i ⊗ₜ[ℤ] diagMul n c y z := by
  let F : CyclicSum I n →ₗ[ℤ] CyclicSum I n ⊗[ℤ] CyclicSum I n :=
    (tensorLeftLinear n z).comp (diagMulRightLinear n c (basisVec n i))
  let G : CyclicSum I n →ₗ[ℤ] CyclicSum I n ⊗[ℤ] CyclicSum I n :=
    (tensorRightLinear n (basisVec n i)).comp (diagMulLeftLinear n c z)
  have hFG : F - G = 0 := by
    apply linearMap_eq_zero_of_basisVec n (F - G)
    intro j
    dsimp only [F, G, tensorLeftLinear, tensorRightLinear, diagMulRightLinear,
      diagMulLeftLinear, LinearMap.sub_apply, LinearMap.comp_apply,
      LinearMap.coe_mk, AddHom.coe_mk]
    rw [diagMul_balanced_basis_left n c hc i j z, sub_self]
  have hz : (F - G) y = 0 := by simpa using congrArg (fun g => g y) hFG
  have hFGz : F y = G y := sub_eq_zero.mp (by simpa [LinearMap.sub_apply] using hz)
  simpa [F, G, tensorLeftLinear, tensorRightLinear, diagMulRightLinear,
    diagMulLeftLinear, LinearMap.comp_apply] using hFGz

lemma diagMul_balanced (c : I → ℤ)
    (hc : ∀ i j : I, i ≠ j → (Nat.gcd (n i) (n j) : ℤ) ∣ c i)
    (x y z : CyclicSum I n) :
    diagMul n c x y ⊗ₜ[ℤ] z = x ⊗ₜ[ℤ] diagMul n c y z := by
  let F : CyclicSum I n →ₗ[ℤ] CyclicSum I n ⊗[ℤ] CyclicSum I n :=
    (tensorLeftLinear n z).comp (diagMulLeftLinear n c y)
  let G : CyclicSum I n →ₗ[ℤ] CyclicSum I n ⊗[ℤ] CyclicSum I n :=
    tensorLeftLinear n (diagMul n c y z)
  have hFG : F - G = 0 := by
    apply linearMap_eq_zero_of_basisVec n (F - G)
    intro i
    dsimp only [F, G, tensorLeftLinear, diagMulLeftLinear, LinearMap.sub_apply,
      LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk]
    rw [diagMul_balanced_basis_left₂ n c hc i y z, sub_self]
  have hz : (F - G) x = 0 := by simpa using congrArg (fun g => g x) hFG
  have hFGz : F x = G x := sub_eq_zero.mp (by simpa [LinearMap.sub_apply] using hz)
  simpa [F, G, tensorLeftLinear, diagMulLeftLinear, LinearMap.comp_apply] using hFGz

end CyclicSum

section Coordinate

variable {I : Type*} [DecidableEq I] (n : I → ℕ)

/-- Coordinate map `R → ℤ/n_i` induced by an additive equivalence
`φ : R ≃+ ⊕_i ℤ/n_i`. -/
noncomputable def coord {R : Type*} [AddCommGroup R]
    (φ : R ≃+ CyclicSum I n) (i : I) : R →ₗ[ℤ] ZMod (n i) :=
  (DirectSum.component ℤ I (fun i => ZMod (n i)) i).comp φ.toIntLinearEquiv.toLinearMap

/-- The inverse image in `R` of the canonical basis element `e_i`. -/
noncomputable def basisOf {R : Type*} [AddCommGroup R]
    (φ : R ≃+ CyclicSum I n) (i : I) : R :=
  φ.symm (basisVec n i)

@[simp]
lemma coord_basisOf {R : Type*} [AddCommGroup R]
    (φ : R ≃+ CyclicSum I n) (i j : I) :
    coord n φ i (basisOf n φ j) = if i = j then 1 else 0 := by
  unfold coord basisOf
  rw [LinearMap.comp_apply]
  change (DirectSum.component ℤ I (fun i => ZMod (n i)) i)
    (φ (φ.symm (basisVec n j))) = if i = j then 1 else 0
  rw [φ.apply_symm_apply]
  change (basisVec n j) i = if i = j then 1 else 0
  rw [basisVec_apply]
  by_cases h : j = i
  · subst h
    rfl
  · have hij : i ≠ j := fun hij => h hij.symm
    simp [h, hij]

lemma eq_of_coord_eq {R : Type*} [AddCommGroup R]
    (φ : R ≃+ CyclicSum I n) {x y : R}
    (h : ∀ i, coord n φ i x = coord n φ i y) : x = y := by
  apply φ.injective
  apply DFinsupp.ext
  intro i
  change coord n φ i x = coord n φ i y
  exact h i

lemma coord_add {R : Type*} [AddCommGroup R]
    (φ : R ≃+ CyclicSum I n) (i : I) (x y : R) :
    coord n φ i (x + y) = coord n φ i x + coord n φ i y :=
  map_add (coord n φ i) x y

lemma coord_zsmul {R : Type*} [AddCommGroup R]
    (φ : R ≃+ CyclicSum I n) (i : I) (k : ℤ) (x : R) :
    coord n φ i (k • x) = k • coord n φ i x :=
  map_zsmul (coord n φ i) k x

lemma zmod_cast_one_of_dvd {m : ℕ} (h : m ∣ n i) :
    (ZMod.cast (1 : ZMod (n i)) : ZMod m) = 1 := by
  change (ZMod.castHom h (ZMod m)) (1 : ZMod (n i)) = 1
  exact map_one _

lemma zmod_cast_intCast_eq {m : ℕ} (h : m ∣ n i) (a : ZMod (n i)) :
    (ZMod.cast a : ZMod m) = ((ZMod.cast a : ℤ) : ZMod m) := by
  let k : ℤ := ZMod.cast a
  have ha : ((k : ℤ) : ZMod (n i)) = a := ZMod.intCast_zmod_cast a
  calc
    (ZMod.cast a : ZMod m) = (ZMod.castHom h (ZMod m)) a := rfl
    _ = (ZMod.castHom h (ZMod m)) ((k : ℤ) : ZMod (n i)) := by rw [ha]
    _ = ((k : ℤ) : ZMod m) := by rw [map_intCast]

/-- Bilinear coordinate test map
`(x, y) ↦ (coord_r x mod g) * (coord_s y mod g)`, where `g = gcd(n_r, n_s)`. -/
noncomputable def coordTest {R : Type*} [AddCommGroup R]
    (φ : R ≃+ CyclicSum I n) (r s : I) :
    R ⊗[ℤ] R →ₗ[ℤ] ZMod (Nat.gcd (n r) (n s)) := by
  let g := Nat.gcd (n r) (n s)
  let redR : ZMod (n r) →+* ZMod g :=
    ZMod.castHom (Nat.gcd_dvd_left (n r) (n s)) (ZMod g)
  let redS : ZMod (n s) →+* ZMod g :=
    ZMod.castHom (Nat.gcd_dvd_right (n r) (n s)) (ZMod g)
  let fR : R →ₗ[ℤ] ZMod g :=
    redR.toAddMonoidHom.toIntLinearMap.comp (coord n φ r)
  let fS : R →ₗ[ℤ] ZMod g :=
    redS.toAddMonoidHom.toIntLinearMap.comp (coord n φ s)
  let bilin : R →ₗ[ℤ] R →ₗ[ℤ] ZMod g :=
    LinearMap.mk₂ ℤ (fun x y => fR x * fS y)
      (by intro x₁ x₂ y; rw [map_add]; exact add_mul _ _ _)
      (by intro c x y
          rw [map_smul, zsmul_eq_mul, zsmul_eq_mul]
          exact mul_assoc _ _ _)
      (by intro x y₁ y₂; rw [map_add]; exact mul_add _ _ _)
      (by intro c x y
          rw [map_smul, zsmul_eq_mul, zsmul_eq_mul]
          ring)
  exact TensorProduct.lift bilin

@[simp]
lemma coordTest_tmul {R : Type*} [AddCommGroup R]
    (φ : R ≃+ CyclicSum I n) (r s : I) (x y : R) :
    coordTest n φ r s (x ⊗ₜ[ℤ] y) =
      (ZMod.cast (coord n φ r x) : ZMod (Nat.gcd (n r) (n s))) *
      (ZMod.cast (coord n φ s y) : ZMod (Nat.gcd (n r) (n s))) := by
  simp only [coordTest, TensorProduct.lift.tmul, LinearMap.mk₂_apply]
  rfl

/-- Coordinate congruence (3.4) extracted from the balanced tensor identity. -/
lemma coord_congruence {R : Type*} [AddCommGroup R] [Mul R]
    (φ : R ≃+ CyclicSum I n)
    (hbal : balancedTensorIdentity R)
    (i j k r s : I) :
    (if s = k then
        (ZMod.cast (coord n φ r (basisOf n φ i * basisOf n φ j)) :
          ZMod (Nat.gcd (n r) (n s)))
      else 0) =
    (if r = i then
        (ZMod.cast (coord n φ s (basisOf n φ j * basisOf n φ k)) :
          ZMod (Nat.gcd (n r) (n s)))
      else 0) := by
  have h := congrArg (coordTest n φ r s)
    (hbal (basisOf n φ i) (basisOf n φ j) (basisOf n φ k))
  have hR : (ZMod.cast (1 : ZMod (n r)) :
      ZMod (Nat.gcd (n r) (n s))) = 1 :=
    zmod_cast_one_of_dvd (n := n) (Nat.gcd_dvd_left (n r) (n s))
  have hS : (ZMod.cast (1 : ZMod (n s)) :
      ZMod (Nat.gcd (n r) (n s))) = 1 :=
    zmod_cast_one_of_dvd (n := n) (Nat.gcd_dvd_right (n r) (n s))
  simp only [coordTest_tmul, coord_basisOf] at h
  by_cases hs : s = k <;> by_cases hr : r = i
  · simpa [hs, hr, hR, hS] using h
  · simpa [hs, hr, hR, hS] using h
  · simpa [hs, hr, hR, hS] using h
  · simpa [hs, hr, hR, hS] using h


/-- Off-diagonal coefficient vanishing: for `r ≠ i`, coordinate `r` of `e_i e_j` is `0`. -/
lemma coord_mul_eq_zero_of_ne {R : Type*} [AddCommGroup R] [Mul R]
    (φ : R ≃+ CyclicSum I n) (hbal : balancedTensorIdentity R)
    {i j r : I} (hri : r ≠ i) :
    coord n φ r (basisOf n φ i * basisOf n φ j) = 0 := by
  have h := coord_congruence n φ hbal i j r r r
  simp only [if_pos rfl, if_neg hri, ↓reduceIte, ZMod.cast_zero] at h
  rw [Nat.gcd_self] at h
  simpa [ZMod.cast_id] using h

/-- Second off-diagonal coordinate vanishing: for `s ≠ k`, coordinate `s` of `e_j e_k` is `0`. -/
lemma coord_mul_eq_zero_of_ne_right {R : Type*} [AddCommGroup R] [Mul R]
    (φ : R ≃+ CyclicSum I n) (hbal : balancedTensorIdentity R)
    {j k s : I} (hsk : s ≠ k) :
    coord n φ s (basisOf n φ j * basisOf n φ k) = 0 := by
  have h := coord_congruence n φ hbal s j k s s
  simp only [if_neg hsk, if_pos rfl, ↓reduceIte, ZMod.cast_zero] at h
  rw [Nat.gcd_self] at h
  simpa [ZMod.cast_id] using h.symm

lemma basisOf_mul_eq_zero_of_ne {R : Type*} [AddCommGroup R] [Mul R]
    (φ : R ≃+ CyclicSum I n) (hbal : balancedTensorIdentity R)
    {i j : I} (hij : i ≠ j) :
    basisOf n φ i * basisOf n φ j = 0 := by
  apply eq_of_coord_eq n φ
  intro r
  rw [map_zero]
  by_cases hri : r = i
  · subst r
    exact coord_mul_eq_zero_of_ne_right n φ hbal (j := i) (k := j) (s := i) hij
  · exact coord_mul_eq_zero_of_ne n φ hbal (i := i) (j := j) (r := r) hri

/-- Integer coefficient `c_i` of `e_i^2 = c_i e_i`. -/
noncomputable def diagCoeff {R : Type*} [AddCommGroup R] [Mul R]
    (φ : R ≃+ CyclicSum I n) (i : I) : ℤ :=
  (ZMod.cast (coord n φ i (basisOf n φ i * basisOf n φ i)) : ℤ)

lemma basisOf_mul_self_eq_diagCoeff {R : Type*} [AddCommGroup R] [Mul R]
    (φ : R ≃+ CyclicSum I n) (hbal : balancedTensorIdentity R) (i : I) :
    basisOf n φ i * basisOf n φ i = diagCoeff n φ i • basisOf n φ i := by
  apply eq_of_coord_eq n φ
  intro r
  by_cases hri : r = i
  · subst r
    have hleft : coord n φ i (basisOf n φ i * basisOf n φ i) =
        ((diagCoeff n φ i : ℤ) : ZMod (n i)) := by
      unfold diagCoeff
      exact (ZMod.intCast_zmod_cast _).symm
    rw [coord_zsmul, coord_basisOf, if_pos rfl]
    rw [hleft]
    simp only [zsmul_eq_mul, mul_one]
  · rw [coord_mul_eq_zero_of_ne n φ hbal (i := i) (j := i) (r := r) hri]
    rw [coord_zsmul, coord_basisOf, if_neg hri, smul_zero]

lemma gcd_dvd_diagCoeff {R : Type*} [AddCommGroup R] [Mul R]
    (φ : R ≃+ CyclicSum I n) (hbal : balancedTensorIdentity R)
    {i j : I} (hij : i ≠ j) :
    (Nat.gcd (n i) (n j) : ℤ) ∣ diagCoeff n φ i := by
  have h := coord_congruence n φ hbal i i j i j
  have hmul0 : basisOf n φ i * basisOf n φ j = 0 :=
    basisOf_mul_eq_zero_of_ne n φ hbal hij
  have hright : coord n φ j (basisOf n φ i * basisOf n φ j) = 0 := by
    rw [hmul0, map_zero]
  simp only [if_pos rfl, ↓reduceIte, hright, ZMod.cast_zero] at h
  have hcong : ((diagCoeff n φ i : ℤ) : ZMod (Nat.gcd (n i) (n j))) = 0 := by
    unfold diagCoeff
    have hcast := zmod_cast_intCast_eq (n := n) (i := i) (m := Nat.gcd (n i) (n j))
      (Nat.gcd_dvd_left (n i) (n j))
      (coord n φ i (basisOf n φ i * basisOf n φ i))
    rw [← hcast]
    exact h
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd (diagCoeff n φ i)
    (Nat.gcd (n i) (n j))).mp hcong

/-- Forward direction of Theorem `thm:diagonal`: a ring satisfying the balanced
tensor identity on a direct sum of cyclic groups has diagonal multiplication. -/
theorem diagonal_of_balanced {R : Type*} [AddCommGroup R] [Mul R]
    (φ : R ≃+ CyclicSum I n) (hbal : balancedTensorIdentity R) :
    (∀ i j : I, i ≠ j → basisOf n φ i * basisOf n φ j = 0) ∧
    (∃ c : I → ℤ,
      (∀ i : I, basisOf n φ i * basisOf n φ i = c i • basisOf n φ i) ∧
      (∀ i j : I, i ≠ j → (Nat.gcd (n i) (n j) : ℤ) ∣ c i)) := by
  refine ⟨fun i j hij => basisOf_mul_eq_zero_of_ne n φ hbal hij, ?_⟩
  exact ⟨diagCoeff n φ, basisOf_mul_self_eq_diagCoeff n φ hbal,
    fun i j hij => gcd_dvd_diagCoeff n φ hbal hij⟩


lemma mem_span_basisOf {R : Type*} [AddCommGroup R]
    (φ : R ≃+ CyclicSum I n) (x : R) :
    x ∈ Submodule.span ℤ (Set.range (basisOf n φ)) := by
  have h := mem_span_basisVec n (φ x)
  let L : CyclicSum I n →ₗ[ℤ] R := φ.symm.toIntLinearEquiv.toLinearMap
  have hxL : L (φ x) ∈
      Submodule.map L (Submodule.span ℤ (Set.range (basisVec n))) :=
    Submodule.mem_map_of_mem h
  have hmap : Submodule.map L (Submodule.span ℤ (Set.range (basisVec n))) =
      Submodule.span ℤ (Set.range (basisOf n φ)) := by
    rw [Submodule.map_span, ← Set.range_comp]
    congr 1
  rw [hmap] at hxL
  have hxL' : L (φ x) = x := by
    change φ.symm (φ x) = x
    exact φ.symm_apply_apply x
  simpa [hxL'] using hxL

lemma linearMap_eq_zero_of_span {R M : Type*} [AddCommGroup R]
    [AddCommMonoid M] [Module ℤ M] (e : I → R)
    (hspan : ∀ x : R, x ∈ Submodule.span ℤ (Set.range e))
    (f : R →ₗ[ℤ] M) (hf : ∀ i, f (e i) = 0) : f = 0 := by
  apply LinearMap.ext
  intro x
  have hx := hspan x
  refine Submodule.span_induction (p := fun y _ => f y = 0) ?_ ?_ ?_ ?_ hx
  · intro y hy
    rcases hy with ⟨i, rfl⟩
    exact hf i
  · exact map_zero f
  · intro y z _ _ ihy ihz
    rw [map_add, ihy, ihz, add_zero]
  · intro a y _ ihy
    rw [map_smul, ihy, smul_zero]

lemma commutative_of_basis_comm {R : Type*} [NonUnitalRing R]
    (φ : R ≃+ CyclicSum I n)
    (hcomm : ∀ i j : I,
      basisOf n φ i * basisOf n φ j = basisOf n φ j * basisOf n φ i) :
    ∀ x y : R, x * y = y * x := by
  have hspan := mem_span_basisOf n φ
  have hstep1 : ∀ (i : I) (x : R),
      basisOf n φ i * x = x * basisOf n φ i := by
    intro i
    let f : R →ₗ[ℤ] R :=
      (LinearMap.mulLeft ℤ (basisOf n φ i)) - (LinearMap.mulRight ℤ (basisOf n φ i))
    have hf : f = 0 := by
      apply linearMap_eq_zero_of_span (e := basisOf n φ) (hspan := hspan) (f := f)
      intro j
      dsimp only [f, LinearMap.sub_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply]
      rw [hcomm i j, sub_self]
    intro x
    have hx : f x = 0 := by simpa using congrArg (fun g => g x) hf
    have hsub : basisOf n φ i * x - x * basisOf n φ i = 0 := by
      simpa [f, LinearMap.sub_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply] using hx
    exact sub_eq_zero.mp hsub
  intro x
  let g : R →ₗ[ℤ] R := (LinearMap.mulLeft ℤ x) - (LinearMap.mulRight ℤ x)
  have hg : g = 0 := by
    apply linearMap_eq_zero_of_span (e := basisOf n φ) (hspan := hspan) (f := g)
    intro i
    dsimp only [g, LinearMap.sub_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply]
    rw [hstep1 i x, sub_self]
  intro y
  have hy : g y = 0 := by simpa using congrArg (fun g => g y) hg
  have hsub : x * y - y * x = 0 := by
    simpa [g, LinearMap.sub_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply] using hy
  exact sub_eq_zero.mp hsub

/-- Commutativity of a nonunital ring whose additive group is a direct sum of cyclic groups
and which satisfies the balanced tensor identity. -/
theorem commutative_of_balanced_of_cyclicSum {R : Type*} [NonUnitalRing R]
    (φ : R ≃+ CyclicSum I n) (hbal : balancedTensorIdentity R) :
    ∀ x y : R, x * y = y * x := by
  obtain ⟨hzero, _⟩ := diagonal_of_balanced n φ hbal
  apply commutative_of_basis_comm n φ
  intro i j
  by_cases hij : i = j
  · subst j
    rfl
  · have hji : j ≠ i := fun h => hij h.symm
    rw [hzero i j hij, hzero j i hji]


/-- Splitting a direct sum indexed by a sum type into a product of two direct sums. -/
noncomputable def directSumSumEquiv {κ ι : Type*} [DecidableEq κ] [DecidableEq ι]
    {β : κ ⊕ ι → Type*} [∀ s, AddCommGroup (β s)] :
    (⨁ k, β (Sum.inl k)) × (⨁ i, β (Sum.inr i)) ≃+ ⨁ s, β s := by
  classical
  let toLeft : (⨁ k, β (Sum.inl k)) →+ (⨁ s, β s) :=
    DirectSum.toAddMonoid (fun k => DirectSum.of β (Sum.inl k))
  let toRight : (⨁ i, β (Sum.inr i)) →+ (⨁ s, β s) :=
    DirectSum.toAddMonoid (fun i => DirectSum.of β (Sum.inr i))
  let fst : (⨁ s, β s) →+ (⨁ k, β (Sum.inl k)) :=
    DirectSum.toAddMonoid (fun s =>
      match s with
      | Sum.inl k => DirectSum.of (fun k => β (Sum.inl k)) k
      | Sum.inr _ => 0)
  let snd : (⨁ s, β s) →+ (⨁ i, β (Sum.inr i)) :=
    DirectSum.toAddMonoid (fun s =>
      match s with
      | Sum.inl _ => 0
      | Sum.inr i => DirectSum.of (fun i => β (Sum.inr i)) i)
  let toFun : (⨁ k, β (Sum.inl k)) × (⨁ i, β (Sum.inr i)) → (⨁ s, β s) :=
    fun p => toLeft p.1 + toRight p.2
  let invFun : (⨁ s, β s) → (⨁ k, β (Sum.inl k)) × (⨁ i, β (Sum.inr i)) :=
    fun z => (fst z, snd z)
  have hfst_left : ∀ x : ⨁ k, β (Sum.inl k), fst (toLeft x) = x := by
    intro x
    induction x using DirectSum.induction_on with
    | zero => simp [fst, toLeft]
    | of k a =>
        simp only [toLeft, fst, DirectSum.toAddMonoid_of]
    | add x y hx hy => simp only [map_add, hx, hy]
  have hfst_right : ∀ y : ⨁ i, β (Sum.inr i), fst (toRight y) = 0 := by
    intro y
    induction y using DirectSum.induction_on with
    | zero => simp [fst, toRight]
    | of i b =>
        simp only [toRight, fst, DirectSum.toAddMonoid_of]
        rfl
    | add x y hx hy => simp only [map_add, hx, hy, add_zero]
  have hsnd_left : ∀ x : ⨁ k, β (Sum.inl k), snd (toLeft x) = 0 := by
    intro x
    induction x using DirectSum.induction_on with
    | zero => simp [snd, toLeft]
    | of k a =>
        simp only [toLeft, snd, DirectSum.toAddMonoid_of]
        rfl
    | add x y hx hy => simp only [map_add, hx, hy, add_zero]
  have hsnd_right : ∀ y : ⨁ i, β (Sum.inr i), snd (toRight y) = y := by
    intro y
    induction y using DirectSum.induction_on with
    | zero => simp [snd, toRight]
    | of i b =>
        simp only [toRight, snd, DirectSum.toAddMonoid_of]
    | add x y hx hy => simp only [map_add, hx, hy]
  have left_inv : Function.LeftInverse invFun toFun := by
    intro p
    apply Prod.ext
    · change fst (toLeft p.1 + toRight p.2) = p.1
      rw [map_add, hfst_left, hfst_right, add_zero]
    · change snd (toLeft p.1 + toRight p.2) = p.2
      rw [map_add, hsnd_left, hsnd_right, zero_add]
  have right_inv : Function.RightInverse invFun toFun := by
    intro z
    induction z using DirectSum.induction_on with
    | zero => simp [toFun, invFun, fst, snd, toLeft, toRight]
    | of s a =>
        cases s with
        | inl k =>
            simp [toFun, invFun, fst, snd, toLeft, toRight, DirectSum.toAddMonoid_of]
        | inr i =>
            simp [toFun, invFun, fst, snd, toLeft, toRight, DirectSum.toAddMonoid_of]
    | add x y hx hy =>
        change toLeft (fst (x + y)) + toRight (snd (x + y)) = x + y
        simp only [map_add]
        have hx' : toLeft (fst x) + toRight (snd x) = x := hx
        have hy' : toLeft (fst y) + toRight (snd y) = y := hy
        calc
          toLeft (fst x) + toLeft (fst y) + (toRight (snd x) + toRight (snd y))
              = (toLeft (fst x) + toRight (snd x)) +
                (toLeft (fst y) + toRight (snd y)) := by abel
          _ = x + y := by rw [hx', hy']
  refine AddEquiv.mk
    { toFun := toFun, invFun := invFun, left_inv := left_inv, right_inv := right_inv } ?_
  intro p q
  change toLeft (p.1 + q.1) + toRight (p.2 + q.2) =
    (toLeft p.1 + toRight p.2) + (toLeft q.1 + toRight q.2)
  simp only [map_add]
  abel

/-- Corollary `cor:finite`, finite case. -/
theorem finite_balanced_commutative {R : Type*} [NonUnitalRing R] [Finite R]
    (hbal : balancedTensorIdentity R) : ∀ x y : R, x * y = y * x := by
  classical
  obtain ⟨I, _hI, n, _hn, ⟨φ⟩⟩ := AddCommGroup.equiv_directSum_zmod_of_finite' R
  exact commutative_of_balanced_of_cyclicSum n φ hbal

/-- Corollary `cor:finite`, finitely generated additive group case. -/
theorem finitelyGenerated_balanced_commutative {R : Type*} [NonUnitalRing R] [IsAddFG R]
    (hbal : balancedTensorIdentity R) : ∀ x y : R, x * y = y * x := by
  classical
  obtain ⟨m, ι, _hι, p, _hp, e, ⟨ψ⟩⟩ := AddCommGroup.equiv_free_prod_directSum_zmod R
  let d : ι → ℕ := fun i => p i ^ e i
  let nsum : Fin m ⊕ ι → ℕ := Sum.elim (fun _ => 0) d
  let freeEquiv : (Fin m →₀ ℤ) ≃+ ⨁ k : Fin m, ZMod (nsum (Sum.inl k)) := by
    change (Fin m →₀ ℤ) ≃+ ⨁ _ : Fin m, ℤ
    exact (finsuppLEquivDirectSum ℤ ℤ (Fin m)).toAddEquiv
  let φ₁ : R ≃+ (⨁ k : Fin m, ZMod (nsum (Sum.inl k))) ×
      (⨁ i : ι, ZMod (nsum (Sum.inr i))) := by
    refine ψ.trans ?_
    exact freeEquiv.prodCongr (AddEquiv.refl (⨁ i : ι, ZMod (d i)))
  let φ : R ≃+ CyclicSum (Fin m ⊕ ι) nsum :=
    φ₁.trans (directSumSumEquiv (κ := Fin m) (ι := ι)
      (β := fun s => ZMod (nsum s)))
  exact commutative_of_balanced_of_cyclicSum nsum φ hbal


end Coordinate


end BalancedDiagonal


/-! ## Paper-facing diagonal theorem and corollaries -/

section DiagonalPaper

/-- Forward direction of Theorem `thm:diagonal`. -/
theorem thm_diagonal_forward {R : Type*} [NonUnitalRing R] {I : Type*}
    [DecidableEq I] (n : I → ℕ) (φ : R ≃+ BalancedDiagonal.CyclicSum I n)
    (hbal : BalancedTensorIdentity R) :
    (∀ i j : I, i ≠ j →
      BalancedDiagonal.basisOf n φ i * BalancedDiagonal.basisOf n φ j = 0) ∧
    (∃ c : I → ℤ,
      (∀ i : I,
        BalancedDiagonal.basisOf n φ i * BalancedDiagonal.basisOf n φ i =
          c i • BalancedDiagonal.basisOf n φ i) ∧
      (∀ i j : I, i ≠ j →
        (Nat.gcd (n i) (n j) : ℤ) ∣ c i)) := by
  have h : BalancedDiagonal.balancedTensorIdentity R :=
    fun a b c => hbal a b c
  exact BalancedDiagonal.diagonal_of_balanced n φ h

/-- Converse direction of Theorem `thm:diagonal`: the diagonal multiplication
on `⊕_i Z/n_i` is associative and satisfies the balanced tensor identity. -/
theorem thm_diagonal_converse {I : Type*} [DecidableEq I] (n : I → ℕ) (c : I → ℤ)
    (hc : ∀ i j : I, i ≠ j → (Nat.gcd (n i) (n j) : ℤ) ∣ c i) :
    (∀ x y z : BalancedDiagonal.CyclicSum I n,
      BalancedDiagonal.diagMul n c (BalancedDiagonal.diagMul n c x y) z =
        BalancedDiagonal.diagMul n c x (BalancedDiagonal.diagMul n c y z)) ∧
    (∀ x y z : BalancedDiagonal.CyclicSum I n,
      BalancedDiagonal.diagMul n c x (y + z) =
          BalancedDiagonal.diagMul n c x y + BalancedDiagonal.diagMul n c x z ∧
      BalancedDiagonal.diagMul n c (y + z) x =
          BalancedDiagonal.diagMul n c y x + BalancedDiagonal.diagMul n c z x) ∧
    (∀ i j : I,
      BalancedDiagonal.diagMul n c (BalancedDiagonal.basisVec n i)
          (BalancedDiagonal.basisVec n j) =
        if i = j then c i • BalancedDiagonal.basisVec n i else 0) ∧
    (∀ x y z : BalancedDiagonal.CyclicSum I n,
      BalancedDiagonal.diagMul n c x y ⊗ₜ[ℤ] z =
        x ⊗ₜ[ℤ] BalancedDiagonal.diagMul n c y z) := by
  refine ⟨BalancedDiagonal.diagMul_assoc n c, ?_, BalancedDiagonal.diagMul_basisVec n c,
    BalancedDiagonal.diagMul_balanced n c hc⟩
  intro x y z
  exact ⟨BalancedDiagonal.diagMul_add_right n c x y z,
    BalancedDiagonal.diagMul_add_left n c y z x⟩

/-- Corollary `cor:finite`, finite ring case. -/
theorem cor_finite_finite {R : Type*} [NonUnitalRing R] [Finite R]
    (h : BalancedTensorIdentity R) : ∀ a b : R, a * b = b * a := by
  have h' : BalancedDiagonal.balancedTensorIdentity R := fun a b c => h a b c
  exact BalancedDiagonal.finite_balanced_commutative (R := R) h'

/-- Corollary `cor:finite`, finitely generated additive group case. -/
theorem cor_finite_fg {R : Type*} [NonUnitalRing R] [IsAddFG R]
    (h : BalancedTensorIdentity R) : ∀ a b : R, a * b = b * a := by
  have h' : BalancedDiagonal.balancedTensorIdentity R := fun a b c => h a b c
  exact BalancedDiagonal.finitelyGenerated_balanced_commutative (R := R) h'

end DiagonalPaper


/-! ## Bounded-exponent rings are commutative (Prüfer / character route) -/

namespace Bounded



variable {n : ℕ} [NeZero n]

/-- The `n`-torsion subgroup of the rational circle. -/
noncomputable def circleTorsionSubgroup (n : ℕ) : AddSubgroup (AddCircle (1 : ℚ)) where
  carrier := {u | n • u = 0}
  zero_mem' := by exact nsmul_zero n
  add_mem' := by
    intro a b ha hb
    change n • (a + b) = 0
    rw [nsmul_add, ha, hb, add_zero]
  neg_mem' := by
    intro a ha
    change n • (-a) = 0
    rw [neg_nsmul, ha, neg_zero]

/-- The element `1/n` of the rational circle. -/
noncomputable def circleGen (n : ℕ) : AddCircle (1 : ℚ) :=
  ((1 : ℚ) / n : ℚ)

lemma circleGen_mem (n : ℕ) [NeZero n] : circleGen n ∈ circleTorsionSubgroup n := by
  change n • circleGen n = 0
  unfold circleGen
  rw [← AddCircle.coe_nsmul]
  have hn : (n : ℚ) ≠ 0 := by exact_mod_cast (NeZero.ne n)
  have h : n • ((1 : ℚ) / n) = (1 : ℚ) := by
    rw [nsmul_eq_mul]
    field_simp -- explicit-proof-exempt: clear the nonzero rational denominator n
  rw [h]
  exact AddCircle.coe_period (1 : ℚ)

lemma addOrderOf_circleGen (n : ℕ) [NeZero n] : addOrderOf (circleGen n) = n := by
  have hn : 0 < n := NeZero.pos n
  simpa [circleGen] using
    (AddCircle.addOrderOf_period_div (p := (1 : ℚ)) (n := n) hn)

/-- `k ↦ k • (1/n)` as a homomorphism `ℤ → circleTorsionSubgroup n`. -/
noncomputable def zsmulCircleGenHom (n : ℕ) [NeZero n] :
    ℤ →+ circleTorsionSubgroup n where
  toFun k := ⟨k • circleGen n, by
    change n • (k • circleGen n) = 0
    calc
      n • (k • circleGen n) = (n : ℤ) • (k • circleGen n) := by
        rw [natCast_zsmul]
      _ = k • ((n : ℤ) • circleGen n) := by rw [zsmul_comm]
      _ = 0 := by
        rw [show (n : ℤ) • circleGen n = 0 by
          rw [natCast_zsmul]; exact circleGen_mem n]
        exact smul_zero k⟩
  map_zero' := by
    apply Subtype.ext
    change (0 : ℤ) • circleGen n = 0
    exact zero_zsmul _
  map_add' a b := by
    apply Subtype.ext
    change (a + b) • circleGen n = a • circleGen n + b • circleGen n
    exact add_zsmul _ _ _

lemma zsmulCircleGenHom_n (n : ℕ) [NeZero n] :
    zsmulCircleGenHom n n = 0 := by
  apply Subtype.ext
  change (n : ℤ) • circleGen n = 0
  rw [natCast_zsmul]
  exact circleGen_mem n

/-- The map `ZMod n → circleTorsionSubgroup n`, `k ↦ k/n`. -/
noncomputable def zmodToCircleTorsion (n : ℕ) [NeZero n] :
    ZMod n →+ circleTorsionSubgroup n :=
  ZMod.lift n ⟨zsmulCircleGenHom n, zsmulCircleGenHom_n n⟩

lemma zmodToCircleTorsion_apply (n : ℕ) [NeZero n] (k : ℤ) :
    zmodToCircleTorsion n (k : ZMod n) = zsmulCircleGenHom n k := by
  unfold zmodToCircleTorsion
  exact ZMod.lift_castAddHom n _ k

lemma zmodToCircleTorsion_injective (n : ℕ) [NeZero n] :
    Function.Injective (zmodToCircleTorsion n) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  have hx' : ((zmodToCircleTorsion n x : circleTorsionSubgroup n) :
      AddCircle (1 : ℚ)) = 0 := by
    rw [hx]; rfl
  obtain ⟨k, rfl⟩ := ZMod.intCast_surjective x
  rw [zmodToCircleTorsion_apply] at hx'
  change k • circleGen n = 0 at hx'
  have hdv : (n : ℤ) ∣ k := by
    rw [← addOrderOf_circleGen n]
    exact addOrderOf_dvd_iff_zsmul_eq_zero.mpr hx'
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd k n).mpr hdv

lemma zmodToCircleTorsion_surjective (n : ℕ) [NeZero n] :
    Function.Surjective (zmodToCircleTorsion n) := by
  have hn : 0 < n := NeZero.pos n
  intro u
  by_cases hu : ((u : circleTorsionSubgroup n) : AddCircle (1 : ℚ)) = 0
  · refine ⟨0, ?_⟩
    apply Subtype.ext
    change (zmodToCircleTorsion n 0 : AddCircle (1 : ℚ)) = (u : AddCircle (1 : ℚ))
    rw [map_zero]
    exact hu.symm
  · let d := addOrderOf ((u : circleTorsionSubgroup n) : AddCircle (1 : ℚ))
    have hufin : IsOfFinAddOrder ((u : circleTorsionSubgroup n) : AddCircle (1 : ℚ)) := by
      refine isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨n, hn, ?_⟩
      exact u.property
    have hdpos : 0 < d := addOrderOf_pos_iff.mpr hufin
    have hdvd : d ∣ n := addOrderOf_dvd_iff_nsmul_eq_zero.mpr u.property
    obtain ⟨t, ht⟩ := hdvd
    have htpos : 0 < t := by
      rcases Nat.eq_zero_or_pos t with h0 | hpos
      · subst t
        have : n = 0 := by simpa using ht
        exact absurd this (NeZero.ne n)
      · exact hpos
    have hdne1 : d ≠ 1 := by
      intro hd_eq
      apply hu
      exact AddMonoid.addOrderOf_eq_one_iff.mp hd_eq
    obtain ⟨m, hmd, hmgcd, hmeq⟩ :=
      (AddCircle.addOrderOf_eq_pos_iff (p := (1 : ℚ)) hdpos).mp rfl
    refine ⟨((m * t : ℤ) : ZMod n), ?_⟩
    apply Subtype.ext
    rw [zmodToCircleTorsion_apply]
    change (m * t : ℤ) • circleGen n = ((u : circleTorsionSubgroup n) : AddCircle (1 : ℚ))
    have hrat : (((m * t : ℕ) : ℚ) / n) = (m : ℚ) / d := by
      have hdne : (d : ℚ) ≠ 0 := by exact_mod_cast (Nat.pos_iff_ne_zero.mp hdpos)
      have htne : (t : ℚ) ≠ 0 := by exact_mod_cast (Nat.pos_iff_ne_zero.mp htpos)
      have hneq : (n : ℚ) = (d : ℚ) * (t : ℚ) := by exact_mod_cast ht
      rw [hneq]
      push_cast
      field_simp [hdne, htne]
    have hq : (m * t : ℤ) • ((1 : ℚ) / n) = (((m * t : ℕ) : ℚ) / n) := by
      rw [zsmul_eq_mul]
      push_cast
      ring
    have hsmul : (m * t : ℤ) • circleGen n =
        ((((m * t : ℕ) : ℚ) / n : ℚ) : AddCircle (1 : ℚ)) := by
      unfold circleGen
      rw [← AddCircle.coe_zsmul, hq]
    rw [hsmul, hrat]
    have hcoeu : ((u : circleTorsionSubgroup n) : AddCircle (1 : ℚ)) =
        (((m : ℚ) / d : ℚ) : AddCircle (1 : ℚ)) := by
      simpa using hmeq.symm
    rw [hcoeu]

/-- The additive equivalence between the `n`-torsion of the rational circle and `ZMod n`. -/
noncomputable def circleTorsionEquivZMod (n : ℕ) [NeZero n] :
    circleTorsionSubgroup n ≃+ ZMod n :=
  (AddEquiv.ofBijective (zmodToCircleTorsion n)
    ⟨zmodToCircleTorsion_injective n, zmodToCircleTorsion_surjective n⟩).symm






variable {n : ℕ} [NeZero n] {R : Type*} [NonUnitalRing R]

/-- Element-level consequence of (1.1): for every additive `λ : R → ZMod n`,
`λ(a*b) • c = λ(a) • (b*c)`. -/
lemma balanced_E [Module (ZMod n) R] (h : BalancedTensorIdentity R)
    (lam : R →+ ZMod n) (a b c : R) :
    lam (a * b) • c = lam a • (b * c) := by
  let L : R →ₗ[ℤ] R →ₗ[ℤ] R :=
    { toFun := fun r =>
        { toFun := fun s => lam r • s
          map_add' := fun s t => smul_add (lam r) s t
          map_smul' := fun k s => by
            change lam r • (k • s) = k • (lam r • s)
            rw [← Int.cast_smul_eq_zsmul (ZMod n) k s,
              smul_comm (lam r) (k : ZMod n) s]
            exact Int.cast_smul_eq_zsmul (ZMod n) k (lam r • s) }
      map_add' := fun r t => by
        ext s
        simp only [LinearMap.add_apply]
        rw [map_add]
        exact add_smul (lam r) (lam t) s
      map_smul' := fun k r => by
        ext s
        have hlr : lam (k • r) = k • lam r := map_zsmul lam k r
        have hlr' : lam (k • r) = (k : ZMod n) * lam r := by
          rw [hlr, zsmul_eq_mul]
        change lam (k • r) • s = k • (lam r • s)
        rw [hlr', mul_smul]
        exact Int.cast_smul_eq_zsmul (ZMod n) k (lam r • s) }
  have hh := congrArg (TensorProduct.lift L) (h a b c)
  simpa [L, TensorProduct.lift.tmul] using hh

/-- Separation principle: if every character `χ : M → ℚ/ℤ` vanishing on `a`
also vanishes on `x`, then `x` lies in the cyclic subgroup generated by `a`. -/
lemma mem_zmultiples_of_forall_character_eq_zero
    {M : Type*} [AddCommGroup M] (a x : M)
    (h : ∀ χ : M →+ AddCircle (1 : ℚ), χ a = 0 → χ x = 0) :
    x ∈ AddSubgroup.zmultiples a := by
  classical
  by_contra hx
  let H : AddSubgroup M := AddSubgroup.zmultiples a
  have hxq : (QuotientAddGroup.mk x : M ⧸ H) ≠ 0 := by
    intro hzero
    apply hx
    exact (QuotientAddGroup.eq_zero_iff x).mp hzero
  obtain ⟨c, hc⟩ := CharacterModule.exists_character_apply_ne_zero_of_ne_zero hxq
  let q : M →+ M ⧸ H := QuotientAddGroup.mk' H
  have hχa : (c.comp q) a = 0 := by
    change c (q a) = 0
    have ha : q a = 0 := by
      change (QuotientAddGroup.mk a : M ⧸ H) = 0
      exact (QuotientAddGroup.eq_zero_iff a).mpr
        (AddSubgroup.mem_zmultiples_iff.mpr ⟨1, one_zsmul a⟩)
    rw [ha, map_zero]
  have hχx : (c.comp q) x = 0 := h (c.comp q) hχa
  apply hc
  change c (q x) = 0
  exact hχx

lemma zmod_module_nsmul [Module (ZMod n) R] (x : R) : n • x = 0 := by
  have h := Int.cast_smul_eq_zsmul (ZMod n) (n : ℤ) x
  have hcast : ((n : ℤ) : ZMod n) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd (n : ℤ) n).mpr (dvd_refl _)
  rw [hcast, zero_smul] at h
  rw [← natCast_zsmul]
  exact h.symm

/-- Under faithfulness of the `ZMod n`-module structure, `a*b` lies in the
cyclic subgroup generated by `a`. -/
lemma mul_mem_zmultiples_of_balanced [Module (ZMod n) R]
    (h : BalancedTensorIdentity R)
    (hfaithful : ∀ r : ZMod n, (∀ c : R, r • c = 0) → r = 0)
    (a b : R) : a * b ∈ AddSubgroup.zmultiples a := by
  classical
  apply mem_zmultiples_of_forall_character_eq_zero a (a * b)
  intro χ hχa
  by_contra hχab
  let toTors : R →+ circleTorsionSubgroup n :=
    { toFun := fun r =>
        ⟨χ r, by
          change n • χ r = 0
          rw [← map_nsmul, zmod_module_nsmul, map_zero]⟩
      map_zero' := by apply Subtype.ext; exact map_zero χ
      map_add' := fun r s => by apply Subtype.ext; exact map_add χ r s }
  let lam : R →+ ZMod n :=
    (circleTorsionEquivZMod n).toAddMonoidHom.comp toTors
  have hlam_a : lam a = 0 := by
    change (circleTorsionEquivZMod n) (toTors a) = 0
    have hta : toTors a = 0 := by
      apply Subtype.ext
      exact hχa
    rw [hta, map_zero]
  have hlam_ab : lam (a * b) ≠ 0 := by
    intro hzero
    apply hχab
    have hval : (circleTorsionEquivZMod n) (toTors (a * b)) = 0 := hzero
    have : toTors (a * b) = 0 := (circleTorsionEquivZMod n).injective (by simpa using hval)
    exact congrArg Subtype.val this
  apply hlam_ab
  apply hfaithful
  intro c
  rw [balanced_E h lam a b c, hlam_a, zero_smul]





variable {n : ℕ} [NeZero n] {M : Type*} [AddCommGroup M]

/-- The homomorphism `ZMod n → zmultiples a`, `k ↦ k • a`, when `n • a = 0`. -/
noncomputable def zmodToZmultiples (n : ℕ) [NeZero n] {M : Type*} [AddCommGroup M]
    (a : M) (ha : n • a = 0) : ZMod n →+ AddSubgroup.zmultiples a := by
  classical
  let H : AddSubgroup M := AddSubgroup.zmultiples a
  let f : ℤ →+ H :=
    { toFun := fun k => ⟨k • a, AddSubgroup.mem_zmultiples_iff.mpr ⟨k, rfl⟩⟩
      map_zero' := by
        apply Subtype.ext
        change (0 : ℤ) • a = 0
        exact zero_zsmul a
      map_add' := fun x y => by
        apply Subtype.ext
        change (x + y) • a = x • a + y • a
        exact add_zsmul a x y }
  have hf : f (n : ℤ) = 0 := by
    apply Subtype.ext
    change (n : ℤ) • a = 0
    rw [natCast_zsmul]
    exact ha
  exact ZMod.lift n ⟨f, hf⟩

lemma zmodToZmultiples_apply (a : M) (ha : n • a = 0) (k : ℤ) :
    zmodToZmultiples n a ha (k : ZMod n) = ⟨k • a, AddSubgroup.mem_zmultiples_iff.mpr ⟨k, rfl⟩⟩ := by
  unfold zmodToZmultiples
  exact ZMod.lift_castAddHom n _ k

lemma zmodToZmultiples_injective {a : M} (ha : n • a = 0)
    (hord : addOrderOf a = n) :
    Function.Injective (zmodToZmultiples n a ha) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨k, rfl⟩ := ZMod.intCast_surjective x
  have hval := congrArg Subtype.val hx
  rw [zmodToZmultiples_apply] at hval
  change k • a = 0 at hval
  have hdv : (n : ℤ) ∣ k := by
    rw [← hord]
    exact addOrderOf_dvd_iff_zsmul_eq_zero.mpr hval
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd k n).mpr hdv

lemma zmodToZmultiples_surjective (a : M) (ha : n • a = 0) :
    Function.Surjective (zmodToZmultiples n a ha) := by
  intro y
  have hy : (y : M) ∈ AddSubgroup.zmultiples a := y.property
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp hy
  refine ⟨(k : ZMod n), ?_⟩
  apply Subtype.ext
  rw [zmodToZmultiples_apply]
  exact hk

/-- `ZMod n ≃+ zmultiples a` when `a` has additive order `n`. -/
noncomputable def zmodEquivZmultiples (a : M) (ha : n • a = 0)
    (hord : addOrderOf a = n) :
    ZMod n ≃+ AddSubgroup.zmultiples a :=
  AddEquiv.ofBijective (zmodToZmultiples n a ha)
    ⟨zmodToZmultiples_injective ha hord, zmodToZmultiples_surjective a ha⟩

lemma zmodEquivZmultiples_one (a : M) (ha : n • a = 0)
    (hord : addOrderOf a = n) :
    zmodEquivZmultiples a ha hord 1 =
      ⟨a, AddSubgroup.mem_zmultiples_iff.mpr ⟨1, one_zsmul a⟩⟩ := by
  change zmodToZmultiples n a ha (1 : ZMod n) = _
  have h : (1 : ZMod n) = ((1 : ℤ) : ZMod n) := by norm_num
  rw [h, zmodToZmultiples_apply]
  apply Subtype.ext
  change (1 : ℤ) • a = a
  exact one_zsmul a

/-- The additive order of `circleGen n` corresponds to `1` under the equivalence. -/
lemma circleTorsionEquivZMod_circleGen (n : ℕ) [NeZero n] :
    circleTorsionEquivZMod n ⟨circleGen n, circleGen_mem n⟩ = 1 := by
  let e := circleTorsionEquivZMod n
  have harg : (⟨circleGen n, circleGen_mem n⟩ : circleTorsionSubgroup n) = e.symm 1 := by
    change (⟨circleGen n, circleGen_mem n⟩ : circleTorsionSubgroup n) =
      zmodToCircleTorsion n 1
    have h : (1 : ZMod n) = ((1 : ℤ) : ZMod n) := by norm_num
    rw [h, zmodToCircleTorsion_apply]
    apply Subtype.ext
    change circleGen n = zsmulCircleGenHom n 1
    change circleGen n = (1 : ℤ) • circleGen n
    exact (one_zsmul _).symm
  rw [harg]
  exact e.apply_symm_apply 1





variable {n : ℕ} [NeZero n] {M : Type*} [AddCommGroup M]

/-- If `a` has additive order `n`, there is an additive character
`λ : M → ZMod n` with `λ a = 1`. -/
lemma exists_zmod_hom_apply_one (hM : ∀ x : M, n • x = 0) {a : M}
    (ha : n • a = 0) (hord : addOrderOf a = n) :
    ∃ lam : M →+ ZMod n, lam a = 1 := by
  classical
  let H : AddSubgroup M := AddSubgroup.zmultiples a
  have haH : n • a = 0 := ha
  let eH : ZMod n ≃+ H := zmodEquivZmultiples a haH hord
  let η : H →+ AddCircle (1 : ℚ) :=
    (circleTorsionSubgroup n).subtype.comp
      ((zmodToCircleTorsion n).comp eH.symm.toAddMonoidHom)
  have hinj : Function.Injective (H.subtype.toIntLinearMap :
      H →ₗ[ℤ] M) := AddSubgroup.subtype_injective H
  obtain ⟨χ, hχ⟩ := CharacterModule.dual_surjective_of_injective
    (R := ℤ) (f := H.subtype.toIntLinearMap) hinj η
  have hχa_H : χ (⟨a, AddSubgroup.mem_zmultiples_iff.mpr ⟨1, one_zsmul a⟩⟩ : H) =
      circleGen n := by
    have hval := congrArg (fun g : CharacterModule H => g
      (⟨a, AddSubgroup.mem_zmultiples_iff.mpr ⟨1, one_zsmul a⟩⟩ : H)) hχ
    change χ (H.subtype ⟨a, AddSubgroup.mem_zmultiples_iff.mpr ⟨1, one_zsmul a⟩⟩) = _
      at hval
    change χ a = _ at hval
    rw [hval]
    change ((zmodToCircleTorsion n (eH.symm (⟨a, _⟩ : H)) : circleTorsionSubgroup n) :
      AddCircle (1 : ℚ)) = circleGen n
    have he : eH 1 = (⟨a, AddSubgroup.mem_zmultiples_iff.mpr ⟨1, one_zsmul a⟩⟩ : H) :=
      zmodEquivZmultiples_one a haH hord
    have hsymm : eH.symm (⟨a, AddSubgroup.mem_zmultiples_iff.mpr ⟨1, one_zsmul a⟩⟩ : H) = 1 := by
      rw [← he, eH.symm_apply_apply]
    rw [hsymm]
    have h : (1 : ZMod n) = ((1 : ℤ) : ZMod n) := by norm_num
    rw [h, zmodToCircleTorsion_apply]
    change ((zsmulCircleGenHom n 1 : circleTorsionSubgroup n) : AddCircle (1 : ℚ)) =
      circleGen n
    change (1 : ℤ) • circleGen n = circleGen n
    exact one_zsmul _
  let toTors : M →+ circleTorsionSubgroup n :=
    { toFun := fun r =>
        ⟨χ r, by
          change n • χ r = 0
          rw [← map_nsmul, hM r, map_zero]⟩
      map_zero' := by apply Subtype.ext; exact map_zero χ
      map_add' := fun r s => by apply Subtype.ext; exact map_add χ r s }
  refine ⟨(circleTorsionEquivZMod n).toAddMonoidHom.comp toTors, ?_⟩
  change (circleTorsionEquivZMod n) (toTors a) = 1
  have hta : toTors a = ⟨circleGen n, circleGen_mem n⟩ := by
    apply Subtype.ext
    exact hχa_H
  rw [hta, circleTorsionEquivZMod_circleGen]





variable {n : ℕ} [NeZero n] {R : Type*} [NonUnitalRing R]

/-- If an element `a` admits a character `λ : R → ZMod n` with `λ a = 1`, then
`a` is central, assuming faithfulness of the `ZMod n`-module structure. -/
lemma central_of_exists_hom_one [Module (ZMod n) R] (h : BalancedTensorIdentity R)
    (hfaithful : ∀ r : ZMod n, (∀ c : R, r • c = 0) → r = 0)
    {a : R} (hlam : ∃ lam : R →+ ZMod n, lam a = 1) :
    ∀ b : R, a * b = b * a := by
  obtain ⟨lam, hlam⟩ := hlam
  intro b
  have hmem := mul_mem_zmultiples_of_balanced h hfaithful a b
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp hmem
  let r : ZMod n := (k : ZMod n)
  have hr : r • a = a * b := by
    have hk' : r • a = k • a := by
      change (k : ZMod n) • a = k • a
      exact Int.cast_smul_eq_zsmul (ZMod n) k a
    rw [hk', hk]
  have hlam_ab : lam (a * b) = r := by
    rw [← hr]
    have hsm : lam (r • a) = r • lam a := ZMod.map_smul lam r a
    rw [hsm, hlam]
    rw [smul_eq_mul, mul_one]
  have hE := balanced_E h lam a b a
  rw [hlam_ab, hlam, one_smul] at hE
  rw [← hr, hE]





variable {n : ℕ} [NeZero n] {R : Type*} [NonUnitalRing R]

/-- Bounded exponent prime-power case: a ring killed by `p^m`, with faithful
`ZMod (p^m)`-module structure and an element of additive order `p^m`, and
satisfying (1.1), is commutative. -/
theorem commutative_of_balanced_prime_power
    [Module (ZMod n) R] (h : BalancedTensorIdentity R)
    (hfaithful : ∀ r : ZMod n, (∀ c : R, r • c = 0) → r = 0)
    (p m : ℕ) (hp : p.Prime) (hm : 0 < m) (hn : n = p ^ m)
    (hfull : ∃ a0 : R, addOrderOf a0 = n) :
    ∀ a b : R, a * b = b * a := by
  have hM : ∀ x : R, n • x = 0 := zmod_module_nsmul
  have hstep : ∀ a : R, addOrderOf a ≠ n → p ^ (m - 1) • a = 0 := by
    intro a hne
    have hdvd : addOrderOf a ∣ n :=
      addOrderOf_dvd_iff_nsmul_eq_zero.mpr (hM a)
    rw [hn] at hdvd
    obtain ⟨j, hjle, hj⟩ := (Nat.dvd_prime_pow hp).mp hdvd
    have hjne : j ≠ m := by
      intro hjm
      apply hne
      rw [hj, hjm, ← hn]
    have hjlt : j < m := Nat.lt_of_le_of_ne hjle hjne
    have hpow : p ^ j ∣ p ^ (m - 1) :=
      pow_dvd_pow p (Nat.le_pred_of_lt hjlt)
    rw [← hj] at hpow
    exact (addOrderOf_dvd_iff_nsmul_eq_zero).mp hpow
  obtain ⟨a0, ha0ord⟩ := hfull
  have hxcentral : ∀ b : R, a0 * b = b * a0 :=
    central_of_exists_hom_one h hfaithful
      (exists_zmod_hom_apply_one hM (hM a0) ha0ord)
  have hnotdvd : ¬ p ^ m ∣ p ^ (m - 1) := by
    intro hdiv
    have hle := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp hdiv
    have hlt : m - 1 < m := Nat.sub_lt hm (by norm_num)
    exact (not_le_of_gt hlt) hle
  intro a b
  by_cases haord : addOrderOf a = n
  · exact central_of_exists_hom_one h hfaithful
      (exists_zmod_hom_apply_one hM (hM a) haord) b
  · have hpa : p ^ (m - 1) • a = 0 := hstep a haord
    have hyord : addOrderOf (a - a0) = n := by
      have hyn : n • (a - a0) = 0 := by
        rw [nsmul_sub, hM a, hM a0, sub_self]
      have hdvd : addOrderOf (a - a0) ∣ n :=
        addOrderOf_dvd_iff_nsmul_eq_zero.mpr hyn
      rw [hn] at hdvd
      obtain ⟨j, hjle, hj⟩ := (Nat.dvd_prime_pow hp).mp hdvd
      have hjm : j = m := by
        by_contra hne
        have hjlt : j < m := Nat.lt_of_le_of_ne hjle hne
        have hpow : p ^ j ∣ p ^ (m - 1) :=
          pow_dvd_pow p (Nat.le_pred_of_lt hjlt)
        have hzero : p ^ (m - 1) • (a - a0) = 0 := by
          rw [← hj] at hpow
          exact (addOrderOf_dvd_iff_nsmul_eq_zero).mp hpow
        rw [nsmul_sub, hpa] at hzero
        have hz0 : p ^ (m - 1) • a0 = 0 := by
          have hneg : -(p ^ (m - 1) • a0) = 0 := by simpa using hzero
          exact neg_eq_zero.mp hneg
        have hdiv' : addOrderOf a0 ∣ p ^ (m - 1) :=
          (addOrderOf_dvd_iff_nsmul_eq_zero).mpr hz0
        rw [ha0ord, hn] at hdiv'
        exact hnotdvd hdiv'
      rw [hj, hjm, ← hn]
    have hycentral : ∀ c : R, (a - a0) * c = c * (a - a0) :=
      central_of_exists_hom_one h hfaithful
        (exists_zmod_hom_apply_one hM (hM (a - a0)) hyord)
    have hsum : a0 + (a - a0) = a := by abel
    calc
      a * b = (a0 + (a - a0)) * b := congrArg (fun z => z * b) hsum.symm
      _ = a0 * b + (a - a0) * b := add_mul _ _ _
      _ = b * a0 + b * (a - a0) := by rw [hxcentral b, hycentral b]
      _ = b * (a0 + (a - a0)) := (mul_add _ _ _).symm
      _ = b * a := congrArg (fun z => b * z) hsum





variable {e : ℕ} [NeZero e] {R : Type*} [NonUnitalRing R]

lemma faithful_of_minimal_exponent (he : 0 < e)
    (hkills : ∀ x : R, e • x = 0)
    (hmin : ∀ d : ℕ, 0 < d → d < e → ¬ (∀ x : R, d • x = 0)) :
    letI : Module (ZMod e) R := AddCommGroup.zmodModule hkills
    ∀ r : ZMod e, (∀ c : R, r • c = 0) → r = 0 := by
  letI : Module (ZMod e) R := AddCommGroup.zmodModule hkills
  intro r hr
  obtain ⟨k, rfl⟩ := ZMod.intCast_surjective r
  have hkills' : ∀ c : R, k • c = 0 := by
    intro c
    rw [← Int.cast_smul_eq_zsmul (ZMod e) k c]
    exact hr c
  let d : ℕ := Int.gcd (e : ℤ) k
  have hdpos : 0 < d := Int.gcd_pos_of_ne_zero_left k (by exact_mod_cast (Nat.pos_iff_ne_zero.mp he))
  have hdkills : ∀ c : R, d • c = 0 := by
    intro c
    have hbez : (d : ℤ) = (e : ℤ) * (e : ℤ).gcdA k + k * (e : ℤ).gcdB k := by
      simpa [d] using Int.gcd_eq_gcd_ab (e : ℤ) k
    have hz : (e : ℤ) • c = 0 := by
      rw [natCast_zsmul]
      exact hkills c
    have hkz : k • c = 0 := hkills' c
    calc
      d • c = (d : ℤ) • c := by rw [natCast_zsmul]
      _ = ((e : ℤ) * (e : ℤ).gcdA k + k * (e : ℤ).gcdB k) • c := by rw [hbez]
      _ = (e : ℤ).gcdA k • ((e : ℤ) • c) + (e : ℤ).gcdB k • (k • c) := by
        rw [add_zsmul, mul_zsmul, mul_zsmul]
        rw [smul_comm (e : ℤ), smul_comm k]
      _ = 0 := by rw [hz, hkz, smul_zero, smul_zero, add_zero]
  have hde : d = e := by
    apply le_antisymm
    · exact Nat.le_of_dvd he (Int.ofNat_dvd.mp (Int.gcd_dvd_left (e : ℤ) k))
    · by_contra hnot
      exact hmin d hdpos (Nat.lt_of_not_le hnot) hdkills
  have hdk : (e : ℤ) ∣ k := by
    have hdr : (d : ℤ) ∣ k := Int.gcd_dvd_right (e : ℤ) k
    simpa [hde] using hdr
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd k e).mpr hdk





/-- Prime-power bounded exponent case, without assuming faithfulness or the
existence of an element of maximal order: pass to the minimal killing exponent. -/
theorem commutative_of_killed_prime_power (p m : ℕ) (hp : p.Prime) (hm : 0 < m)
    {R : Type*} [NonUnitalRing R] (h : BalancedTensorIdentity R)
    (hkills : ∀ x : R, p ^ m • x = 0) :
    ∀ a b : R, a * b = b * a := by
  classical
  let P : ℕ → Prop := fun k => 0 < k ∧ ∀ x : R, k • x = 0
  have hex : ∃ k, P k := ⟨p ^ m, pow_pos hp.pos m, hkills⟩
  let e := Nat.find hex
  have hepos : 0 < e := (Nat.find_spec hex).1
  have hekills : ∀ x : R, e • x = 0 := (Nat.find_spec hex).2
  have hmin : ∀ d : ℕ, 0 < d → d < e → ¬ (∀ x : R, d • x = 0) := by
    intro d hdpos hdlt hdkill
    exact Nat.find_min hex hdlt ⟨hdpos, hdkill⟩
  have hedvd : e ∣ p ^ m := by
    by_contra hndvd
    have hmodne : p ^ m % e ≠ 0 := fun hzero => hndvd (Nat.dvd_of_mod_eq_zero hzero)
    have hmodpos : 0 < p ^ m % e := Nat.pos_of_ne_zero hmodne
    have hmodlt : p ^ m % e < e := Nat.mod_lt _ hepos
    apply hmin (p ^ m % e) hmodpos hmodlt
    intro x
    have hsum : ((p ^ m / e) * e + p ^ m % e) • x = p ^ m • x := by
      rw [mul_comm (p ^ m / e) e, Nat.div_add_mod]
    rw [add_nsmul] at hsum
    have hterm : ((p ^ m / e) * e) • x = 0 := by
      rw [mul_nsmul', hekills x, nsmul_zero]
    rw [hterm, zero_add, hkills x] at hsum
    exact hsum
  obtain ⟨m', hm'le, hepow⟩ := (Nat.dvd_prime_pow hp).mp hedvd
  haveI : NeZero e := ⟨Nat.pos_iff_ne_zero.mp hepos⟩
  rcases Nat.eq_zero_or_pos m' with hm'0 | hm'pos
  · -- e = 1, so R is the zero ring
    have he1 : e = 1 := by rw [hepow, hm'0, pow_zero]
    have hzeroR : ∀ x : R, x = 0 := by
      intro x
      have hx := hekills x
      rw [he1, one_nsmul] at hx
      exact hx
    intro a b
    rw [hzeroR a, zero_mul, mul_zero]
  · letI : Module (ZMod e) R := AddCommGroup.zmodModule hekills
    have hfaithful : ∀ r : ZMod e, (∀ c : R, r • c = 0) → r = 0 :=
      faithful_of_minimal_exponent hepos hekills hmin
    have hfull : ∃ a0 : R, addOrderOf a0 = e := by
      by_contra hnone
      have hnone' : ∀ a0 : R, addOrderOf a0 ≠ e := by
        intro a0 hord
        exact hnone ⟨a0, hord⟩
      have hkillprev : ∀ x : R, p ^ (m' - 1) • x = 0 := by
        intro x
        have hdvd : addOrderOf x ∣ e :=
          addOrderOf_dvd_iff_nsmul_eq_zero.mpr (hekills x)
        rw [hepow] at hdvd
        obtain ⟨j, hjle, hj⟩ := (Nat.dvd_prime_pow hp).mp hdvd
        have hjne : j ≠ m' := by
          intro hjm
          exact hnone' x (by rw [hj, hjm, hepow])
        have hjlt : j < m' := Nat.lt_of_le_of_ne hjle hjne
        have hdiv : p ^ j ∣ p ^ (m' - 1) :=
          pow_dvd_pow p (Nat.le_pred_of_lt hjlt)
        rw [← hj] at hdiv
        exact (addOrderOf_dvd_iff_nsmul_eq_zero).mp hdiv
      have hprevlt : p ^ (m' - 1) < e := by
        rw [hepow]
        have hpredlt : m' - 1 < m' := Nat.sub_lt hm'pos (by norm_num)
        exact Nat.pow_lt_pow_right hp.one_lt hpredlt
      exact hmin (p ^ (m' - 1)) (pow_pos hp.pos _) hprevlt hkillprev
    exact commutative_of_balanced_prime_power h hfaithful p m' hp hm'pos hepow hfull





variable {R : Type*} [NonUnitalRing R]

lemma nsmul_mul_left_eq' (n : ℕ) (x y : R) : n • (x * y) = x * (n • y) := by
  induction n with
  | zero => simp
  | succ n ih =>
      calc
        (n + 1) • (x * y) = n • (x * y) + x * y := succ_nsmul _ n
        _ = x * (n • y) + x * y := by rw [ih]
        _ = x * (n • y + y) := by rw [mul_add]
        _ = x * ((n + 1) • y) := by rw [succ_nsmul]

lemma nsmul_mul_right_eq' (n : ℕ) (x y : R) : n • (x * y) = (n • x) * y := by
  induction n with
  | zero => simp
  | succ n ih =>
      calc
        (n + 1) • (x * y) = n • (x * y) + x * y := succ_nsmul _ n
        _ = (n • x) * y + x * y := by rw [ih]
        _ = (n • x + x) * y := by rw [add_mul]
        _ = ((n + 1) • x) * y := by rw [succ_nsmul]

lemma zsmul_mul_left_eq' (k : ℤ) (x y : R) : (k • x) * y = k • (x * y) := by
  cases k with
  | ofNat n =>
      change ((n : ℤ) • x) * y = (n : ℤ) • (x * y)
      rw [natCast_zsmul, natCast_zsmul]
      exact (nsmul_mul_right_eq' n x y).symm
  | negSucc n =>
      rw [negSucc_zsmul, negSucc_zsmul, neg_mul, nsmul_mul_right_eq']

lemma zsmul_mul_right_eq' (k : ℤ) (x y : R) : x * (k • y) = k • (x * y) := by
  cases k with
  | ofNat n =>
      change x * ((n : ℤ) • y) = (n : ℤ) • (x * y)
      rw [natCast_zsmul, natCast_zsmul]
      exact (nsmul_mul_left_eq' n x y).symm
  | negSucc n =>
      rw [negSucc_zsmul, negSucc_zsmul, mul_neg, nsmul_mul_left_eq']

/-- The ideal of elements killed by multiplication by the natural number `a`. -/
noncomputable def kerIdeal (a : ℕ) : TwoSidedIdeal R :=
  TwoSidedIdeal.mk' {x : R | a • x = 0}
    (by simp)
    (fun {x y} hx hy => by
      change a • (x + y) = 0
      rw [nsmul_add, hx, hy, add_zero])
    (fun {x} hx => by
      change a • (-x) = 0
      rw [neg_nsmul, hx, neg_zero])
    (fun {x y} hy => by
      change a • (x * y) = 0
      rw [nsmul_mul_left_eq', hy, mul_zero])
    (fun {x y} hx => by
      change a • (x * y) = 0
      rw [nsmul_mul_right_eq', hx, zero_mul])

@[simp] lemma mem_kerIdeal (a : ℕ) (x : R) :
    x ∈ kerIdeal a ↔ a • x = 0 := by
  rw [kerIdeal, TwoSidedIdeal.mem_mk']
  exact Iff.rfl





variable {R : Type*} [NonUnitalRing R]

lemma natCast_mul_zsmul_ker {a b : ℕ} {x : R}
    (hN : ∀ z : R, (a * b) • z = 0) (v : ℤ) :
    (v * (b : ℤ)) • x ∈ kerIdeal (a := a) := by
  rw [mem_kerIdeal]
  rw [← natCast_zsmul]
  have hmul : (a : ℤ) • ((v * (b : ℤ)) • x) =
      ((a : ℤ) * (v * (b : ℤ))) • x := by
    rw [← mul_zsmul]
  rw [hmul]
  have hcoef : (a : ℤ) * (v * (b : ℤ)) = v * ((a * b : ℕ) : ℤ) := by
    push_cast
    ring
  rw [hcoef, mul_zsmul, natCast_zsmul, hN x, smul_zero]

lemma natCast_mul_zsmul_ker' {a b : ℕ} {x : R}
    (hN : ∀ z : R, (a * b) • z = 0) (u : ℤ) :
    (u * (a : ℤ)) • x ∈ kerIdeal b := by
  rw [mem_kerIdeal]
  rw [← natCast_zsmul]
  have hmul : (b : ℤ) • ((u * (a : ℤ)) • x) =
      ((b : ℤ) * (u * (a : ℤ))) • x := by
    rw [← mul_zsmul]
  rw [hmul]
  have hcoef : (b : ℤ) * (u * (a : ℤ)) = u * ((a * b : ℕ) : ℤ) := by
    push_cast
    ring
  rw [hcoef, mul_zsmul, natCast_zsmul, hN x, smul_zero]

lemma bezout_gcdA_gcdB {a b : ℕ} (hcop : Nat.Coprime a b) :
    (a : ℤ) * Nat.gcdA a b + (b : ℤ) * Nat.gcdB a b = 1 := by
  have h := Nat.gcd_eq_gcd_ab a b
  rw [hcop.gcd_eq_one] at h
  norm_num at h
  exact h.symm

/-- Decomposition of any element into its `a`-primary and `b`-primary parts
when `a` and `b` are coprime and `a * b` kills the ring. -/
lemma kerIdeal_decomposition {a b : ℕ} (hcop : Nat.Coprime a b)
    (hN : ∀ z : R, (a * b) • z = 0) (x : R) :
    ∃ xa ∈ kerIdeal (a := a), ∃ xb ∈ kerIdeal b, x = xa + xb := by
  let u : ℤ := Nat.gcdA a b
  let v : ℤ := Nat.gcdB a b
  let xa : R := (v * (b : ℤ)) • x
  let xb : R := (u * (a : ℤ)) • x
  have hxa : xa ∈ kerIdeal (a := a) := natCast_mul_zsmul_ker hN v
  have hxb : xb ∈ kerIdeal b := natCast_mul_zsmul_ker' hN u
  refine ⟨xa, hxa, xb, hxb, ?_⟩
  have hbez := bezout_gcdA_gcdB hcop
  have hsum : xa + xb = ((v * (b : ℤ)) + (u * (a : ℤ))) • x := by
    change (v * (b : ℤ)) • x + (u * (a : ℤ)) • x = _
    rw [add_zsmul]
  have hcoef : (v * (b : ℤ)) + (u * (a : ℤ)) = 1 := by
    rw [← hbez]
    ring
  rw [hsum, hcoef]
  exact one_zsmul x |>.symm

lemma kerIdeal_inf_eq_bot {a b : ℕ} (hcop : Nat.Coprime a b)
    {z : R} (hza : z ∈ kerIdeal (a := a)) (hzb : z ∈ kerIdeal b) :
    z = 0 := by
  rw [mem_kerIdeal] at hza hzb
  have hbez := bezout_gcdA_gcdB hcop
  have hz : z = (1 : ℤ) • z := (one_zsmul z).symm
  calc
    z = (1 : ℤ) • z := (one_zsmul z).symm
    _ = ((a : ℤ) * Nat.gcdA a b + (b : ℤ) * Nat.gcdB a b) • z := by rw [hbez]
    _ = (Nat.gcdA a b • ((a : ℤ) • z)) + (Nat.gcdB a b • ((b : ℤ) • z)) := by
      rw [add_zsmul, mul_zsmul', mul_zsmul']
    _ = 0 := by
      have hza' : (a : ℤ) • z = 0 := by
        rw [natCast_zsmul]
        exact hza
      have hzb' : (b : ℤ) • z = 0 := by
        rw [natCast_zsmul]
        exact hzb
      rw [hza', hzb', smul_zero, smul_zero, add_zero]



lemma kerIdeal_mul_eq_zero {R : Type*} [NonUnitalRing R] {a b : ℕ}
    (hcop : Nat.Coprime a b) (hN : ∀ z : R, (a * b) • z = 0)
    {x y : R} (hx : x ∈ kerIdeal a) (hy : y ∈ kerIdeal b) : x * y = 0 := by
  apply kerIdeal_inf_eq_bot hcop (z := x * y)
  · rw [mem_kerIdeal, nsmul_mul_right_eq, (mem_kerIdeal a x).mp hx, zero_mul]
  · rw [mem_kerIdeal, nsmul_mul_left_eq, (mem_kerIdeal b y).mp hy, mul_zero]

noncomputable def projKerIdeal {R : Type*} [NonUnitalRing R] (a b : ℕ)
    (hN : ∀ z : R, (a * b) • z = 0) : R →ₗ[ℤ] kerIdeal (R := R) a where
  toFun x := ⟨(Nat.gcdB a b * (b : ℤ)) • x,
    natCast_mul_zsmul_ker (R := R) (a := a) (b := b) (x := x) hN (Nat.gcdB a b)⟩
  map_add' x y := by
    apply Subtype.ext
    change (Nat.gcdB a b * (b : ℤ)) • (x + y) =
      (Nat.gcdB a b * (b : ℤ)) • x + (Nat.gcdB a b * (b : ℤ)) • y
    rw [smul_add]
  map_smul' k x := by
    apply Subtype.ext
    change (Nat.gcdB a b * (b : ℤ)) • (k • x) =
      k • ((Nat.gcdB a b * (b : ℤ)) • x)
    rw [zsmul_comm]

lemma projKerIdeal_fix {R : Type*} [NonUnitalRing R] {a b : ℕ}
    (hcop : Nat.Coprime a b) (hN : ∀ z : R, (a * b) • z = 0)
    {x : R} (hx : x ∈ kerIdeal a) :
    (projKerIdeal a b hN x).1 = x := by
  change (Nat.gcdB a b * (b : ℤ)) • x = x
  have hza : (a : ℤ) • x = 0 := by
    rw [natCast_zsmul]
    exact (mem_kerIdeal a x).mp hx
  have hbez := bezout_gcdA_gcdB hcop
  have hcoef : Nat.gcdA a b * (a : ℤ) + Nat.gcdB a b * (b : ℤ) = 1 := by
    rw [← hbez]
    ring
  have hfirst : (Nat.gcdA a b * (a : ℤ)) • x = 0 := by
    rw [mul_zsmul', zsmul_comm, hza, smul_zero]
  calc
    (Nat.gcdB a b * (b : ℤ)) • x
        = (Nat.gcdA a b * (a : ℤ)) • x + (Nat.gcdB a b * (b : ℤ)) • x := by
          rw [hfirst, zero_add]
    _ = (Nat.gcdA a b * (a : ℤ) + Nat.gcdB a b * (b : ℤ)) • x :=
          (add_zsmul x _ _).symm
    _ = (1 : ℤ) • x := by rw [hcoef]
    _ = x := one_zsmul x

theorem kerIdeal_balanced {R : Type*} [NonUnitalRing R] {a b : ℕ}
    (h : BalancedTensorIdentity R) (hcop : Nat.Coprime a b)
    (hN : ∀ z : R, (a * b) • z = 0) :
    BalancedTensorIdentity (kerIdeal (R := R) a) := by
  intro x y z
  let PI : R →ₗ[ℤ] kerIdeal (R := R) a := projKerIdeal a b hN
  have hmap := congrArg (TensorProduct.map PI PI) (h x.1 y.1 z.1)
  have hx : PI x.1 = x := Subtype.ext (projKerIdeal_fix hcop hN x.2)
  have hz : PI z.1 = z := Subtype.ext (projKerIdeal_fix hcop hN z.2)
  have hxy : PI (x.1 * y.1) = x * y := by
    apply Subtype.ext
    change (Nat.gcdB a b * (b : ℤ)) • (x.1 * y.1) = x.1 * y.1
    apply projKerIdeal_fix hcop hN
    rw [mem_kerIdeal, nsmul_mul_right_eq, (mem_kerIdeal a x.1).mp x.2, zero_mul]
  have hyz : PI (y.1 * z.1) = y * z := by
    apply Subtype.ext
    change (Nat.gcdB a b * (b : ℤ)) • (y.1 * z.1) = y.1 * z.1
    apply projKerIdeal_fix hcop hN
    rw [mem_kerIdeal, nsmul_mul_right_eq, (mem_kerIdeal a y.1).mp y.2, zero_mul]
  simpa [TensorProduct.map_tmul, hx, hz, hxy, hyz] using hmap

/-- Any bounded-exponent ring satisfying the balanced tensor identity is
commutative, by splitting the exponent into pairwise coprime prime powers. -/
theorem bounded_exponent_commutative : BoundedExponentCommutative.{u} := by
  refine fun S _ hS hexp => ?_
  obtain ⟨N, hNpos, hNkill⟩ := hexp
  have aux : ∀ N : ℕ, 0 < N → ∀ (R : Type u) [NonUnitalRing R],
      BalancedTensorIdentity R → (∀ x : R, N • x = 0) → ∀ x y : R, x * y = y * x := by
    intro N
    refine Nat.strong_induction_on N ?_
    intro n ih hnpos R _ hkillR hall x y
    by_cases hn1 : n = 1
    · subst n
      have hzero : ∀ z : R, z = 0 := by
        intro z
        simpa using hall z
      rw [hzero x, hzero y]
    · let p := Nat.minFac n
      have hp : p.Prime := Nat.minFac_prime hn1
      have hpne1 : p ≠ 1 := hp.ne_one
      obtain ⟨e, m, hpm_not, hnm⟩ :=
        Nat.exists_eq_pow_mul_and_not_dvd (Nat.pos_iff_ne_zero.mp hnpos) p hpne1
      have he_pos : 0 < e := by
        by_contra he0
        have he0' : e = 0 := Nat.eq_zero_of_not_pos he0
        rw [he0', pow_zero, one_mul] at hnm
        have hdvd : p ∣ n := Nat.minFac_dvd n
        rw [hnm] at hdvd
        exact hpm_not hdvd
      have hm_pos : 0 < m := by
        by_contra hm0
        have hm0' : m = 0 := Nat.eq_zero_of_not_pos hm0
        rw [hm0', mul_zero] at hnm
        exact (Nat.pos_iff_ne_zero.mp hnpos) hnm
      by_cases hm1 : m = 1
      · have hnpow : n = p ^ e := by rw [hnm, hm1, mul_one]
        exact commutative_of_killed_prime_power p e hp he_pos hkillR
          (by intro z; rw [← hnpow]; exact hall z) x y
      · let na := p ^ e
        let nb := m
        have hab : na * nb = n := hnm.symm
        have hcop : Nat.Coprime na nb := by
          have hpm : Nat.Coprime p m := (hp.coprime_iff_not_dvd).mpr hpm_not
          exact Nat.Coprime.pow_left e hpm
        have ha_gt1 : 1 < na := by
          have hpow : p ≤ p ^ e := by
            calc p = p ^ 1 := (pow_one p).symm
              _ ≤ p ^ e := Nat.pow_le_pow_right hp.pos he_pos
          exact lt_of_lt_of_le hp.one_lt hpow
        have hb_gt1 : 1 < nb :=
          Nat.lt_of_le_of_ne (Nat.one_le_iff_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hm_pos))
            (Ne.symm hm1)
        have ha_pos : 0 < na := lt_trans Nat.zero_lt_one ha_gt1
        have hb_pos : 0 < nb := lt_trans Nat.zero_lt_one hb_gt1
        have ha_lt : na < n := by
          rw [← hab]
          calc na = na * 1 := (mul_one na).symm
            _ < na * nb := Nat.mul_lt_mul_of_pos_left hb_gt1 ha_pos
        have hb_lt : nb < n := by
          rw [← hab]
          calc nb = 1 * nb := (one_mul nb).symm
            _ < na * nb := Nat.mul_lt_mul_of_pos_right ha_gt1 hb_pos
        have hkillAB : ∀ z : R, (na * nb) • z = 0 := by
          intro z
          rw [hab]
          exact hall z
        have hkillA : ∀ z : kerIdeal (R := R) na, na • z = 0 := by
          intro z
          apply Subtype.ext
          change na • z.1 = 0
          exact (mem_kerIdeal na z.1).mp z.2
        have hkillB : ∀ z : kerIdeal (R := R) nb, nb • z = 0 := by
          intro z
          apply Subtype.ext
          change nb • z.1 = 0
          exact (mem_kerIdeal nb z.1).mp z.2
        have hbalA : BalancedTensorIdentity (kerIdeal (R := R) na) :=
          kerIdeal_balanced hkillR hcop hkillAB
        have hkillBA : ∀ z : R, (nb * na) • z = 0 := by
          intro z
          rw [Nat.mul_comm]
          exact hkillAB z
        have hbalB : BalancedTensorIdentity (kerIdeal (R := R) nb) := by
          have hcop' : Nat.Coprime nb na := Nat.Coprime.symm hcop
          exact kerIdeal_balanced hkillR hcop' hkillBA
        have hcommA : ∀ u v : kerIdeal (R := R) na, u * v = v * u :=
          ih na ha_lt ha_pos (kerIdeal (R := R) na) hbalA hkillA
        have hcommB : ∀ u v : kerIdeal (R := R) nb, u * v = v * u :=
          ih nb hb_lt hb_pos (kerIdeal (R := R) nb) hbalB hkillB
        obtain ⟨x1, hx1, x2, hx2, hx12⟩ := kerIdeal_decomposition hcop hkillAB x
        obtain ⟨y1, hy1, y2, hy2, hy12⟩ := kerIdeal_decomposition hcop hkillAB y
        have hx1y2 : x1 * y2 = 0 := kerIdeal_mul_eq_zero hcop hkillAB hx1 hy2
        have hx2y1 : x2 * y1 = 0 := by
          have hcop' : Nat.Coprime nb na := Nat.Coprime.symm hcop
          exact kerIdeal_mul_eq_zero hcop' hkillBA hx2 hy1
        have hy1x2 : y1 * x2 = 0 := kerIdeal_mul_eq_zero hcop hkillAB hy1 hx2
        have hy2x1 : y2 * x1 = 0 := by
          have hcop' : Nat.Coprime nb na := Nat.Coprime.symm hcop
          exact kerIdeal_mul_eq_zero hcop' hkillBA hy2 hx1
        have h11 : x1 * y1 = y1 * x1 := by
          exact congrArg Subtype.val (hcommA ⟨x1, hx1⟩ ⟨y1, hy1⟩)
        have h22 : x2 * y2 = y2 * x2 := by
          exact congrArg Subtype.val (hcommB ⟨x2, hx2⟩ ⟨y2, hy2⟩)
        rw [hx12, hy12]
        calc
          (x1 + x2) * (y1 + y2)
              = x1 * y1 + x1 * y2 + (x2 * y1 + x2 * y2) := by
                rw [add_mul, mul_add, mul_add]
          _ = x1 * y1 + x2 * y2 := by rw [hx1y2, hx2y1, add_zero, zero_add]
          _ = y1 * x1 + y2 * x2 := by rw [h11, h22]
          _ = y1 * x1 + y1 * x2 + (y2 * x1 + y2 * x2) := by
                rw [hy1x2, hy2x1, add_zero, zero_add]
          _ = (y1 + y2) * (x1 + x2) := by
                rw [add_mul, mul_add, mul_add]
  exact aux N hNpos S hS hNkill

end Bounded

/-- Corollary `cor:finite`, bounded-exponent ring case. -/
theorem cor_finite_bounded {R : Type u} [NonUnitalRing R]
    (h : BalancedTensorIdentity R)
    (hexp : ∃ n : ℕ, 1 ≤ n ∧ ∀ x : R, n • x = 0) :
    ∀ a b : R, a * b = b * a :=
  Bounded.bounded_exponent_commutative.{u} R h hexp


/-! ## Proposition `prop:general-reduction` -/

section GeneralReductionFinal

/-- Proposition `prop:general-reduction` of the paper. -/
theorem prop_general_reduction {R : Type u} [NonUnitalRing R]
    (h : BalancedTensorIdentity R) :
    (∀ a b : R, a * b - b * a ∈ torsionIdeal R) ∧
    (∀ a b : R, ∀ n : ℕ, 1 ≤ n → ∃ y : R, n • y = a * b - b * a) ∧
    ((∀ x : R, x ∈ torsionIdeal R →
        (∀ n : ℕ, 1 ≤ n → ∃ y : R, n • y = x) → x = 0) →
      ∀ a b : R, a * b = b * a) :=
  prop_general_reduction_of_bounded
    (Bounded.bounded_exponent_commutative.{u}) h

/-- The commutator subgroup `[R,R]` is contained in `T(R) ∩ ⋂_{n≥1} nR`. -/
theorem commutatorSubgroup_subset {R : Type u} [NonUnitalRing R]
    (h : BalancedTensorIdentity R) {x : R} (hx : x ∈ commutatorSubgroup R) :
    x ∈ torsionIdeal R ∧ ∀ n : ℕ, 1 ≤ n → ∃ y : R, n • y = x := by
  refine ⟨commutator_mem_torsionIdeal_subgroup h hx, ?_⟩
  have hB := Bounded.bounded_exponent_commutative.{u}
  intro n hn
  unfold commutatorSubgroup at hx
  refine AddSubgroup.closure_induction (p := fun z _ => ∃ y : R, n • y = z) ?_ ?_ ?_ ?_ hx
  · intro z hz
    rcases hz with ⟨⟨a, b⟩, rfl⟩
    exact commutator_mem_nR_of_bounded hB h a b n hn
  · exact ⟨0, by simp⟩
  · intro z w hz hw ihz ihw
    obtain ⟨yz, hyz⟩ := ihz
    obtain ⟨yw, hyw⟩ := ihw
    exact ⟨yz + yw, by rw [nsmul_add, hyz, hyw]⟩
  · intro z hz ih
    obtain ⟨yz, hyz⟩ := ih
    exact ⟨-yz, by rw [neg_nsmul, hyz]⟩

end GeneralReductionFinal

end BalancedTensorRing
end Zpd
