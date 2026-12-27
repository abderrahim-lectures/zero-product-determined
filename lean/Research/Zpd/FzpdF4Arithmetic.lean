import Mathlib.Algebra.Field.MinimalAxioms
import Mathlib.FieldTheory.Finite.GaloisField
import Research.Zpd.FzpdM2StatementsFixes
import Research.Zpd.FzpdM2Monotonicity
import Research.Zpd.FzpdM2Support

/-!
# Verified concrete arithmetic for `GaloisField 2 2` and degree-three transport

`GaloisField 2 2` is a splitting field, so it has no computational `Fintype`
instance and `rfl` cannot evaluate its operations.  This module provides a
concrete four-element model `F4` with explicit structure constants, proves
that it is a field, gives a ring isomorphism `F4 ≃+* GaloisField 2 2`, and
transports the paper's degree-three invariants (`IsFZPD3`, `SameG3OrbitPaper`
and `negProjCount3`) along arbitrary ring isomorphisms of fields.

The concrete model is `F_2[X]/(X² + X + 1)`: elements are pairs `(a,b)` with
`a + b ω` and `ω² = ω + 1`; multiplication is
`(a,b)*(c,d) = (ac + bd, ad + bc + bd)`.
-/

open scoped BigOperators

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 800000

namespace Zpd.FzpdM2.F4Arithmetic

/-! ## The concrete four-element field -/

/-- An element `a + b ω` of `F_4 = F_2[ω]/(ω² + ω + 1)`. -/
structure F4 where
  a : ZMod 2
  b : ZMod 2
  deriving DecidableEq, Repr

namespace F4

@[ext] lemma ext {x y : F4} (ha : x.a = y.a) (hb : x.b = y.b) : x = y := by
  cases x; cases y; simp_all

/-- Zero of `F_4`. -/
def zero : F4 := ⟨0, 0⟩
/-- One of `F_4`. -/
def one : F4 := ⟨1, 0⟩
/-- The primitive cube root `ω = 0 + 1·ω`. -/
def omega : F4 := ⟨0, 1⟩

def add (x y : F4) : F4 := ⟨x.a + y.a, x.b + y.b⟩
def mul (x y : F4) : F4 :=
  ⟨x.a * y.a + x.b * y.b, x.a * y.b + x.b * y.a + x.b * y.b⟩
def neg (x : F4) : F4 := ⟨-x.a, -x.b⟩

instance : Zero F4 := ⟨zero⟩
instance : One F4 := ⟨one⟩
instance : Add F4 := ⟨add⟩
instance : Mul F4 := ⟨mul⟩
instance : Neg F4 := ⟨neg⟩

@[simp] lemma zero_a : (0 : F4).a = 0 := rfl
@[simp] lemma zero_b : (0 : F4).b = 0 := rfl
@[simp] lemma one_a : (1 : F4).a = 1 := rfl
@[simp] lemma one_b : (1 : F4).b = 0 := rfl
@[simp] lemma add_a (x y : F4) : (x + y).a = x.a + y.a := rfl
@[simp] lemma add_b (x y : F4) : (x + y).b = x.b + y.b := rfl
@[simp] lemma mul_a (x y : F4) : (x * y).a = x.a * y.a + x.b * y.b := rfl
@[simp] lemma mul_b (x y : F4) : (x * y).b = x.a * y.b + x.b * y.a + x.b * y.b := rfl
@[simp] lemma neg_a (x : F4) : (-x).a = -x.a := rfl
@[simp] lemma neg_b (x : F4) : (-x).b = -x.b := rfl

lemma add_assoc_F4 (x y z : F4) : x + y + z = x + (y + z) := by
  ext <;> simp [add]
  all_goals ring_nf
  all_goals reduce_mod_char!
lemma zero_add_F4 (x : F4) : 0 + x = x := by
  ext <;> simp [add, zero]
lemma neg_add_cancel_F4 (x : F4) : -x + x = 0 := by
  ext <;> simp [add, neg, zero]
  all_goals ring_nf
  all_goals reduce_mod_char!
lemma mul_assoc_F4 (x y z : F4) : x * y * z = x * (y * z) := by
  ext <;> simp [mul]
  all_goals ring_nf
  all_goals reduce_mod_char!
lemma mul_comm_F4 (x y : F4) : x * y = y * x := by
  ext <;> simp [mul]
  all_goals ring_nf
  all_goals reduce_mod_char!
lemma one_mul_F4 (x : F4) : 1 * x = x := by
  ext <;> simp [mul, one]
  all_goals ring_nf
  all_goals reduce_mod_char!
lemma left_distrib_F4 (x y z : F4) : x * (y + z) = x * y + x * z := by
  ext <;> simp [add, mul]
  all_goals ring_nf
  all_goals reduce_mod_char!

/-- Four-element enumeration: every element of `F_4` is `0`, `1`, `ω` or
`ω + 1`. -/
lemma zmod2_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

lemma eq_elements (x : F4) : x = 0 ∨ x = 1 ∨ x = omega ∨ x = omega + 1 := by
  rcases x with ⟨a, b⟩
  have ha : a = 0 ∨ a = 1 := zmod2_eq_zero_or_one a
  have hb : b = 0 ∨ b = 1 := zmod2_eq_zero_or_one b
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inr rfl))

/-- Computable multiplicative inverse. -/
def inv (x : F4) : F4 :=
  if x = omega then omega + 1
  else if x = omega + 1 then omega
  else if x = 1 then 1
  else 0

instance instInvF4 : Inv F4 := ⟨inv⟩

lemma inv_apply (x : F4) : x⁻¹ = inv x := rfl

@[simp] lemma omega_sq : omega * omega = omega + 1 := by
  ext <;> simp [mul, add, omega]
  all_goals ring_nf
  all_goals reduce_mod_char!

lemma mul_inv_cancel_F4 (x : F4) (hx : x ≠ 0) : x * x⁻¹ = 1 := by
  rw [inv_apply]
  unfold inv
  rcases eq_elements x with h | h | h | h
  · exact absurd h hx
  · subst h
    have h1 : (1 : F4) ≠ omega := by
      intro h; have := congrArg F4.b h; simp [one, omega] at this
    have h2 : (1 : F4) ≠ omega + 1 := by
      intro h; have := congrArg F4.b h; simp [one, omega, add] at this
    simp only [if_neg h1, if_neg h2, if_pos rfl]
    ext <;> simp [mul, one, omega]
    all_goals ring_nf
    all_goals reduce_mod_char!
  · subst h
    have h1 : omega ≠ omega + 1 := by
      intro h; have := congrArg F4.a h; simp [omega, add] at this
    simp only [if_pos rfl]
    ext <;> simp [mul, add, omega, one]
    all_goals ring_nf
    all_goals reduce_mod_char!
  · subst h
    have h1 : omega + 1 ≠ omega := by
      intro h; have := congrArg F4.a h; simp [omega, add] at this
    simp only [if_neg h1, if_pos rfl]
    ext <;> simp [mul, add, omega, one]
    all_goals ring_nf
    all_goals reduce_mod_char!

lemma inv_zero_F4 : (0 : F4)⁻¹ = 0 := by
  rw [inv_apply]
  unfold inv
  have h0 : (0 : F4) ≠ omega := by
    intro h; have := congrArg F4.b h; simp [omega] at this
  have h1 : (0 : F4) ≠ omega + 1 := by
    intro h; have := congrArg F4.a h; simp [omega, add] at this
  have h2 : (0 : F4) ≠ 1 := by
    intro h; have := congrArg F4.a h; simp [one] at this
  simp [h0, h1, h2]

lemma exists_pair_ne_F4 : ∃ x y : F4, x ≠ y := by
  refine ⟨1, 0, ?_⟩
  intro h
  have := congrArg F4.a h
  simp [one] at this

/-- The field structure on the concrete model `F_4`. -/
instance : Field F4 :=
  Field.ofMinimalAxioms F4 add_assoc_F4 zero_add_F4 neg_add_cancel_F4
    mul_assoc_F4 mul_comm_F4 one_mul_F4 mul_inv_cancel_F4 inv_zero_F4
    left_distrib_F4 exists_pair_ne_F4

/-! ## Computable enumeration and finite cardinality -/

/-- Equivalence with the product of two copies of `ZMod 2`. -/
def equivProd : F4 ≃ ZMod 2 × ZMod 2 where
  toFun x := (x.a, x.b)
  invFun p := ⟨p.1, p.2⟩
  left_inv x := by cases x; rfl
  right_inv p := by cases p; rfl

instance : Fintype F4 := Fintype.ofEquiv (ZMod 2 × ZMod 2) equivProd.symm

lemma card_F4 : Fintype.card F4 = 4 := by
  rw [Fintype.card_congr equivProd]
  simp [ZMod.card]

/-- Code of an element as a number in `{0,1,2,3}`. -/
def code (x : F4) : Fin 4 :=
  if x = 0 then 0
  else if x = 1 then 1
  else if x = omega then 2
  else 3

/-- Decode a code in `{0,1,2,3}`. -/
def decode : Fin 4 → F4 := ![0, 1, omega, omega + 1]

lemma decode_code (x : F4) : decode (code x) = x := by
  unfold code decode
  rcases eq_elements x with h | h | h | h <;> subst h
  · simp
  · have h10 : (1 : F4) ≠ 0 := by
      intro h; have := congrArg F4.a h; simp [one] at this
    simp [h10]
  · have hw0 : omega ≠ 0 := by
      intro h; have := congrArg F4.b h; simp [omega] at this
    have hw1 : omega ≠ 1 := by
      intro h; have := congrArg F4.b h; simp [omega, one] at this
    simp [hw0, hw1]
  · have hw0 : omega + 1 ≠ 0 := by
      intro h; have := congrArg F4.a h; simp [omega, add] at this
    have hw1 : omega + 1 ≠ 1 := by
      intro h; have := congrArg F4.b h; simp [omega, add, one] at this
    have hw : omega + 1 ≠ omega := by
      intro h; have := congrArg F4.a h; simp [omega, add] at this
    simp [hw0, hw1, hw]

lemma code_decode : ∀ i : Fin 4, code (decode i) = i := by
  intro i
  fin_cases i
  · have h0 : (0 : F4) = 0 := rfl
    simp [decode, code]
  · have h10 : (1 : F4) ≠ 0 := by
      intro h; have := congrArg F4.a h; simp [one] at this
    simp [decode, code, h10]
  · have hw0 : omega ≠ 0 := by
      intro h; have := congrArg F4.b h; simp [omega] at this
    have hw1 : omega ≠ 1 := by
      intro h; have := congrArg F4.b h; simp [omega, one] at this
    simp [decode, code, hw0, hw1]
  · have hw0 : omega + 1 ≠ 0 := by
      intro h; have := congrArg F4.a h; simp [omega, add] at this
    have hw1 : omega + 1 ≠ 1 := by
      intro h; have := congrArg F4.b h; simp [omega, add, one] at this
    have hw : omega + 1 ≠ omega := by
      intro h; have := congrArg F4.a h; simp [omega, add] at this
    simp [decode, code, hw0, hw1, hw]

/-- Computable equivalence between `F_4` and `Fin 4`. -/
def equivFin4 : F4 ≃ Fin 4 where
  toFun := code
  invFun := decode
  left_inv := decode_code
  right_inv := code_decode

/-! ## Code-level reflection of field operations -/

/-- Addition on `Fin 4` codes induced by `decode`. -/
def addCode (i j : Fin 4) : Fin 4 := code (decode i + decode j)
/-- Multiplication on `Fin 4` codes induced by `decode`. -/
def mulCode (i j : Fin 4) : Fin 4 := code (decode i * decode j)
/-- Negation on `Fin 4` codes induced by `decode`. -/
def negCode (i : Fin 4) : Fin 4 := code (-decode i)
/-- Inversion on `Fin 4` codes induced by `decode`. -/
def invCode (i : Fin 4) : Fin 4 := code (decode i)⁻¹

@[simp] lemma decode_zeroCode : decode (0 : Fin 4) = 0 := rfl
@[simp] lemma decode_oneCode : decode (1 : Fin 4) = 1 := rfl
@[simp] lemma decode_addCode (i j : Fin 4) :
    decode (addCode i j) = decode i + decode j :=
  decode_code _
@[simp] lemma decode_mulCode (i j : Fin 4) :
    decode (mulCode i j) = decode i * decode j :=
  decode_code _
@[simp] lemma decode_negCode (i : Fin 4) :
    decode (negCode i) = -decode i :=
  decode_code _
@[simp] lemma decode_invCode (i : Fin 4) :
    decode (invCode i) = (decode i)⁻¹ :=
  decode_code _

/-- Decoding an arithmetic expression built from `addCode`, `mulCode`,
`negCode`, `invCode` evaluates the same expression in `F_4`. -/
lemma decode_addCode_apply (i j : Fin 4) :
    decode (addCode i j) = decode i + decode j := by
  simp only [decode_addCode]

/-! ## Isomorphism with the Mathlib Galois field -/

/-- Ring isomorphism between the concrete model and `GaloisField 2 2`. -/
noncomputable def ringEquivGaloisField : F4 ≃+* GaloisField 2 2 := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  letI : Fintype (GaloisField 2 2) := Fintype.ofFinite _
  refine FiniteField.ringEquivOfCardEq ?_
  rw [card_F4]
  have h := GaloisField.card 2 2 (by norm_num : (2 : ℕ) ≠ 0)
  rw [Nat.card_eq_fintype_card] at h
  norm_num at h
  exact h.symm

/-! ## Transport of degree-three invariants along field isomorphisms -/

section Transport

variable {K L : Type*} [Field K] [Field L]

/-- Entrywise action of a ring isomorphism on degree-three coefficient vectors. -/
def mapP3c (e : K ≃+* L) (α : P3c K) : P3c L := fun i => e (α i)

@[simp] lemma mapP3c_apply (e : K ≃+* L) (α : P3c K) (i : Fin 6) :
    mapP3c e α i = e (α i) := rfl

lemma mapP3c_smul (e : K ≃+* L) (c : K) (α : P3c K) :
    mapP3c e (c • α) = e c • mapP3c e α := by
  funext i; simp [mapP3c]

lemma mapP3c_zero (e : K ≃+* L) : mapP3c e (0 : P3c K) = 0 := by
  funext i; simp [mapP3c]

lemma mapP3c_ne_zero_iff (e : K ≃+* L) (α : P3c K) :
    mapP3c e α ≠ 0 ↔ α ≠ 0 := by
  constructor
  · intro h hα
    apply h
    rw [hα, mapP3c_zero]
  · intro h hmap
    apply h
    funext i
    have hi := congrFun hmap i
    change e (α i) = 0 at hi
    exact e.injective (by simpa using hi)

lemma mapP3c_paperRelabel3 (e : K ≃+* L) (π : Equiv.Perm (Fin 3)) (α : P3c K) :
    mapP3c e (paperRelabel3 π α) = paperRelabel3 π (mapP3c e α) := by
  funext i; rfl

lemma mapP3c_paperRev3 (e : K ≃+* L) (α : P3c K) :
    mapP3c e (paperRev3 α) = paperRev3 (mapP3c e α) := by
  funext i; rfl

lemma coeffP3_mapP3c (e : K ≃+* L) (α : P3c K) :
    coeffP3 (mapP3c e α) = fun σ => e (coeffP3 α σ) := by
  funext σ; rfl

lemma ringEquiv_ne_zero (e : K ≃+* L) {c : K} (hc : c ≠ 0) : e c ≠ 0 := by
  intro h
  apply hc
  apply e.injective
  simpa using h

/-- `IsFZPD3` is invariant under ring isomorphisms of fields. -/
theorem isFZPD3_mapP3c_iff (e : K ≃+* L) (α : P3c K) :
    IsFZPD3 (mapP3c e α) ↔ IsFZPD3 α := by
  unfold IsFZPD3
  rw [coeffP3_mapP3c]
  constructor
  · intro h
    letI : Algebra L K := RingHom.toAlgebra e.symm.toRingHom
    have h2 := Zpd.FZPDM2.Monotonicity.statement_monotonicity_proof L K 3
      (fun σ => e (coeffP3 α σ)) h
    have heq : (fun σ => algebraMap L K (e (coeffP3 α σ))) = coeffP3 α := by
      funext σ
      change e.symm (e (coeffP3 α σ)) = coeffP3 α σ
      exact e.symm_apply_apply _
    rwa [heq] at h2
  · intro h
    letI : Algebra K L := RingHom.toAlgebra e.toRingHom
    have h2 := Zpd.FZPDM2.Monotonicity.statement_monotonicity_proof K L 3
      (coeffP3 α) h
    have heq : (fun σ => algebraMap K L (coeffP3 α σ)) =
        (fun σ => e (coeffP3 α σ)) := by
      funext σ
      change algebraMap K L (coeffP3 α σ) = e (coeffP3 α σ)
      rw [RingHom.algebraMap_toAlgebra]
      rfl
    rwa [heq] at h2

/-- Forward transport of `SameG3OrbitPaper` under a ring isomorphism. -/
lemma sameG3OrbitPaper_mapP3c_imp (e : K ≃+* L) {α β : P3c K}
    (h : SameG3OrbitPaper α β) :
    SameG3OrbitPaper (mapP3c e α) (mapP3c e β) := by
  unfold SameG3OrbitPaper at h ⊢
  induction h with
  | rel x y hstep =>
      rcases hstep with ⟨c, hc, rfl⟩ | ⟨π, rfl⟩ | rfl
      · refine Relation.EqvGen.rel _ _
          (Or.inl ⟨e c, ringEquiv_ne_zero e hc, ?_⟩)
        rw [mapP3c_smul]
      · refine Relation.EqvGen.rel _ _
          (Or.inr (Or.inl ⟨π, ?_⟩))
        rw [mapP3c_paperRelabel3]
      · exact Relation.EqvGen.rel _ _
          (Or.inr (Or.inr (mapP3c_paperRev3 e x)))
  | refl x => exact Relation.EqvGen.refl _
  | symm x y _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans x y z _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2

/-- `SameG3OrbitPaper` is invariant under ring isomorphisms of fields. -/
theorem sameG3OrbitPaper_mapP3c_iff (e : K ≃+* L) (α β : P3c K) :
    SameG3OrbitPaper (mapP3c e α) (mapP3c e β) ↔ SameG3OrbitPaper α β := by
  constructor
  · intro h
    have h' := sameG3OrbitPaper_mapP3c_imp e.symm h
    have hcomp : mapP3c e.symm (mapP3c e α) = α := by
      funext i; exact e.symm_apply_apply (α i)
    have hcomp' : mapP3c e.symm (mapP3c e β) = β := by
      funext i; exact e.symm_apply_apply (β i)
    rwa [hcomp, hcomp'] at h'
  · intro h
    exact sameG3OrbitPaper_mapP3c_imp e h

/-- The projective scaling setoid is transported by `mapP3c`. -/
def projMap (e : K ≃+* L) :
    Quotient (projSetoid3 K) → Quotient (projSetoid3 L) :=
  Quotient.lift (fun α => Quotient.mk (projSetoid3 L) (mapP3c e α))
    (by
      intro α β h
      rcases h with ⟨c, hc, rfl⟩
      apply Quotient.sound
      refine ⟨e c, ringEquiv_ne_zero e hc, ?_⟩
      rw [mapP3c_smul])

lemma projMap_mk (e : K ≃+* L) (α : P3c K) :
    projMap e (Quotient.mk (projSetoid3 K) α) =
      Quotient.mk (projSetoid3 L) (mapP3c e α) := rfl

/-- Bijection of projective quotient types induced by a ring isomorphism. -/
noncomputable def projEquiv (e : K ≃+* L) :
    Quotient (projSetoid3 K) ≃ Quotient (projSetoid3 L) where
  toFun := projMap e
  invFun := projMap e.symm
  left_inv := by
    intro q
    induction q using Quotient.inductionOn with
    | _ α =>
        rw [projMap_mk, projMap_mk]
        apply Quotient.sound
        refine ⟨1, one_ne_zero, ?_⟩
        rw [one_smul]
        funext i
        exact (e.symm_apply_apply (α i)).symm
  right_inv := by
    intro q
    induction q using Quotient.inductionOn with
    | _ β =>
        rw [projMap_mk, projMap_mk]
        apply Quotient.sound
        refine ⟨1, one_ne_zero, ?_⟩
        rw [one_smul]
        funext i
        exact (e.apply_symm_apply (β i)).symm

lemma projEquiv_mk (e : K ≃+* L) (α : P3c K) :
    projEquiv e (Quotient.mk (projSetoid3 K) α) =
      Quotient.mk (projSetoid3 L) (mapP3c e α) := rfl

/-- The number of negative projective points is invariant under ring
isomorphisms of fields. -/
theorem negProjCount3_eq_of_ringEquiv (e : K ≃+* L) :
    negProjCount3 K = negProjCount3 L := by
  refine Nat.card_congr ?_
  refine Equiv.subtypeEquiv (projEquiv e) ?_
  intro x
  constructor
  · rintro ⟨α, hα0, hx, hneg⟩
    refine ⟨mapP3c e α, ?_, ?_, ?_⟩
    · exact (mapP3c_ne_zero_iff e α).mpr hα0
    · rw [← hx, projEquiv_mk]
    · exact fun hpos => hneg ((isFZPD3_mapP3c_iff e α).mp hpos)
  · rintro ⟨β, hβ0, hβx, hneg⟩
    let α : P3c K := mapP3c e.symm β
    have hmap : mapP3c e α = β := by
      funext i
      exact e.apply_symm_apply (β i)
    refine ⟨α, ?_, ?_, ?_⟩
    · intro h0
      apply hβ0
      rw [← hmap, h0, mapP3c_zero]
    · apply (projEquiv e).injective
      rw [projEquiv_mk, hmap]
      exact hβx
    · intro hpos
      apply hneg
      have hpos' : IsFZPD3 (mapP3c e α) := (isFZPD3_mapP3c_iff e α).mpr hpos
      rwa [hmap] at hpos' 

/-! ## Degree-four transport along field isomorphisms -/

/-- Entrywise action of a ring isomorphism on degree-four coefficient vectors. -/
def mapP4c (e : K ≃+* L) (α : P4c K) : P4c L := fun j => e (α j)

@[simp] lemma mapP4c_apply (e : K ≃+* L) (α : P4c K) (j : Fin 24) :
    mapP4c e α j = e (α j) := rfl

lemma mapP4c_add (e : K ≃+* L) (α β : P4c K) :
    mapP4c e (α + β) = mapP4c e α + mapP4c e β := by
  funext j; simp [mapP4c]

lemma mapP4c_smul4 (e : K ≃+* L) (c : K) (α : P4c K) :
    mapP4c e (c • α) = e c • mapP4c e α := by
  funext j; simp [mapP4c]

lemma mapP4c_zero4 (e : K ≃+* L) : mapP4c e (0 : P4c K) = 0 := by
  funext j; simp [mapP4c]

lemma mapP4c_ne_zero4_iff (e : K ≃+* L) (α : P4c K) :
    mapP4c e α ≠ 0 ↔ α ≠ 0 := by
  constructor
  · intro h hα
    apply h
    rw [hα, mapP4c_zero4]
  · intro h hmap
    apply h
    funext j
    have hj := congrFun hmap j
    change e (α j) = 0 at hj
    exact e.injective (by simpa using hj)

lemma coeffP4_mapP4c (e : K ≃+* L) (α : P4c K) :
    coeffP4 (mapP4c e α) = fun σ => e (coeffP4 α σ) := by
  funext σ; rfl

lemma mapP4c_relabel4 (e : K ≃+* L) (π : Equiv.Perm (Fin 4)) (α : P4c K) :
    mapP4c e (relabel4 π α) = relabel4 π (mapP4c e α) := by
  funext j; rfl

lemma mapP4c_rev4 (e : K ≃+* L) (α : P4c K) :
    mapP4c e (rev4 α) = rev4 (mapP4c e α) := by
  funext j; rfl

lemma mapP4c_paperRelabel4 (e : K ≃+* L) (π : Equiv.Perm (Fin 4)) (α : P4c K) :
    mapP4c e (paperRelabel4 π α) = paperRelabel4 π (mapP4c e α) := by
  funext j; rfl

lemma mapP4c_s4Coeff (e : K ≃+* L) :
    mapP4c e (s4Coeff K) = s4Coeff L := by
  funext j
  simp [mapP4c, s4Coeff, Zpd.M2Deg4.s4]

lemma mapP4c_embedF2 (e : K ≃+* L) [CharP K 2] [CharP L 2]
    (α : P4c (ZMod 2)) :
    mapP4c e (embedF2 (F := K) α) = embedF2 (F := L) α := by
  funext j
  by_cases h : α j = 0
  · simp [mapP4c, embedF2, h]
  · simp [mapP4c, embedF2, h]

/-- `IsFZPD4` is invariant under ring isomorphisms of fields. -/
theorem isFZPD4_mapP4c_iff (e : K ≃+* L) (α : P4c K) :
    IsFZPD4 (mapP4c e α) ↔ IsFZPD4 α := by
  rw [isFZPD4_iff_isFZPDGen_coeffP4, isFZPD4_iff_isFZPDGen_coeffP4,
    coeffP4_mapP4c]
  constructor
  · intro h
    letI : Algebra L K := RingHom.toAlgebra e.symm.toRingHom
    have h2 := Zpd.FZPDM2.Monotonicity.statement_monotonicity_proof L K 4
      (fun σ => e (coeffP4 α σ)) h
    have heq : (fun σ => algebraMap L K (e (coeffP4 α σ))) = coeffP4 α := by
      funext σ
      change e.symm (e (coeffP4 α σ)) = coeffP4 α σ
      exact e.symm_apply_apply _
    rwa [heq] at h2
  · intro h
    letI : Algebra K L := RingHom.toAlgebra e.toRingHom
    have h2 := Zpd.FZPDM2.Monotonicity.statement_monotonicity_proof K L 4
      (coeffP4 α) h
    have heq : (fun σ => algebraMap K L (coeffP4 α σ)) =
        (fun σ => e (coeffP4 α σ)) := by
      funext σ
      change algebraMap K L (coeffP4 α σ) = e (coeffP4 α σ)
      rw [RingHom.algebraMap_toAlgebra]
      rfl
    rwa [heq] at h2

/-- Forward transport of the legacy `G_4` orbit relation under a ring iso. -/
lemma sameG4Orbit_mapP4c_imp (e : K ≃+* L) {α β : P4c K}
    (h : Relation.EqvGen (g4Step K) α β) :
    Relation.EqvGen (g4Step L) (mapP4c e α) (mapP4c e β) := by
  induction h with
  | rel x y hstep =>
      rcases hstep with ⟨c, hc, rfl⟩ | ⟨π, rfl⟩ | rfl | rfl
      · refine Relation.EqvGen.rel _ _
          (Or.inl ⟨e c, ringEquiv_ne_zero e hc, ?_⟩)
        rw [mapP4c_smul4]
      · refine Relation.EqvGen.rel _ _
          (Or.inr (Or.inl ⟨π, ?_⟩))
        rw [mapP4c_relabel4]
      · exact Relation.EqvGen.rel _ _
          (Or.inr (Or.inr (Or.inl (mapP4c_rev4 e x))))
      · refine Relation.EqvGen.rel _ _
          (Or.inr (Or.inr (Or.inr ?_)))
        rw [mapP4c_add, mapP4c_s4Coeff]
  | refl x => exact Relation.EqvGen.refl _
  | symm x y _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans x y z _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2

/-- Legacy `G_4` orbit equivalence is invariant under ring isomorphisms. -/
theorem sameG4Orbit_mapP4c_iff (e : K ≃+* L) (α β : P4c K) :
    Relation.EqvGen (g4Step L) (mapP4c e α) (mapP4c e β) ↔
      Relation.EqvGen (g4Step K) α β := by
  constructor
  · intro h
    have h' := sameG4Orbit_mapP4c_imp e.symm h
    have hcomp : mapP4c e.symm (mapP4c e α) = α := by
      funext j; exact e.symm_apply_apply (α j)
    have hcomp' : mapP4c e.symm (mapP4c e β) = β := by
      funext j; exact e.symm_apply_apply (β j)
    rwa [hcomp, hcomp'] at h'
  · intro h
    exact sameG4Orbit_mapP4c_imp e h

/-- Forward transport of the corrected paper `G_4` orbit relation. -/
lemma sameG4OrbitPaper_mapP4c_imp (e : K ≃+* L) {α β : P4c K}
    (h : Relation.EqvGen (g4StepPaper K) α β) :
    Relation.EqvGen (g4StepPaper L) (mapP4c e α) (mapP4c e β) := by
  induction h with
  | rel x y hstep =>
      rcases hstep with ⟨c, hc, rfl⟩ | ⟨π, rfl⟩ | rfl | rfl
      · refine Relation.EqvGen.rel _ _
          (Or.inl ⟨e c, ringEquiv_ne_zero e hc, ?_⟩)
        rw [mapP4c_smul4]
      · refine Relation.EqvGen.rel _ _
          (Or.inr (Or.inl ⟨π, ?_⟩))
        rw [mapP4c_paperRelabel4]
      · exact Relation.EqvGen.rel _ _
          (Or.inr (Or.inr (Or.inl (mapP4c_rev4 e x))))
      · refine Relation.EqvGen.rel _ _
          (Or.inr (Or.inr (Or.inr ?_)))
        rw [mapP4c_add, mapP4c_s4Coeff]
  | refl x => exact Relation.EqvGen.refl _
  | symm x y _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans x y z _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2

/-- Corrected `G_4` orbit equivalence is invariant under ring isomorphisms. -/
theorem sameG4OrbitPaper_mapP4c_iff (e : K ≃+* L) (α β : P4c K) :
    Relation.EqvGen (g4StepPaper L) (mapP4c e α) (mapP4c e β) ↔
      Relation.EqvGen (g4StepPaper K) α β := by
  constructor
  · intro h
    have h' := sameG4OrbitPaper_mapP4c_imp e.symm h
    have hcomp : mapP4c e.symm (mapP4c e α) = α := by
      funext j; exact e.symm_apply_apply (α j)
    have hcomp' : mapP4c e.symm (mapP4c e β) = β := by
      funext j; exact e.symm_apply_apply (β j)
    rwa [hcomp, hcomp'] at h'
  · intro h
    exact sameG4OrbitPaper_mapP4c_imp e h

/-- The ring isomorphism maps the standard polynomial `s_4` to itself. -/
lemma mapP4c_s4Coeff_symm (e : K ≃+* L) :
    mapP4c e.symm (s4Coeff L) = s4Coeff K := by
  simpa using mapP4c_s4Coeff e.symm

/-- `span {s_4}` membership is transported by `mapP4c`. -/
lemma mem_span_s4Coeff_mapP4c_iff (e : K ≃+* L) (α : P4c K) :
    mapP4c e α ∈ Submodule.span L {s4Coeff L} ↔
      α ∈ Submodule.span K {s4Coeff K} := by
  rw [Submodule.mem_span_singleton, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨e.symm c, ?_⟩
    have h := congrArg (mapP4c e.symm) hc
    simp only [mapP4c_smul4, mapP4c_s4Coeff_symm] at h
    have hcomp : mapP4c e.symm (mapP4c e α) = α := by
      funext j; exact e.symm_apply_apply (α j)
    rwa [hcomp] at h
  · rintro ⟨c, hc⟩
    refine ⟨e c, ?_⟩
    have h := congrArg (mapP4c e) hc
    simp only [mapP4c_smul4, mapP4c_s4Coeff] at h
    exact h

/-! ## Transport of the orbit-count quotients -/

/-- Bijection of corrected projective `G_3` quotient types. -/
noncomputable def g3PaperQuotEquiv (e : K ≃+* L) :
    Quotient (Relation.EqvGen.setoid (g3StepPaper K)) ≃
      Quotient (Relation.EqvGen.setoid (g3StepPaper L)) where
  toFun :=
    Quotient.lift (fun α => Quotient.mk _ (mapP3c e α))
      (by
        intro α β h
        exact Quotient.sound (sameG3OrbitPaper_mapP3c_imp e h))
  invFun :=
    Quotient.lift (fun α => Quotient.mk _ (mapP3c e.symm α))
      (by
        intro α β h
        exact Quotient.sound (sameG3OrbitPaper_mapP3c_imp e.symm h))
  left_inv := by
    intro q
    induction q using Quotient.inductionOn with
    | _ α =>
        apply Quotient.sound
        show SameG3OrbitPaper (mapP3c e.symm (mapP3c e α)) α
        have hcomp : mapP3c e.symm (mapP3c e α) = α := by
          funext i; exact e.symm_apply_apply (α i)
        rw [hcomp]
        exact Relation.EqvGen.refl _
  right_inv := by
    intro q
    induction q using Quotient.inductionOn with
    | _ β =>
        apply Quotient.sound
        show SameG3OrbitPaper (mapP3c e (mapP3c e.symm β)) β
        have hcomp : mapP3c e (mapP3c e.symm β) = β := by
          funext i; exact e.apply_symm_apply (β i)
        rw [hcomp]
        exact Relation.EqvGen.refl _

lemma g3PaperQuotEquiv_mk (e : K ≃+* L) (α : P3c K) :
    g3PaperQuotEquiv e (Quotient.mk (Relation.EqvGen.setoid (g3StepPaper K)) α) =
      Quotient.mk (Relation.EqvGen.setoid (g3StepPaper L)) (mapP3c e α) := rfl

/-- The corrected projective `G_3` orbit count is invariant under ring
isomorphisms. -/
theorem g3ProjOrbitCountPaper_eq_of_ringEquiv (e : K ≃+* L) :
    g3ProjOrbitCountPaper K = g3ProjOrbitCountPaper L := by
  refine Nat.card_congr ?_
  refine Equiv.subtypeEquiv (g3PaperQuotEquiv e) ?_
  intro x
  constructor
  · rintro ⟨α, hα0, hαx⟩
    refine ⟨mapP3c e α, (mapP3c_ne_zero_iff e α).mpr hα0, ?_⟩
    rw [← hαx, g3PaperQuotEquiv_mk]
  · rintro ⟨β, hβ0, hβx⟩
    let α : P3c K := mapP3c e.symm β
    have hmap : mapP3c e α = β := by
      funext i; exact e.apply_symm_apply (β i)
    refine ⟨α, ?_, ?_⟩
    · intro h0
      apply hβ0
      rw [← hmap, h0, mapP3c_zero]
    · apply (g3PaperQuotEquiv e).injective
      rw [g3PaperQuotEquiv_mk, hmap]
      exact hβx

/-- Bijection of corrected paper `G_4` quotient types. -/
noncomputable def g4PaperQuotEquiv (e : K ≃+* L) :
    Quotient (g4OrbitSetoidPaper K) ≃ Quotient (g4OrbitSetoidPaper L) where
  toFun :=
    Quotient.lift (fun α => Quotient.mk _ (mapP4c e α))
      (by
        intro α β h
        exact Quotient.sound (sameG4OrbitPaper_mapP4c_imp e h))
  invFun :=
    Quotient.lift (fun α => Quotient.mk _ (mapP4c e.symm α))
      (by
        intro α β h
        exact Quotient.sound (sameG4OrbitPaper_mapP4c_imp e.symm h))
  left_inv := by
    intro q
    induction q using Quotient.inductionOn with
    | _ α =>
        apply Quotient.sound
        show Relation.EqvGen (g4StepPaper K) (mapP4c e.symm (mapP4c e α)) α
        have hcomp : mapP4c e.symm (mapP4c e α) = α := by
          funext j; exact e.symm_apply_apply (α j)
        rw [hcomp]
        exact Relation.EqvGen.refl _
  right_inv := by
    intro q
    induction q using Quotient.inductionOn with
    | _ β =>
        apply Quotient.sound
        show Relation.EqvGen (g4StepPaper L) (mapP4c e (mapP4c e.symm β)) β
        have hcomp : mapP4c e (mapP4c e.symm β) = β := by
          funext j; exact e.apply_symm_apply (β j)
        rw [hcomp]
        exact Relation.EqvGen.refl _

lemma g4PaperQuotEquiv_mk (e : K ≃+* L) (α : P4c K) :
    g4PaperQuotEquiv e (Quotient.mk (g4OrbitSetoidPaper K) α) =
      Quotient.mk (g4OrbitSetoidPaper L) (mapP4c e α) := rfl

/-- The corrected paper `G_4` orbit count is invariant under ring isomorphisms. -/
theorem g4OrbitCountPaper_eq_of_ringEquiv (e : K ≃+* L) :
    g4OrbitCountPaper K = g4OrbitCountPaper L :=
  Nat.card_congr (g4PaperQuotEquiv e)

/-- The corrected paper negative `G_4` orbit count is invariant under ring
isomorphisms. -/
theorem g4NegOrbitCountPaper_eq_of_ringEquiv (e : K ≃+* L) :
    g4NegOrbitCountPaper K = g4NegOrbitCountPaper L := by
  refine Nat.card_congr ?_
  refine Equiv.subtypeEquiv (g4PaperQuotEquiv e) ?_
  intro x
  constructor
  · rintro ⟨α, hαx, hneg⟩
    refine ⟨mapP4c e α, ?_, ?_⟩
    · rw [← hαx, g4PaperQuotEquiv_mk]
    · exact fun hpos => hneg ((isFZPD4_mapP4c_iff e α).mp hpos)
  · rintro ⟨β, hβx, hneg⟩
    let α : P4c K := mapP4c e.symm β
    have hmap : mapP4c e α = β := by
      funext j; exact e.apply_symm_apply (β j)
    refine ⟨α, ?_, ?_⟩
    · apply (g4PaperQuotEquiv e).injective
      rw [g4PaperQuotEquiv_mk, hmap]
      exact hβx
    · intro hpos
      apply hneg
      have hpos' : IsFZPD4 (mapP4c e α) :=
        (isFZPD4_mapP4c_iff e α).mpr hpos
      rwa [hmap] at hpos'

/-- The corrected projective `G_4` orbit count is invariant under ring
isomorphisms. -/
theorem g4ProjOrbitCountPaper_eq_of_ringEquiv (e : K ≃+* L) :
    g4ProjOrbitCountPaper K = g4ProjOrbitCountPaper L := by
  refine Nat.card_congr ?_
  refine Equiv.subtypeEquiv (g4PaperQuotEquiv e) ?_
  intro x
  constructor
  · rintro ⟨α, hαproj, hαx⟩
    refine ⟨mapP4c e α, ?_, ?_⟩
    · intro hmem
      exact hαproj ((mem_span_s4Coeff_mapP4c_iff e α).mp hmem)
    · rw [← hαx, g4PaperQuotEquiv_mk]
  · rintro ⟨β, hβproj, hβx⟩
    let α : P4c K := mapP4c e.symm β
    have hmap : mapP4c e α = β := by
      funext j; exact e.apply_symm_apply (β j)
    refine ⟨α, ?_, ?_⟩
    · intro hmem
      apply hβproj
      rw [← hmap]
      exact (mem_span_s4Coeff_mapP4c_iff e α).mpr hmem
    · apply (g4PaperQuotEquiv e).injective
      rw [g4PaperQuotEquiv_mk, hmap]
      exact hβx

/-- Bijection of legacy `G_4` quotient types. -/
noncomputable def g4QuotEquiv (e : K ≃+* L) :
    Quotient (g4OrbitSetoid K) ≃ Quotient (g4OrbitSetoid L) where
  toFun :=
    Quotient.lift (fun α => Quotient.mk _ (mapP4c e α))
      (by
        intro α β h
        exact Quotient.sound (sameG4Orbit_mapP4c_imp e h))
  invFun :=
    Quotient.lift (fun α => Quotient.mk _ (mapP4c e.symm α))
      (by
        intro α β h
        exact Quotient.sound (sameG4Orbit_mapP4c_imp e.symm h))
  left_inv := by
    intro q
    induction q using Quotient.inductionOn with
    | _ α =>
        apply Quotient.sound
        show Relation.EqvGen (g4Step K) (mapP4c e.symm (mapP4c e α)) α
        have hcomp : mapP4c e.symm (mapP4c e α) = α := by
          funext j; exact e.symm_apply_apply (α j)
        rw [hcomp]
        exact Relation.EqvGen.refl _
  right_inv := by
    intro q
    induction q using Quotient.inductionOn with
    | _ β =>
        apply Quotient.sound
        show Relation.EqvGen (g4Step L) (mapP4c e (mapP4c e.symm β)) β
        have hcomp : mapP4c e (mapP4c e.symm β) = β := by
          funext j; exact e.apply_symm_apply (β j)
        rw [hcomp]
        exact Relation.EqvGen.refl _

lemma g4QuotEquiv_mk (e : K ≃+* L) (α : P4c K) :
    g4QuotEquiv e (Quotient.mk (g4OrbitSetoid K) α) =
      Quotient.mk (g4OrbitSetoid L) (mapP4c e α) := rfl

/-- The legacy `G_4` orbit count is invariant under ring isomorphisms. -/
theorem g4OrbitCount_eq_of_ringEquiv (e : K ≃+* L) :
    g4OrbitCount K = g4OrbitCount L :=
  Nat.card_congr (g4QuotEquiv e)

/-- The legacy negative `G_4` orbit count is invariant under ring
isomorphisms. -/
theorem g4NegOrbitCount_eq_of_ringEquiv (e : K ≃+* L) :
    g4NegOrbitCount K = g4NegOrbitCount L := by
  refine Nat.card_congr ?_
  refine Equiv.subtypeEquiv (g4QuotEquiv e) ?_
  intro x
  constructor
  · rintro ⟨α, hαx, hneg⟩
    refine ⟨mapP4c e α, ?_, ?_⟩
    · rw [← hαx, g4QuotEquiv_mk]
    · exact fun hpos => hneg ((isFZPD4_mapP4c_iff e α).mp hpos)
  · rintro ⟨β, hβx, hneg⟩
    let α : P4c K := mapP4c e.symm β
    have hmap : mapP4c e α = β := by
      funext j; exact e.apply_symm_apply (β j)
    refine ⟨α, ?_, ?_⟩
    · apply (g4QuotEquiv e).injective
      rw [g4QuotEquiv_mk, hmap]
      exact hβx
    · intro hpos
      apply hneg
      have hpos' : IsFZPD4 (mapP4c e α) :=
        (isFZPD4_mapP4c_iff e α).mpr hpos
      rwa [hmap] at hpos'

/-! ## The scalar-blind subspace `V_0` and its orbit counts -/

/-- `mapP4c e` agrees definitionally with `mapCoeff4 e.toRingHom`. -/
lemma mapP4c_eq_mapCoeff4 (e : K ≃+* L) (α : P4c K) :
    mapP4c e α = Zpd.M2Paper.mapCoeff4 e.toRingHom α := by
  funext j
  rfl

lemma mapM2_e_symm_e (e : K ≃+* L) (x : M2 L) :
    Zpd.M2Paper.mapM2 e.toRingHom (Zpd.M2Paper.mapM2 e.symm.toRingHom x) = x := by
  ext i j
  change e (e.symm (x i j)) = x i j
  exact e.apply_symm_apply _

lemma mapM2_e_e_symm (e : K ≃+* L) (x : M2 K) :
    Zpd.M2Paper.mapM2 e.symm.toRingHom (Zpd.M2Paper.mapM2 e.toRingHom x) = x := by
  ext i j
  change e.symm (e (x i j)) = x i j
  exact e.symm_apply_apply _

lemma mapM2_injective (e : K ≃+* L) :
    Function.Injective (Zpd.M2Paper.mapM2 e.toRingHom) := by
  intro x y h
  ext i j
  have hij := congrFun (congrFun h i) j
  change e (x i j) = e (y i j) at hij
  exact e.injective hij

lemma mapM2_fillSlot4 (e : K ≃+* L) (i : Fin 4) (y : Fin 3 → M2 K) :
    (fun k => Zpd.M2Paper.mapM2 e.toRingHom (fillSlot4 i y k)) =
      fillSlot4 i (fun j => Zpd.M2Paper.mapM2 e.toRingHom (y j)) := by
  funext k
  unfold fillSlot4
  by_cases hk : k = i
  · simp only [hk, if_true, I2]
    exact Zpd.M2Paper.mapM2_one e.toRingHom
  · simp [hk]

/-- Base change of a single contraction, with the matrix arguments mapped by `e`. -/
lemma singleContraction4_mapP4c (e : K ≃+* L) (α : P4c K) (i : Fin 4)
    (x : Fin 3 → M2 K) :
    singleContraction4 (mapP4c e α) i (fun j => Zpd.M2Paper.mapM2 e.toRingHom (x j)) =
      Zpd.M2Paper.mapM2 e.toRingHom (singleContraction4 α i x) := by
  rw [mapP4c_eq_mapCoeff4]
  have h := Zpd.M2Paper.evalP4_mapCoeff e.toRingHom α (fillSlot4 i x)
  rw [mapM2_fillSlot4] at h
  simpa only [singleContraction4_eq] using h

/-- The scalar-blind subspace `V_0` is invariant under field isomorphisms. -/
lemma mem_V0Space_mapP4c_iff (e : K ≃+* L) (α : P4c K) :
    mapP4c e α ∈ V0Space L ↔ α ∈ V0Space K := by
  change MemV0 L (mapP4c e α) ↔ MemV0 K α
  constructor
  · intro hL i y
    have h := hL i (fun j => Zpd.M2Paper.mapM2 e.toRingHom (y j))
    rw [singleContraction4_mapP4c] at h
    exact mapM2_injective e (by rw [Zpd.M2Paper.mapM2_zero]; exact h)
  · intro hK i x
    let y : Fin 3 → M2 K := fun j =>
      Zpd.M2Paper.mapM2 e.symm.toRingHom (x j)
    have hx : (fun j => Zpd.M2Paper.mapM2 e.toRingHom (y j)) = x := by
      funext j
      exact mapM2_e_symm_e e (x j)
    rw [← hx, singleContraction4_mapP4c, hK i y]
    exact Zpd.M2Paper.mapM2_zero e.toRingHom

/-- Action of a ring isomorphism on the scalar-blind subspace `V_0`. -/
def mapV0c (e : K ≃+* L) (α : V0Space K) : V0Space L :=
  ⟨mapP4c e α, (mem_V0Space_mapP4c_iff e α).mpr α.2⟩

@[simp] lemma mapV0c_val (e : K ≃+* L) (α : V0Space K) :
    (mapV0c e α : P4c L) = mapP4c e (α : P4c K) := rfl

lemma mapV0c_apply_symm (e : K ≃+* L) (α : V0Space K) :
    mapV0c e.symm (mapV0c e α) = α := by
  apply Subtype.ext
  funext j
  change e.symm (e (α.1 j)) = α.1 j
  exact e.symm_apply_apply _

lemma mapV0c_symm_apply (e : K ≃+* L) (β : V0Space L) :
    mapV0c e (mapV0c e.symm β) = β := by
  apply Subtype.ext
  funext j
  change e (e.symm (β.1 j)) = β.1 j
  exact e.apply_symm_apply _

/-- Bijection of `V_0` subspaces induced by a ring isomorphism. -/
def V0Equiv (e : K ≃+* L) : V0Space K ≃ V0Space L where
  toFun := mapV0c e
  invFun := mapV0c e.symm
  left_inv := mapV0c_apply_symm e
  right_inv := mapV0c_symm_apply e

/-- Forward transport of the legacy `G_4` relation on `V_0`. -/
lemma g4StepV0_mapV0c_imp (e : K ≃+* L) {α β : V0Space K}
    (h : g4StepV0 K α β) : g4StepV0 L (mapV0c e α) (mapV0c e β) := by
  rcases h with ⟨c, hc, hβ⟩ | ⟨π, hβ⟩ | hβ | hβ
  · left
    refine ⟨e c, ringEquiv_ne_zero e hc, ?_⟩
    change mapP4c e β.1 = e c • mapP4c e α.1
    rw [hβ, mapP4c_smul4]
  · right; left
    refine ⟨π, ?_⟩
    change mapP4c e β.1 = relabel4 π (mapP4c e α.1)
    rw [hβ, mapP4c_relabel4]
  · right; right; left
    change mapP4c e β.1 = rev4 (mapP4c e α.1)
    rw [hβ, mapP4c_rev4]
  · right; right; right
    change mapP4c e β.1 = mapP4c e α.1 + s4Coeff L
    rw [hβ, mapP4c_add, mapP4c_s4Coeff]

lemma g4StepV0_mapV0c_iff (e : K ≃+* L) {α β : V0Space K} :
    g4StepV0 L (mapV0c e α) (mapV0c e β) ↔ g4StepV0 K α β := by
  constructor
  · intro h
    have h' := g4StepV0_mapV0c_imp e.symm h
    simpa only [mapV0c_apply_symm] using h'
  · intro h
    exact g4StepV0_mapV0c_imp e h

lemma g4StepV0_eqvGen_mapV0c_imp (e : K ≃+* L) {α β : V0Space K}
    (h : Relation.EqvGen (g4StepV0 K) α β) :
    Relation.EqvGen (g4StepV0 L) (mapV0c e α) (mapV0c e β) := by
  induction h with
  | rel x y hstep => exact Relation.EqvGen.rel _ _ (g4StepV0_mapV0c_imp e hstep)
  | refl x => exact Relation.EqvGen.refl _
  | symm x y _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans x y z _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2

/-- Bijection of legacy `V_0` quotient types. -/
noncomputable def v0QuotEquiv (e : K ≃+* L) :
    Quotient (g4OrbitSetoidV0 K) ≃ Quotient (g4OrbitSetoidV0 L) where
  toFun :=
    Quotient.lift (fun α => Quotient.mk _ (mapV0c e α))
      (by
        intro α β h
        exact Quotient.sound (g4StepV0_eqvGen_mapV0c_imp e h))
  invFun :=
    Quotient.lift (fun α => Quotient.mk _ (mapV0c e.symm α))
      (by
        intro α β h
        exact Quotient.sound (g4StepV0_eqvGen_mapV0c_imp e.symm h))
  left_inv := by
    intro q
    induction q using Quotient.inductionOn with
    | _ α =>
        apply Quotient.sound
        show Relation.EqvGen (g4StepV0 K) (mapV0c e.symm (mapV0c e α)) α
        rw [mapV0c_apply_symm]
        exact Relation.EqvGen.refl _
  right_inv := by
    intro q
    induction q using Quotient.inductionOn with
    | _ β =>
        apply Quotient.sound
        show Relation.EqvGen (g4StepV0 L) (mapV0c e (mapV0c e.symm β)) β
        rw [mapV0c_symm_apply]
        exact Relation.EqvGen.refl _

lemma v0QuotEquiv_mk (e : K ≃+* L) (α : V0Space K) :
    v0QuotEquiv e (Quotient.mk (g4OrbitSetoidV0 K) α) =
      Quotient.mk (g4OrbitSetoidV0 L) (mapV0c e α) := rfl

theorem v0OrbitCount_eq_of_ringEquiv (e : K ≃+* L) :
    v0OrbitCount K = v0OrbitCount L :=
  Nat.card_congr (v0QuotEquiv e)

theorem v0NegOrbitCount_eq_of_ringEquiv (e : K ≃+* L) :
    v0NegOrbitCount K = v0NegOrbitCount L := by
  refine Nat.card_congr ?_
  refine Equiv.subtypeEquiv (v0QuotEquiv e) ?_
  intro x
  constructor
  · rintro ⟨α, hαx, hneg⟩
    refine ⟨mapV0c e α, ?_, ?_⟩
    · rw [← hαx, v0QuotEquiv_mk]
    · intro hpos
      apply hneg
      exact (isFZPD4_mapP4c_iff e (α : P4c K)).mp hpos
  · rintro ⟨β, hβx, hneg⟩
    let α : V0Space K := mapV0c e.symm β
    have hmap : mapV0c e α = β := mapV0c_symm_apply e β
    refine ⟨α, ?_, ?_⟩
    · apply (v0QuotEquiv e).injective
      rw [v0QuotEquiv_mk, hmap]
      exact hβx
    · intro hpos
      apply hneg
      have hpos' : IsFZPD4 (mapV0c e α : P4c L) :=
        (isFZPD4_mapP4c_iff e (α : P4c K)).mpr hpos
      rwa [hmap] at hpos' 

/-- Forward transport of the corrected paper `G_4` relation on `V_0`. -/
lemma g4StepV0Paper_mapV0c_imp (e : K ≃+* L) {α β : V0Space K}
    (h : g4StepV0Paper K α β) : g4StepV0Paper L (mapV0c e α) (mapV0c e β) := by
  rcases h with ⟨c, hc, hβ⟩ | ⟨π, hβ⟩ | hβ | hβ
  · left
    refine ⟨e c, ringEquiv_ne_zero e hc, ?_⟩
    change mapP4c e β.1 = e c • mapP4c e α.1
    rw [hβ, mapP4c_smul4]
  · right; left
    refine ⟨π, ?_⟩
    change mapP4c e β.1 = paperRelabel4 π (mapP4c e α.1)
    rw [hβ, mapP4c_paperRelabel4]
  · right; right; left
    change mapP4c e β.1 = rev4 (mapP4c e α.1)
    rw [hβ, mapP4c_rev4]
  · right; right; right
    change mapP4c e β.1 = mapP4c e α.1 + s4Coeff L
    rw [hβ, mapP4c_add, mapP4c_s4Coeff]

lemma g4StepV0Paper_mapV0c_iff (e : K ≃+* L) {α β : V0Space K} :
    g4StepV0Paper L (mapV0c e α) (mapV0c e β) ↔ g4StepV0Paper K α β := by
  constructor
  · intro h
    have h' := g4StepV0Paper_mapV0c_imp e.symm h
    simpa only [mapV0c_apply_symm] using h'
  · intro h
    exact g4StepV0Paper_mapV0c_imp e h

lemma g4StepV0Paper_eqvGen_mapV0c_imp (e : K ≃+* L) {α β : V0Space K}
    (h : Relation.EqvGen (g4StepV0Paper K) α β) :
    Relation.EqvGen (g4StepV0Paper L) (mapV0c e α) (mapV0c e β) := by
  induction h with
  | rel x y hstep => exact Relation.EqvGen.rel _ _ (g4StepV0Paper_mapV0c_imp e hstep)
  | refl x => exact Relation.EqvGen.refl _
  | symm x y _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans x y z _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2

/-- Bijection of corrected paper `V_0` quotient types. -/
noncomputable def v0PaperQuotEquiv (e : K ≃+* L) :
    Quotient (g4OrbitSetoidV0Paper K) ≃ Quotient (g4OrbitSetoidV0Paper L) where
  toFun :=
    Quotient.lift (fun α => Quotient.mk _ (mapV0c e α))
      (by
        intro α β h
        exact Quotient.sound (g4StepV0Paper_eqvGen_mapV0c_imp e h))
  invFun :=
    Quotient.lift (fun α => Quotient.mk _ (mapV0c e.symm α))
      (by
        intro α β h
        exact Quotient.sound (g4StepV0Paper_eqvGen_mapV0c_imp e.symm h))
  left_inv := by
    intro q
    induction q using Quotient.inductionOn with
    | _ α =>
        apply Quotient.sound
        show Relation.EqvGen (g4StepV0Paper K) (mapV0c e.symm (mapV0c e α)) α
        rw [mapV0c_apply_symm]
        exact Relation.EqvGen.refl _
  right_inv := by
    intro q
    induction q using Quotient.inductionOn with
    | _ β =>
        apply Quotient.sound
        show Relation.EqvGen (g4StepV0Paper L) (mapV0c e (mapV0c e.symm β)) β
        rw [mapV0c_symm_apply]
        exact Relation.EqvGen.refl _

lemma v0PaperQuotEquiv_mk (e : K ≃+* L) (α : V0Space K) :
    v0PaperQuotEquiv e (Quotient.mk (g4OrbitSetoidV0Paper K) α) =
      Quotient.mk (g4OrbitSetoidV0Paper L) (mapV0c e α) := rfl

theorem v0OrbitCountPaper_eq_of_ringEquiv (e : K ≃+* L) :
    v0OrbitCountPaper K = v0OrbitCountPaper L := by
  refine Nat.card_congr ?_
  refine Equiv.subtypeEquiv (v0PaperQuotEquiv e) ?_
  intro x
  constructor
  · rintro ⟨α, hαproj, hαx⟩
    refine ⟨mapV0c e α, ?_, ?_⟩
    · change mapP4c e (α : P4c K) ∉ Submodule.span L {s4Coeff L}
      intro hmem
      exact hαproj ((mem_span_s4Coeff_mapP4c_iff e (α : P4c K)).mp hmem)
    · rw [← hαx, v0PaperQuotEquiv_mk]
  · rintro ⟨β, hβproj, hβx⟩
    let α : V0Space K := mapV0c e.symm β
    have hmap : mapV0c e α = β := mapV0c_symm_apply e β
    refine ⟨α, ?_, ?_⟩
    · intro hmem
      apply hβproj
      have hmem' : mapP4c e (α : P4c K) ∈ Submodule.span L {s4Coeff L} :=
        (mem_span_s4Coeff_mapP4c_iff e (α : P4c K)).mpr hmem
      change (mapV0c e α : P4c L) ∈ Submodule.span L {s4Coeff L} at hmem'
      rw [hmap] at hmem'
      exact hmem'
    · apply (v0PaperQuotEquiv e).injective
      rw [v0PaperQuotEquiv_mk, hmap]
      exact hβx

theorem v0NegOrbitCountPaper_eq_of_ringEquiv (e : K ≃+* L) :
    v0NegOrbitCountPaper K = v0NegOrbitCountPaper L := by
  refine Nat.card_congr ?_
  refine Equiv.subtypeEquiv (v0PaperQuotEquiv e) ?_
  intro x
  constructor
  · rintro ⟨α, hαx, hneg⟩
    refine ⟨mapV0c e α, ?_, ?_⟩
    · rw [← hαx, v0PaperQuotEquiv_mk]
    · intro hpos
      apply hneg
      exact (isFZPD4_mapP4c_iff e (α : P4c K)).mp hpos
  · rintro ⟨β, hβx, hneg⟩
    let α : V0Space K := mapV0c e.symm β
    have hmap : mapV0c e α = β := mapV0c_symm_apply e β
    refine ⟨α, ?_, ?_⟩
    · apply (v0PaperQuotEquiv e).injective
      rw [v0PaperQuotEquiv_mk, hmap]
      exact hβx
    · intro hpos
      apply hneg
      have hpos' : IsFZPD4 (mapV0c e α : P4c L) :=
        (isFZPD4_mapP4c_iff e (α : P4c K)).mpr hpos
      rwa [hmap] at hpos' 

end Transport

/-- The concrete `F_4` model has the same number of negative projective
degree-three forms as `GaloisField 2 2`. -/
theorem negProjCount3_F4_eq_galois :
    negProjCount3 F4 = negProjCount3 (GaloisField 2 2) :=
  negProjCount3_eq_of_ringEquiv ringEquivGaloisField

/-! ## Projective normal forms over `F_4` -/

/-- Normalise a nonzero coefficient vector by scaling its first nonzero
coordinate to `1`. -/
def normalize3 (α : P3c F4) : P3c F4 :=
  if h0 : α 0 ≠ 0 then (α 0)⁻¹ • α
  else if h1 : α 1 ≠ 0 then (α 1)⁻¹ • α
  else if h2 : α 2 ≠ 0 then (α 2)⁻¹ • α
  else if h3 : α 3 ≠ 0 then (α 3)⁻¹ • α
  else if h4 : α 4 ≠ 0 then (α 4)⁻¹ • α
  else if h5 : α 5 ≠ 0 then (α 5)⁻¹ • α
  else 0

lemma normalize3_smul_exists (α : P3c F4) :
    ∃ c : F4, c ≠ 0 ∧ normalize3 α = c • α := by
  unfold normalize3
  by_cases h0 : α 0 ≠ 0
  · refine ⟨(α 0)⁻¹, inv_ne_zero h0, ?_⟩
    rw [dif_pos h0]
  · by_cases h1 : α 1 ≠ 0
    · refine ⟨(α 1)⁻¹, inv_ne_zero h1, ?_⟩
      rw [dif_neg h0, dif_pos h1]
    · by_cases h2 : α 2 ≠ 0
      · refine ⟨(α 2)⁻¹, inv_ne_zero h2, ?_⟩
        rw [dif_neg h0, dif_neg h1, dif_pos h2]
      · by_cases h3 : α 3 ≠ 0
        · refine ⟨(α 3)⁻¹, inv_ne_zero h3, ?_⟩
          rw [dif_neg h0, dif_neg h1, dif_neg h2, dif_pos h3]
        · by_cases h4 : α 4 ≠ 0
          · refine ⟨(α 4)⁻¹, inv_ne_zero h4, ?_⟩
            rw [dif_neg h0, dif_neg h1, dif_neg h2, dif_neg h3, dif_pos h4]
          · by_cases h5 : α 5 ≠ 0
            · refine ⟨(α 5)⁻¹, inv_ne_zero h5, ?_⟩
              rw [dif_neg h0, dif_neg h1, dif_neg h2, dif_neg h3, dif_neg h4,
                dif_pos h5]
            · refine ⟨1, one_ne_zero, ?_⟩
              rw [dif_neg h0, dif_neg h1, dif_neg h2, dif_neg h3, dif_neg h4,
                dif_neg h5, one_smul]
              funext i
              fin_cases i
              · exact (not_not.mp h0).symm
              · exact (not_not.mp h1).symm
              · exact (not_not.mp h2).symm
              · exact (not_not.mp h3).symm
              · exact (not_not.mp h4).symm
              · exact (not_not.mp h5).symm

lemma normalize3_ne_zero {α : P3c F4} (hα : α ≠ 0) :
    normalize3 α ≠ 0 := by
  obtain ⟨c, hc, hnorm⟩ := normalize3_smul_exists α
  intro hzero
  apply hα
  have hcne : c • α = 0 := by rw [← hnorm, hzero]
  calc α = c⁻¹ • (c • α) := by
        rw [smul_smul, inv_mul_cancel₀ hc, one_smul]
    _ = 0 := by rw [hcne, smul_zero]

/-- The normalised representative of a nonzero form has coordinate `1` at
its first nonzero index. -/
lemma normalize3_first_eq_one {α : P3c F4} (hα : α ≠ 0) :
    ∃ i : Fin 6, normalize3 α i = 1 ∧ ∀ j : Fin 6, j < i → α j = 0 := by
  unfold normalize3
  by_cases h0 : α 0 ≠ 0
  · rw [dif_pos h0]
    refine ⟨0, ?_, ?_⟩
    · simp only [Pi.smul_apply, smul_eq_mul]
      exact inv_mul_cancel₀ h0
    · intro j hj; exact absurd hj (Nat.not_lt_zero _)
  · rw [dif_neg h0]
    have h0' : α 0 = 0 := not_not.mp h0
    by_cases h1 : α 1 ≠ 0
    · rw [dif_pos h1]
      refine ⟨1, ?_, ?_⟩
      · simp only [Pi.smul_apply, smul_eq_mul]
        exact inv_mul_cancel₀ h1
      · intro j hj
        fin_cases j
        · exact h0'
        · exact absurd hj (by decide)
        · exact absurd hj (by decide)
        · exact absurd hj (by decide)
        · exact absurd hj (by decide)
        · exact absurd hj (by decide)
    · rw [dif_neg h1]
      have h1' : α 1 = 0 := not_not.mp h1
      by_cases h2 : α 2 ≠ 0
      · rw [dif_pos h2]
        refine ⟨2, ?_, ?_⟩
        · simp only [Pi.smul_apply, smul_eq_mul]
          exact inv_mul_cancel₀ h2
        · intro j hj
          fin_cases j
          · exact h0'
          · exact h1'
          · exact absurd hj (by decide)
          · exact absurd hj (by decide)
          · exact absurd hj (by decide)
          · exact absurd hj (by decide)
      · rw [dif_neg h2]
        have h2' : α 2 = 0 := not_not.mp h2
        by_cases h3 : α 3 ≠ 0
        · rw [dif_pos h3]
          refine ⟨3, ?_, ?_⟩
          · simp only [Pi.smul_apply, smul_eq_mul]
            exact inv_mul_cancel₀ h3
          · intro j hj
            fin_cases j
            · exact h0'
            · exact h1'
            · exact h2'
            · exact absurd hj (by decide)
            · exact absurd hj (by decide)
            · exact absurd hj (by decide)
        · rw [dif_neg h3]
          have h3' : α 3 = 0 := not_not.mp h3
          by_cases h4 : α 4 ≠ 0
          · rw [dif_pos h4]
            refine ⟨4, ?_, ?_⟩
            · simp only [Pi.smul_apply, smul_eq_mul]
              exact inv_mul_cancel₀ h4
            · intro j hj
              fin_cases j
              · exact h0'
              · exact h1'
              · exact h2'
              · exact h3'
              · exact absurd hj (by decide)
              · exact absurd hj (by decide)
          · rw [dif_neg h4]
            have h4' : α 4 = 0 := not_not.mp h4
            by_cases h5 : α 5 ≠ 0
            · rw [dif_pos h5]
              refine ⟨5, ?_, ?_⟩
              · simp only [Pi.smul_apply, smul_eq_mul]
                exact inv_mul_cancel₀ h5
              · intro j hj
                fin_cases j
                · exact h0'
                · exact h1'
                · exact h2'
                · exact h3'
                · exact h4'
                · exact absurd hj (by decide)
            · rw [dif_neg h5]
              exfalso
              apply hα
              funext i
              fin_cases i
              · exact h0'
              · exact h1'
              · exact h2'
              · exact h3'
              · exact h4'
              · exact not_not.mp h5

end F4

end Zpd.FzpdM2.F4Arithmetic
