import Research.Zpd.FzpdM2StatementsFixes
import Mathlib.Algebra.Field.MinimalAxioms
import Mathlib.FieldTheory.Finite.GaloisField

/-!
# A kernel-computable model of `F₄`

`GaloisField 2 2` is the preferred mathematical field in the paper ledger, but
its splitting-field operations do not reduce in the kernel.  `GF4c` is the same
field on four explicit constructors.  Addition is XOR and multiplication uses
`ω² = ω + 1`.  All field laws are finite kernel checks.  The noncomputable ring
equivalence at the end is used only to transfer proved statements, never to
evaluate field operations.
-/

namespace Zpd.FZPDM2.OrbitDeg4M9

/-- Four elements `0, 1, ω, ω + 1` of the computational model of `F₄`. -/
inductive GF4c : Type
  | zero | one | omega | omegaOne
  deriving DecidableEq, Fintype

namespace GF4c

/-- Addition in characteristic two (bitwise XOR). -/
def add : GF4c → GF4c → GF4c
  | .zero, x => x
  | x, .zero => x
  | .one, .one => .zero
  | .one, .omega => .omegaOne
  | .one, .omegaOne => .omega
  | .omega, .one => .omegaOne
  | .omega, .omega => .zero
  | .omega, .omegaOne => .one
  | .omegaOne, .one => .omega
  | .omegaOne, .omega => .one
  | .omegaOne, .omegaOne => .zero

/-- Multiplication for `ω² = ω + 1`. -/
def mul : GF4c → GF4c → GF4c
  | .zero, _ => .zero
  | _, .zero => .zero
  | .one, x => x
  | x, .one => x
  | .omega, .omega => .omegaOne
  | .omega, .omegaOne => .one
  | .omegaOne, .omega => .one
  | .omegaOne, .omegaOne => .omega

/-- Every element is its own additive inverse. -/
def neg : GF4c → GF4c
  | x => x

/-- Inverse on the three-element unit group. -/
def inv : GF4c → GF4c
  | .zero => .zero
  | .one => .one
  | .omega => .omegaOne
  | .omegaOne => .omega

instance : Zero GF4c := ⟨.zero⟩
instance : One GF4c := ⟨.one⟩
instance : Add GF4c := ⟨add⟩
instance : Mul GF4c := ⟨mul⟩
instance : Neg GF4c := ⟨neg⟩
instance : Inv GF4c := ⟨inv⟩

/-- The four-element model is a field; each law is checked by finite kernel
reduction, with no `native_decide` or new axioms. -/
instance field : Field GF4c :=
  Field.ofMinimalAxioms GF4c
    (by exact of_decide_eq_true rfl)
    (by exact of_decide_eq_true rfl)
    (by exact of_decide_eq_true rfl)
    (by exact of_decide_eq_true rfl)
    (by exact of_decide_eq_true rfl)
    (by exact of_decide_eq_true rfl)
    (by exact of_decide_eq_true rfl)
    (by exact of_decide_eq_true rfl)
    (by exact of_decide_eq_true rfl)
    (by exact ⟨zero, one, of_decide_eq_true rfl⟩)

/-- Characteristic two of the explicit model. -/
instance charP : CharP GF4c 2 :=
  (CharP.charP_iff_prime_eq_zero (R := GF4c) Nat.prime_two).2 (of_decide_eq_true rfl)

/-- The explicit `Fintype` instance sees all four constructors. -/
lemma card : Fintype.card GF4c = 4 := by
  exact of_decide_eq_true rfl

/-- The `Nat.card` form used by `FiniteField.ringEquivOfCardEq`. -/
lemma natCard : Nat.card GF4c = 4 := by
  rw [Nat.card_eq_fintype_card, card]

/-- Noncomputably identify the computational model with the ledger's splitting
field.  Only the existence of this equivalence is noncomputable. -/
noncomputable def ringEquivGaloisField : GF4c ≃+* GaloisField 2 2 := by
  letI : Fintype (GaloisField 2 2) := Fintype.ofFinite (GaloisField 2 2)
  apply FiniteField.ringEquivOfCardEq
  rw [card]
  have h := GaloisField.card 2 2 (by norm_num : 2 ≠ 0)
  rw [Nat.card_eq_fintype_card] at h
  norm_num at h ⊢
  exact h.symm

end GF4c

end Zpd.FZPDM2.OrbitDeg4M9

#print axioms Zpd.FZPDM2.OrbitDeg4M9.GF4c.field
#print axioms Zpd.FZPDM2.OrbitDeg4M9.GF4c.charP
#print axioms Zpd.FZPDM2.OrbitDeg4M9.GF4c.ringEquivGaloisField
