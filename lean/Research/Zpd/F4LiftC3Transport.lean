import Research.Zpd.F4LiftC3
import Research.Zpd.F4LiftM6Transport
import Research.Zpd.F2V0Neg0C3

/-!
# A third rescued binary quartic: mask `0xc3`

The fresh concrete `F4` positivity certificate is connected to the previously
proved binary negativity. Semantic canonical-mask arithmetic distinguishes the
new class from the rescued classes `0x3` and `0x6`.
-/

open Matrix
open Zpd Zpd.FzpdM2
open Zpd.FzpdM2.F4Arithmetic

namespace Zpd.FzpdM2.F4LiftCount

open ExamplesF4 ExamplesF4Code F4Arithmetic.F4

set_option linter.unusedSimpArgs false

/-- The concrete model has characteristic two, checked by finite reduction. -/
local instance f4CharPC3 : CharP F4 2 :=
  (CharP.charP_iff_prime_eq_zero (R := F4) Nat.prime_two).2 (of_decide_eq_true rfl)

/-- The concrete `F₄` mask is the Boolean embedding of canonical binary `0xc3`. -/
lemma c3Alpha_eq_embed : c3Alpha =
    embedF2 (F := F4) (F2TraceZero.maskCoeff 0xc3) := by
  funext j
  fin_cases j <;> rfl

/-- The embedded binary mask `0xc3` is positive over the ledger field. -/
theorem isFZPD4_embed_maskC3_galois :
    IsFZPD4 (embedF2 (F := GaloisField 2 2) (F2TraceZero.maskCoeff 0xc3)) := by
  let e := F4.ringEquivGaloisField
  have hpos : IsFZPD4 (mapP4c e c3Alpha) :=
    (isFZPD4_mapP4c_iff e c3Alpha).mpr isFZPD4_c3
  rw [c3Alpha_eq_embed, mapP4c_embedF2] at hpos
  exact hpos

/-- The binary negative orbit of canonical mask `0xc3`. -/
def binaryC3NegativeOrbit : BinaryNegative :=
  ⟨Quotient.mk (g4OrbitSetoidPaper (ZMod 2)) (F2TraceZero.maskCoeff 0xc3),
    ⟨F2TraceZero.maskCoeff 0xc3, rfl,
      Zpd.FzpdM2.F2V0Negative.Neg0C3.mask_negative⟩⟩

/-- The negative orbits of `0xc3` and `0x3` differ by canonical forms. -/
lemma binaryC3NegativeOrbit_ne_binaryM3NegativeOrbit :
    binaryC3NegativeOrbit ≠ binaryM3NegativeOrbit := by
  intro h
  have hq : Quotient.mk (g4OrbitSetoidPaper (ZMod 2)) (F2TraceZero.maskCoeff 0xc3) =
      Quotient.mk (g4OrbitSetoidPaper (ZMod 2)) (F2TraceZero.maskCoeff 0x3) := by
    rw [← binaryM3_eq_maskCoeff]
    exact congrArg Subtype.val h
  have hc := F2TraceZero.canonicalMask_eq_of_quotient_eq hq
  have hmc3 : 0xc3 ∈ F2TraceZero.negativeMasks := by exact of_decide_eq_true rfl
  have hm3 : 0x3 ∈ F2TraceZero.negativeMasks := by exact of_decide_eq_true rfl
  rw [F2TraceZero.negativeMasks_canonicalMask hmc3,
    F2TraceZero.negativeMasks_canonicalMask hm3] at hc
  cases hc

/-- The negative orbits of `0xc3` and `0x6` differ by canonical forms. -/
lemma binaryC3NegativeOrbit_ne_binaryM6NegativeOrbit :
    binaryC3NegativeOrbit ≠ binaryM6NegativeOrbit := by
  intro h
  have hq : Quotient.mk (g4OrbitSetoidPaper (ZMod 2)) (F2TraceZero.maskCoeff 0xc3) =
      Quotient.mk (g4OrbitSetoidPaper (ZMod 2)) (F2TraceZero.maskCoeff 0x6) :=
    congrArg Subtype.val h
  have hc := F2TraceZero.canonicalMask_eq_of_quotient_eq hq
  have hmc3 : 0xc3 ∈ F2TraceZero.negativeMasks := by exact of_decide_eq_true rfl
  have hm6 : 0x6 ∈ F2TraceZero.negativeMasks := by exact of_decide_eq_true rfl
  rw [F2TraceZero.negativeMasks_canonicalMask hmc3,
    F2TraceZero.negativeMasks_canonicalMask hm6] at hc
  cases hc

/-- The rescued class of mask `0xc3` over the ledger field. -/
def binaryC3RescuedGalois : Rescued (GaloisField 2 2) :=
  ⟨binaryC3NegativeOrbit,
    ⟨F2TraceZero.maskCoeff 0xc3, rfl, isFZPD4_embed_maskC3_galois⟩⟩

/-- The three explicit rescued representatives, in mask order `0x3`, `0x6`, `0xc3`. -/
def rescuedThree : Fin 3 → Rescued (GaloisField 2 2) :=
  ![binaryM3RescuedGalois, binaryM6RescuedGalois, binaryC3RescuedGalois]

/-- The three explicit rescued representatives are distinct. -/
lemma rescuedThree_injective : Function.Injective rescuedThree := by
  intro i j h
  fin_cases i <;> fin_cases j <;>
    simp only [rescuedThree, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_succ, Matrix.cons_val_succ',
      Matrix.head_cons, Matrix.tail_cons, Fin.reduceFinMk] at h
  · rfl
  · exact (binaryM3RescuedGalois_ne_binaryM6RescuedGalois h).elim
  · exact (binaryC3NegativeOrbit_ne_binaryM3NegativeOrbit
      (congrArg Subtype.val h).symm).elim
  · exact (binaryM3RescuedGalois_ne_binaryM6RescuedGalois h.symm).elim
  · rfl
  · exact (binaryC3NegativeOrbit_ne_binaryM6NegativeOrbit
      (congrArg Subtype.val h).symm).elim
  · exact (binaryC3NegativeOrbit_ne_binaryM3NegativeOrbit
      (congrArg Subtype.val h)).elim
  · exact (binaryC3NegativeOrbit_ne_binaryM6NegativeOrbit
      (congrArg Subtype.val h)).elim
  · rfl

/-- At least three rescued classes are certified; the exact count 35 remains open. -/
theorem three_le_natCard_rescued_galois :
    3 ≤ Nat.card (Rescued (GaloisField 2 2)) := by
  have hcard : Nat.card (Fin 3) = 3 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_fin]
  calc
    3 = Nat.card (Fin 3) := hcard.symm
    _ ≤ Nat.card (Rescued (GaloisField 2 2)) :=
      Nat.card_le_card_of_injective rescuedThree rescuedThree_injective

/-- The same lower bound holds in the computable concrete `F4` model. -/
theorem three_le_natCard_rescued_f4 : 3 ≤ Nat.card (Rescued F4) := by
  rw [natCard_rescued_f4_eq_galois]
  exact three_le_natCard_rescued_galois

end Zpd.FzpdM2.F4LiftCount

#print axioms Zpd.FzpdM2.F4LiftCount.f4CharPC3
#print axioms Zpd.FzpdM2.F4LiftCount.c3Alpha_eq_embed
#print axioms Zpd.FzpdM2.F4LiftCount.isFZPD4_embed_maskC3_galois
#print axioms Zpd.FzpdM2.F4LiftCount.binaryC3NegativeOrbit
#print axioms Zpd.FzpdM2.F4LiftCount.binaryC3NegativeOrbit_ne_binaryM3NegativeOrbit
#print axioms Zpd.FzpdM2.F4LiftCount.binaryC3NegativeOrbit_ne_binaryM6NegativeOrbit
#print axioms Zpd.FzpdM2.F4LiftCount.binaryC3RescuedGalois
#print axioms Zpd.FzpdM2.F4LiftCount.rescuedThree
#print axioms Zpd.FzpdM2.F4LiftCount.rescuedThree_injective
#print axioms Zpd.FzpdM2.F4LiftCount.three_le_natCard_rescued_galois
#print axioms Zpd.FzpdM2.F4LiftCount.three_le_natCard_rescued_f4
