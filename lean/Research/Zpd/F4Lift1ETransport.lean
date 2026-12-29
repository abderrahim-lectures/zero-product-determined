import Research.Zpd.F4Lift1E
import Research.Zpd.F4Lift1EBinary
import Research.Zpd.F4LiftC3Transport

/-!
# A fourth rescued binary quartic: mask `0x1e`

The fresh concrete `F4` positivity certificate and the independently checked
packed binary certificate are connected to the canonical rescued-class type.
Semantic canonical-mask arithmetic distinguishes the new class from `0x3`,
`0x6`, and `0xc3`.  No exact rescued census is asserted.
-/

open Matrix
open Zpd Zpd.FzpdM2
open Zpd.FzpdM2.F4Arithmetic

namespace Zpd.FzpdM2.F4LiftCount

open ExamplesF4 ExamplesF4Code F4Arithmetic.F4

set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000

/-- The concrete model has characteristic two, checked by finite reduction. -/
local instance f4CharP1E : CharP F4 2 :=
  (CharP.charP_iff_prime_eq_zero (R := F4) Nat.prime_two).2 (of_decide_eq_true rfl)

/-- The concrete `F₄` mask is the Boolean embedding of canonical binary `0x1e`. -/
lemma oneEAlpha_eq_embed : oneEAlpha =
    embedF2 (F := F4) (F2TraceZero.maskCoeff 0x1e) := by
  funext j
  fin_cases j <;> rfl

/-- The embedded binary mask `0x1e` is positive over the ledger field. -/
theorem isFZPD4_embed_mask1E_galois :
    IsFZPD4 (embedF2 (F := GaloisField 2 2) (F2TraceZero.maskCoeff 0x1e)) := by
  let e := F4.ringEquivGaloisField
  have hpos : IsFZPD4 (mapP4c e oneEAlpha) :=
    (isFZPD4_mapP4c_iff e oneEAlpha).mpr isFZPD4_oneE
  rw [oneEAlpha_eq_embed, mapP4c_embedF2] at hpos
  exact hpos

/-- The binary negative orbit of canonical mask `0x1e`. -/
def binary1ENegativeOrbit : BinaryNegative :=
  ⟨Quotient.mk (g4OrbitSetoidPaper (ZMod 2)) (F2TraceZero.maskCoeff 0x1e),
    ⟨F2TraceZero.maskCoeff 0x1e, rfl,
      Zpd.FZPDM2.F2NegCert.mask1E_negative⟩⟩

/-- The negative orbits of `0x1e` and `0x3` differ by canonical forms. -/
lemma binary1ENegativeOrbit_ne_binaryM3NegativeOrbit :
    binary1ENegativeOrbit ≠ binaryM3NegativeOrbit := by
  intro h
  have hq : Quotient.mk (g4OrbitSetoidPaper (ZMod 2)) (F2TraceZero.maskCoeff 0x1e) =
      Quotient.mk (g4OrbitSetoidPaper (ZMod 2)) (F2TraceZero.maskCoeff 0x3) := by
    rw [← binaryM3_eq_maskCoeff]
    exact congrArg Subtype.val h
  have hc := F2TraceZero.canonicalMask_eq_of_quotient_eq hq
  have hm1e : 0x1e ∈ F2TraceZero.negativeMasks := by exact of_decide_eq_true rfl
  have hm3 : 0x3 ∈ F2TraceZero.negativeMasks := by exact of_decide_eq_true rfl
  rw [F2TraceZero.negativeMasks_canonicalMask hm1e,
    F2TraceZero.negativeMasks_canonicalMask hm3] at hc
  cases hc

/-- The negative orbits of `0x1e` and `0x6` differ by canonical forms. -/
lemma binary1ENegativeOrbit_ne_binaryM6NegativeOrbit :
    binary1ENegativeOrbit ≠ binaryM6NegativeOrbit := by
  intro h
  have hq : Quotient.mk (g4OrbitSetoidPaper (ZMod 2)) (F2TraceZero.maskCoeff 0x1e) =
      Quotient.mk (g4OrbitSetoidPaper (ZMod 2)) (F2TraceZero.maskCoeff 0x6) :=
    congrArg Subtype.val h
  have hc := F2TraceZero.canonicalMask_eq_of_quotient_eq hq
  have hm1e : 0x1e ∈ F2TraceZero.negativeMasks := by exact of_decide_eq_true rfl
  have hm6 : 0x6 ∈ F2TraceZero.negativeMasks := by exact of_decide_eq_true rfl
  rw [F2TraceZero.negativeMasks_canonicalMask hm1e,
    F2TraceZero.negativeMasks_canonicalMask hm6] at hc
  cases hc

/-- The negative orbits of `0x1e` and `0xc3` differ by canonical forms. -/
lemma binary1ENegativeOrbit_ne_binaryC3NegativeOrbit :
    binary1ENegativeOrbit ≠ binaryC3NegativeOrbit := by
  intro h
  have hq : Quotient.mk (g4OrbitSetoidPaper (ZMod 2)) (F2TraceZero.maskCoeff 0x1e) =
      Quotient.mk (g4OrbitSetoidPaper (ZMod 2)) (F2TraceZero.maskCoeff 0xc3) :=
    congrArg Subtype.val h
  have hc := F2TraceZero.canonicalMask_eq_of_quotient_eq hq
  have hm1e : 0x1e ∈ F2TraceZero.negativeMasks := by exact of_decide_eq_true rfl
  have hmc3 : 0xc3 ∈ F2TraceZero.negativeMasks := by exact of_decide_eq_true rfl
  rw [F2TraceZero.negativeMasks_canonicalMask hm1e,
    F2TraceZero.negativeMasks_canonicalMask hmc3] at hc
  cases hc

/-- The rescued class of mask `0x1e` over the ledger field. -/
def binary1ERescuedGalois : Rescued (GaloisField 2 2) :=
  ⟨binary1ENegativeOrbit,
    ⟨F2TraceZero.maskCoeff 0x1e, rfl, isFZPD4_embed_mask1E_galois⟩⟩

/-- Four explicit rescued representatives, in mask order `0x3`, `0x6`, `0xc3`, `0x1e`. -/
def rescuedFour : Fin 4 → Rescued (GaloisField 2 2) :=
  ![binaryM3RescuedGalois, binaryM6RescuedGalois, binaryC3RescuedGalois,
    binary1ERescuedGalois]

/-- The four explicit rescued representatives are distinct. -/
lemma rescuedFour_injective : Function.Injective rescuedFour := by
  intro i j h
  fin_cases i <;> fin_cases j <;>
    simp only [rescuedFour, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_succ,
      Matrix.cons_val_succ', Matrix.head_cons, Matrix.tail_cons,
      Fin.reduceFinMk] at h
  · rfl
  · exact (binaryM3RescuedGalois_ne_binaryM6RescuedGalois h).elim
  · exact (binaryC3NegativeOrbit_ne_binaryM3NegativeOrbit
      (congrArg Subtype.val h).symm).elim
  · exact (binary1ENegativeOrbit_ne_binaryM3NegativeOrbit
      (congrArg Subtype.val h).symm).elim
  · exact (binaryM3RescuedGalois_ne_binaryM6RescuedGalois h.symm).elim
  · rfl
  · exact (binaryC3NegativeOrbit_ne_binaryM6NegativeOrbit
      (congrArg Subtype.val h).symm).elim
  · exact (binary1ENegativeOrbit_ne_binaryM6NegativeOrbit
      (congrArg Subtype.val h).symm).elim
  · exact (binaryC3NegativeOrbit_ne_binaryM3NegativeOrbit
      (congrArg Subtype.val h)).elim
  · exact (binaryC3NegativeOrbit_ne_binaryM6NegativeOrbit
      (congrArg Subtype.val h)).elim
  · rfl
  · exact (binary1ENegativeOrbit_ne_binaryC3NegativeOrbit
      (congrArg Subtype.val h).symm).elim
  · exact (binary1ENegativeOrbit_ne_binaryM3NegativeOrbit
      (congrArg Subtype.val h)).elim
  · exact (binary1ENegativeOrbit_ne_binaryM6NegativeOrbit
      (congrArg Subtype.val h)).elim
  · exact (binary1ENegativeOrbit_ne_binaryC3NegativeOrbit
      (congrArg Subtype.val h)).elim
  · rfl

/-- At least four rescued classes are certified; the exact count 35 remains open. -/
theorem four_le_natCard_rescued_galois :
    4 ≤ Nat.card (Rescued (GaloisField 2 2)) := by
  have hcard : Nat.card (Fin 4) = 4 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_fin]
  calc
    4 = Nat.card (Fin 4) := hcard.symm
    _ ≤ Nat.card (Rescued (GaloisField 2 2)) :=
      Nat.card_le_card_of_injective rescuedFour rescuedFour_injective

/-- The same lower bound holds in the computable concrete `F4` model. -/
theorem four_le_natCard_rescued_f4 : 4 ≤ Nat.card (Rescued F4) := by
  rw [natCard_rescued_f4_eq_galois]
  exact four_le_natCard_rescued_galois

end Zpd.FzpdM2.F4LiftCount
