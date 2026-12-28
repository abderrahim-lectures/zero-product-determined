import Research.Zpd.F4LiftP000006
import Research.Zpd.F4LiftRescuedTransport
import Research.Zpd.F2NegTableData1Sliced
import Research.Zpd.FzpdM2TraceZeroOrbitDistinct

/-!
# The rescued class of binary mask `0x000006`

The concrete `F4` positivity certificate for `0x6` is connected to the new
binary-negative certificate. Canonical-mask arithmetic distinguishes this
rescued class from the previously certified `0x3` class, so at least two of
the 35 rescued classes are now proved. No exact rescued count is asserted.
-/

open Matrix
open Zpd Zpd.FzpdM2
open Zpd.FzpdM2.F4Arithmetic

namespace Zpd.FzpdM2.F4LiftCount

open ExamplesF4 ExamplesF4Code F4Arithmetic.F4

/-- The concrete model has characteristic two, checked by finite reduction. -/
local instance f4CharPM6 : CharP F4 2 :=
  (CharP.charP_iff_prime_eq_zero (R := F4) Nat.prime_two).2 (of_decide_eq_true rfl)

/-- The concrete `F₄` mask is the Boolean embedding of canonical binary `0x6`. -/
lemma p000006Alpha_eq_embed : p000006Alpha =
    embedF2 (F := F4) (F2TraceZero.maskCoeff 0x6) := by
  funext j
  fin_cases j <;> rfl

/-- The embedded binary mask `0x000006` is positive over the ledger's
`GaloisField 2 2`, using the complete concrete `F4` certificate. -/
theorem isFZPD4_embed_mask6_galois :
    IsFZPD4 (embedF2 (F := GaloisField 2 2) (F2TraceZero.maskCoeff 0x6)) := by
  let e := F4.ringEquivGaloisField
  have hpos : IsFZPD4 (mapP4c e p000006Alpha) :=
    (isFZPD4_mapP4c_iff e p000006Alpha).mpr isFZPD4_p000006
  rw [p000006Alpha_eq_embed, mapP4c_embedF2] at hpos
  exact hpos

/-- The previously rescued representative `0x3` is the same canonical mask. -/
lemma binaryM3_eq_maskCoeff : binaryM3 = F2TraceZero.maskCoeff 0x3 := by
  funext j
  fin_cases j <;> rfl

/-- The binary negative orbit of canonical mask `0x000006`. -/
def binaryM6NegativeOrbit : BinaryNegative :=
  ⟨Quotient.mk (g4OrbitSetoidPaper (ZMod 2)) (F2TraceZero.maskCoeff 0x6),
    ⟨F2TraceZero.maskCoeff 0x6, rfl,
      Zpd.FZPDM2.F2NegCert.mask6_negative⟩⟩

/-- The negative orbits of `0x3` and `0x6` differ by semantic canonical forms. -/
lemma binaryM3NegativeOrbit_ne_binaryM6NegativeOrbit :
    binaryM3NegativeOrbit ≠ binaryM6NegativeOrbit := by
  intro h
  have hq : Quotient.mk (g4OrbitSetoidPaper (ZMod 2)) (F2TraceZero.maskCoeff 0x3) =
      Quotient.mk (g4OrbitSetoidPaper (ZMod 2)) (F2TraceZero.maskCoeff 0x6) := by
    rw [← binaryM3_eq_maskCoeff]
    exact congrArg Subtype.val h
  have hc := F2TraceZero.canonicalMask_eq_of_quotient_eq hq
  have hm3 : 0x3 ∈ F2TraceZero.negativeMasks := by exact of_decide_eq_true rfl
  have hm6 : 0x6 ∈ F2TraceZero.negativeMasks := by exact of_decide_eq_true rfl
  rw [F2TraceZero.negativeMasks_canonicalMask hm3,
    F2TraceZero.negativeMasks_canonicalMask hm6] at hc
  cases hc

/-- The rescued class of mask `0x000006` over the ledger's `GaloisField 2 2`. -/
def binaryM6RescuedGalois : Rescued (GaloisField 2 2) :=
  ⟨binaryM6NegativeOrbit,
    ⟨F2TraceZero.maskCoeff 0x6, rfl, isFZPD4_embed_mask6_galois⟩⟩

/-- The rescued classes `0x3` and `0x6` are distinct. -/
lemma binaryM3RescuedGalois_ne_binaryM6RescuedGalois :
    binaryM3RescuedGalois ≠ binaryM6RescuedGalois := by
  intro h
  exact binaryM3NegativeOrbit_ne_binaryM6NegativeOrbit (congrArg Subtype.val h)

/-- At least two rescued classes are certified; the exact count 35 remains open. -/
theorem two_le_natCard_rescued_galois :
    2 ≤ Nat.card (Rescued (GaloisField 2 2)) := by
  classical
  letI : Fintype (Rescued (GaloisField 2 2)) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card]
  exact Fintype.one_lt_card_iff_nontrivial.mpr
    ⟨⟨binaryM3RescuedGalois, binaryM6RescuedGalois,
      binaryM3RescuedGalois_ne_binaryM6RescuedGalois⟩⟩

/-- The same lower bound holds in the computable concrete `F4` model. -/
theorem two_le_natCard_rescued_f4 : 2 ≤ Nat.card (Rescued F4) := by
  rw [natCard_rescued_f4_eq_galois]
  exact two_le_natCard_rescued_galois

end Zpd.FzpdM2.F4LiftCount

#print axioms Zpd.FzpdM2.F4LiftCount.f4CharPM6
#print axioms Zpd.FzpdM2.F4LiftCount.p000006Alpha_eq_embed
#print axioms Zpd.FzpdM2.F4LiftCount.isFZPD4_embed_mask6_galois
#print axioms Zpd.FzpdM2.F4LiftCount.binaryM3_eq_maskCoeff
#print axioms Zpd.FzpdM2.F4LiftCount.binaryM6NegativeOrbit
#print axioms Zpd.FzpdM2.F4LiftCount.binaryM3NegativeOrbit_ne_binaryM6NegativeOrbit
#print axioms Zpd.FzpdM2.F4LiftCount.binaryM6RescuedGalois
#print axioms Zpd.FzpdM2.F4LiftCount.binaryM3RescuedGalois_ne_binaryM6RescuedGalois
#print axioms Zpd.FzpdM2.F4LiftCount.two_le_natCard_rescued_galois
#print axioms Zpd.FzpdM2.F4LiftCount.two_le_natCard_rescued_f4
