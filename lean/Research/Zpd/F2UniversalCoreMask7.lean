import Research.Zpd.F2UniversalCoreMask7Assembly
import Research.Zpd.FzpdM2RemainingFinal

/-! Universal-prefix 81-row core certificate and positivity for mask `0x7`. -/

open scoped BigOperators
open Matrix

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000
set_option maxRecDepth 40000

namespace Zpd.FzpdM2.F2UniversalCore.Mask7

open Zpd Zpd.FzpdM2 Zpd.FZPDM2
open Zpd.FZPDM2.Bits4 Zpd.FZPDM2.PaperBits
open Zpd.FzpdM2.CoreNotEnough
open Zpd.FzpdM2.F2UniversalCore

local notation "F2" => ZMod 2

/-- The stored bits decode to `F2TraceZero.maskCoeff 0x7`. -/
lemma coreBits_spec :
    F2TraceZero.maskCoeff 0x7 = coeffOfBits4 (F := F2) coreBits := by
  exact F2TraceZero.maskCoeff_eq_coeffOfBits4 0x7

/-- Every selected coded quadruple is a semantic zero of mask `0x7`. -/
theorem eval4_coreZ (i : Fin 81) :
    eval4 (F2TraceZero.maskCoeff 0x7) (codedMat (coreZ i)) = 0 := by
  have hbit : evalBit4 coreBits (coreBit i) = zeroBit :=
    bitMatEq_true (allFin_spec coreZeroCheck_true i)
  have h := evalP4_coeffOfBits4 (F := F2) coreBits (coreBit i)
  rw [← coreBits_spec, hbit, matBits_zeroBit] at h
  exact h

/-- The full core completion for mask `0x7`. -/
def coreCompletion : CoreCompletion (F2TraceZero.maskCoeff 0x7) where
  Z := coreZ
  minor := coreMinor
  left := coreLeftF
  zero := eval4_coreZ
  minor_def := by
    intro i q
    rfl
  leftInverse := coreLeft_mul_minor

/-- The first 47 rows are definitionally the canonical universal rows. -/
theorem coreZ_prefix (i : Fin 47) : coreZ (universalPrefix i) = universalZ i := by
  fin_cases i <;> rfl

/-- The completion carries the universal 47-row prefix. -/
def universalCoreCompletion : UniversalCoreCompletion (F2TraceZero.maskCoeff 0x7) where
  toCoreCompletion := coreCompletion
  prefixRows := coreZ_prefix

/-- `CoreLemma4` for the odd-sum binary form mask `0x7`. -/
theorem coreLemma4_mask7 : CoreLemma4 (F2TraceZero.maskCoeff 0x7) := by
  exact coreLemma4_of_universalCompletion _ universalCoreCompletion

/-- Mask `0x7` has nonzero coefficient sum. -/
theorem sum4_mask7_ne : sum4 (F2TraceZero.maskCoeff 0x7) ≠ 0 := by
  rw [F2TraceZero.sum4_maskCoeff]
  have hweight : F2TraceZero.maskWeight 0x7 = 3 := by
    rfl
  rw [hweight]
  exact of_decide_eq_true rfl

/-- New unconditional positivity certificate for binary mask `0x7`. -/
theorem isFZPD4_mask7 : IsFZPD4 (F2TraceZero.maskCoeff 0x7) := by
  exact (Zpd.FzpdM2.Final.paper_thm_core_reduction (ZMod 2)
    (F2TraceZero.maskCoeff 0x7) sum4_mask7_ne).mpr coreLemma4_mask7

/-- Positivity transports to every member of the corrected mask-`0x7` orbit. -/
theorem isFZPD4_of_eqvGen_mask7 {α : P4c F2}
    (h : Relation.EqvGen (g4StepPaper F2) α (F2TraceZero.maskCoeff 0x7)) :
    IsFZPD4 α := by
  exact (ExactCountCertificate.isFZPD4_iff_of_eqvGen h).mp isFZPD4_mask7

/-- The same binary form is positive over every characteristic-two field. -/
theorem isFZPD4_embed_mask7 {F : Type*} [Field F] [CharP F 2] :
    IsFZPD4 (embedF2 (F := F) (F2TraceZero.maskCoeff 0x7)) := by
  have hgen2 : IsFZPDGen (coeffP4 (F2TraceZero.maskCoeff 0x7)) :=
    (isFZPD4_iff_isFZPDGen_coeffP4 _).mp isFZPD4_mask7
  letI : Algebra (ZMod 2) F := ZMod.algebra F 2
  have hmono : IsFZPDGen
      (fun σ : Equiv.Perm (Fin 4) =>
        algebraMap (ZMod 2) F (coeffP4 (F2TraceZero.maskCoeff 0x7) σ)) :=
    Zpd.FZPDM2.Monotonicity.statement_monotonicity_proof
      (ZMod 2) F 4 (coeffP4 (F2TraceZero.maskCoeff 0x7)) hgen2
  have hcoeff : (fun σ : Equiv.Perm (Fin 4) =>
      algebraMap (ZMod 2) F (coeffP4 (F2TraceZero.maskCoeff 0x7) σ)) =
      coeffP4 (embedF2 (F := F) (F2TraceZero.maskCoeff 0x7)) := by
    funext σ
    exact algebraMap_coeffP4_eq_embedF2 (F := F)
      (F2TraceZero.maskCoeff 0x7) σ
  rw [hcoeff] at hmono
  exact (isFZPD4_iff_isFZPDGen_coeffP4 _).mpr hmono

#print axioms Zpd.FzpdM2.F2UniversalCore.Mask7.eval4_coreZ
#print axioms Zpd.FzpdM2.F2UniversalCore.Mask7.coreCompletion
#print axioms Zpd.FzpdM2.F2UniversalCore.Mask7.coreZ_prefix
#print axioms Zpd.FzpdM2.F2UniversalCore.Mask7.universalCoreCompletion
#print axioms Zpd.FzpdM2.F2UniversalCore.Mask7.coreLemma4_mask7
#print axioms Zpd.FzpdM2.F2UniversalCore.Mask7.sum4_mask7_ne
#print axioms Zpd.FzpdM2.F2UniversalCore.Mask7.isFZPD4_mask7
#print axioms Zpd.FzpdM2.F2UniversalCore.Mask7.isFZPD4_of_eqvGen_mask7
#print axioms Zpd.FzpdM2.F2UniversalCore.Mask7.isFZPD4_embed_mask7

end Zpd.FzpdM2.F2UniversalCore.Mask7
