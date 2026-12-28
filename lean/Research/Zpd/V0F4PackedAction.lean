import Research.Zpd.V0F4PackedCode

/-!
# Packed evaluation of the literal `V₀/F₄` action matrices -/

open scoped BigOperators
open Matrix
open Zpd Zpd.FzpdM2
open Zpd.FZPDM2.OrbitDeg4M9

set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Zpd.FZPDM2.V0F4

/-- Sparse columns read directly from a matrix.  The two columns for each
coordinate are scalar multiples by `1` and `ω`. -/
def packedColumnsOfMatrix (M : Matrix (Fin 8) (Fin 8) GF4c) : PackedColumns M where
  col j b := fun r => M r j * (if b then GF4c.omega else 1)
  col_false j := by
    funext r
    rw [Matrix.mulVec_single]
    rfl
  col_true j := by
    funext r
    rw [Matrix.mulVec_single]
    rfl

/-- Packed code of a matrix action, using only direct entries and XORs after
the sparse-column semantics has been established. -/
def packedActionCode (M : Matrix (Fin 8) (Fin 8) GF4c)
    (z : Fin 8 → GF4c) : Nat :=
  packedLinearColumns (packedColumnsOfMatrix M) z

/-- The packed evaluator computes the actual matrix action's packed code. -/
theorem packedActionCode_eq (M : Matrix (Fin 8) (Fin 8) GF4c)
    (z : Fin 8 → GF4c) :
    packedActionCode M z = packedVecCode (M *ᵥ z) := by
  exact packedLinearColumns_eq (packedColumnsOfMatrix M) z

/-- Packed codes of all 144 literal action images. -/
def packedDataOrbitCodeList (z : Fin 8 → GF4c) : List Nat :=
  (List.finRange 144).map (fun i => packedActionCode (v0f4ActionData i) z)

/-- The minimum packed code in the 144-image list. -/
def packedDataOrbitRawMin (z : Fin 8 → GF4c) : WithTop Nat :=
  (packedDataOrbitCodeList z).minimum

/-- The packed action list is the pointwise packed code of the original list. -/
lemma packedDataOrbitCodeList_eq_map (z : Fin 8 → GF4c) :
    packedDataOrbitCodeList z =
      (List.finRange 144).map (fun i => packedVecCode (v0f4ActionData i *ᵥ z)) := by
  unfold packedDataOrbitCodeList
  apply congrArg (fun f : Fin 144 → Nat => (List.finRange 144).map f)
  funext i
  exact packedActionCode_eq (v0f4ActionData i) z

end Zpd.FZPDM2.V0F4

#print axioms Zpd.FZPDM2.V0F4.packedColumnsOfMatrix
#print axioms Zpd.FZPDM2.V0F4.packedActionCode
#print axioms Zpd.FZPDM2.V0F4.packedActionCode_eq
#print axioms Zpd.FZPDM2.V0F4.packedDataOrbitCodeList
#print axioms Zpd.FZPDM2.V0F4.packedDataOrbitRawMin
#print axioms Zpd.FZPDM2.V0F4.packedDataOrbitCodeList_eq_map
