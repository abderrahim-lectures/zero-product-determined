import Research.Zpd.V0F4ColumnCheck00

open scoped BigOperators
open Matrix
open Zpd Zpd.FzpdM2
open Zpd.FZPDM2.OrbitDeg4M9

namespace Zpd.FZPDM2.V0F4

/-- Numeric sparse-column checks 0 through 11, indexed uniformly. -/
theorem packedColumnCodeData_check_group00 (j : Fin 12) (r : Fin 8) (b : Bool) :
    packedColumnCodeData ⟨j.val, by omega⟩ r b =
      packedVecCode ((packedColumnsOfMatrix
        (v0f4ActionData ⟨j.val, by omega⟩)).col r b) := by
  have h000 := packedColumnCodeData_check_000
  have h001 := packedColumnCodeData_check_001
  have h002 := packedColumnCodeData_check_002
  have h003 := packedColumnCodeData_check_003
  have h004 := packedColumnCodeData_check_004
  have h005 := packedColumnCodeData_check_005
  have h006 := packedColumnCodeData_check_006
  have h007 := packedColumnCodeData_check_007
  have h008 := packedColumnCodeData_check_008
  have h009 := packedColumnCodeData_check_009
  have h010 := packedColumnCodeData_check_010
  have h011 := packedColumnCodeData_check_011
  fin_cases j <;> first
    | exact h000 r b
    | exact h001 r b
    | exact h002 r b
    | exact h003 r b
    | exact h004 r b
    | exact h005 r b
    | exact h006 r b
    | exact h007 r b
    | exact h008 r b
    | exact h009 r b
    | exact h010 r b
    | exact h011 r b

end Zpd.FZPDM2.V0F4

#print axioms Zpd.FZPDM2.V0F4.packedColumnCodeData_check_group00
