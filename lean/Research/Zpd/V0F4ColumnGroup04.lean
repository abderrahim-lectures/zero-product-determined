import Research.Zpd.V0F4ColumnCheck04

open scoped BigOperators
open Matrix
open Zpd Zpd.FzpdM2
open Zpd.FZPDM2.OrbitDeg4M9

namespace Zpd.FZPDM2.V0F4

/-- Numeric sparse-column checks 48 through 59, indexed uniformly. -/
theorem packedColumnCodeData_check_group04 (j : Fin 12) (r : Fin 8) (b : Bool) :
    packedColumnCodeData ⟨48 + j.val, by omega⟩ r b =
      packedVecCode ((packedColumnsOfMatrix
        (v0f4ActionData ⟨48 + j.val, by omega⟩)).col r b) := by
  have h048 := packedColumnCodeData_check_048
  have h049 := packedColumnCodeData_check_049
  have h050 := packedColumnCodeData_check_050
  have h051 := packedColumnCodeData_check_051
  have h052 := packedColumnCodeData_check_052
  have h053 := packedColumnCodeData_check_053
  have h054 := packedColumnCodeData_check_054
  have h055 := packedColumnCodeData_check_055
  have h056 := packedColumnCodeData_check_056
  have h057 := packedColumnCodeData_check_057
  have h058 := packedColumnCodeData_check_058
  have h059 := packedColumnCodeData_check_059
  fin_cases j <;> first
    | exact h048 r b
    | exact h049 r b
    | exact h050 r b
    | exact h051 r b
    | exact h052 r b
    | exact h053 r b
    | exact h054 r b
    | exact h055 r b
    | exact h056 r b
    | exact h057 r b
    | exact h058 r b
    | exact h059 r b

end Zpd.FZPDM2.V0F4

#print axioms Zpd.FZPDM2.V0F4.packedColumnCodeData_check_group04
