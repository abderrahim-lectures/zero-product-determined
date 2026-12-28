import Research.Zpd.V0F4ColumnCheck06

open scoped BigOperators
open Matrix
open Zpd Zpd.FzpdM2
open Zpd.FZPDM2.OrbitDeg4M9

namespace Zpd.FZPDM2.V0F4

/-- Numeric sparse-column checks 72 through 83, indexed uniformly. -/
theorem packedColumnCodeData_check_group06 (j : Fin 12) (r : Fin 8) (b : Bool) :
    packedColumnCodeData ⟨72 + j.val, by omega⟩ r b =
      packedVecCode ((packedColumnsOfMatrix
        (v0f4ActionData ⟨72 + j.val, by omega⟩)).col r b) := by
  have h072 := packedColumnCodeData_check_072
  have h073 := packedColumnCodeData_check_073
  have h074 := packedColumnCodeData_check_074
  have h075 := packedColumnCodeData_check_075
  have h076 := packedColumnCodeData_check_076
  have h077 := packedColumnCodeData_check_077
  have h078 := packedColumnCodeData_check_078
  have h079 := packedColumnCodeData_check_079
  have h080 := packedColumnCodeData_check_080
  have h081 := packedColumnCodeData_check_081
  have h082 := packedColumnCodeData_check_082
  have h083 := packedColumnCodeData_check_083
  fin_cases j <;> first
    | exact h072 r b
    | exact h073 r b
    | exact h074 r b
    | exact h075 r b
    | exact h076 r b
    | exact h077 r b
    | exact h078 r b
    | exact h079 r b
    | exact h080 r b
    | exact h081 r b
    | exact h082 r b
    | exact h083 r b

end Zpd.FZPDM2.V0F4

#print axioms Zpd.FZPDM2.V0F4.packedColumnCodeData_check_group06
