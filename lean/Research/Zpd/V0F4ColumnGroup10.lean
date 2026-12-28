import Research.Zpd.V0F4ColumnCheck10

open scoped BigOperators
open Matrix
open Zpd Zpd.FzpdM2
open Zpd.FZPDM2.OrbitDeg4M9

namespace Zpd.FZPDM2.V0F4

/-- Numeric sparse-column checks 120 through 131, indexed uniformly. -/
theorem packedColumnCodeData_check_group10 (j : Fin 12) (r : Fin 8) (b : Bool) :
    packedColumnCodeData ⟨120 + j.val, by omega⟩ r b =
      packedVecCode ((packedColumnsOfMatrix
        (v0f4ActionData ⟨120 + j.val, by omega⟩)).col r b) := by
  have h120 := packedColumnCodeData_check_120
  have h121 := packedColumnCodeData_check_121
  have h122 := packedColumnCodeData_check_122
  have h123 := packedColumnCodeData_check_123
  have h124 := packedColumnCodeData_check_124
  have h125 := packedColumnCodeData_check_125
  have h126 := packedColumnCodeData_check_126
  have h127 := packedColumnCodeData_check_127
  have h128 := packedColumnCodeData_check_128
  have h129 := packedColumnCodeData_check_129
  have h130 := packedColumnCodeData_check_130
  have h131 := packedColumnCodeData_check_131
  fin_cases j <;> first
    | exact h120 r b
    | exact h121 r b
    | exact h122 r b
    | exact h123 r b
    | exact h124 r b
    | exact h125 r b
    | exact h126 r b
    | exact h127 r b
    | exact h128 r b
    | exact h129 r b
    | exact h130 r b
    | exact h131 r b

end Zpd.FZPDM2.V0F4

#print axioms Zpd.FZPDM2.V0F4.packedColumnCodeData_check_group10
