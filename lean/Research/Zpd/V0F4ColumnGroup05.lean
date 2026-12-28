import Research.Zpd.V0F4ColumnCheck05

open scoped BigOperators
open Matrix
open Zpd Zpd.FzpdM2
open Zpd.FZPDM2.OrbitDeg4M9

namespace Zpd.FZPDM2.V0F4

/-- Numeric sparse-column checks 60 through 71, indexed uniformly. -/
theorem packedColumnCodeData_check_group05 (j : Fin 12) (r : Fin 8) (b : Bool) :
    packedColumnCodeData ⟨60 + j.val, by omega⟩ r b =
      packedVecCode ((packedColumnsOfMatrix
        (v0f4ActionData ⟨60 + j.val, by omega⟩)).col r b) := by
  have h060 := packedColumnCodeData_check_060
  have h061 := packedColumnCodeData_check_061
  have h062 := packedColumnCodeData_check_062
  have h063 := packedColumnCodeData_check_063
  have h064 := packedColumnCodeData_check_064
  have h065 := packedColumnCodeData_check_065
  have h066 := packedColumnCodeData_check_066
  have h067 := packedColumnCodeData_check_067
  have h068 := packedColumnCodeData_check_068
  have h069 := packedColumnCodeData_check_069
  have h070 := packedColumnCodeData_check_070
  have h071 := packedColumnCodeData_check_071
  fin_cases j <;> first
    | exact h060 r b
    | exact h061 r b
    | exact h062 r b
    | exact h063 r b
    | exact h064 r b
    | exact h065 r b
    | exact h066 r b
    | exact h067 r b
    | exact h068 r b
    | exact h069 r b
    | exact h070 r b
    | exact h071 r b

end Zpd.FZPDM2.V0F4

#print axioms Zpd.FZPDM2.V0F4.packedColumnCodeData_check_group05
