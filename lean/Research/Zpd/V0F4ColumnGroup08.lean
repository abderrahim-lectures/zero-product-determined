import Research.Zpd.V0F4ColumnCheck08

open scoped BigOperators
open Matrix
open Zpd Zpd.FzpdM2
open Zpd.FZPDM2.OrbitDeg4M9

namespace Zpd.FZPDM2.V0F4

/-- Numeric sparse-column checks 96 through 107, indexed uniformly. -/
theorem packedColumnCodeData_check_group08 (j : Fin 12) (r : Fin 8) (b : Bool) :
    packedColumnCodeData ⟨96 + j.val, by omega⟩ r b =
      packedVecCode ((packedColumnsOfMatrix
        (v0f4ActionData ⟨96 + j.val, by omega⟩)).col r b) := by
  have h096 := packedColumnCodeData_check_096
  have h097 := packedColumnCodeData_check_097
  have h098 := packedColumnCodeData_check_098
  have h099 := packedColumnCodeData_check_099
  have h100 := packedColumnCodeData_check_100
  have h101 := packedColumnCodeData_check_101
  have h102 := packedColumnCodeData_check_102
  have h103 := packedColumnCodeData_check_103
  have h104 := packedColumnCodeData_check_104
  have h105 := packedColumnCodeData_check_105
  have h106 := packedColumnCodeData_check_106
  have h107 := packedColumnCodeData_check_107
  fin_cases j <;> first
    | exact h096 r b
    | exact h097 r b
    | exact h098 r b
    | exact h099 r b
    | exact h100 r b
    | exact h101 r b
    | exact h102 r b
    | exact h103 r b
    | exact h104 r b
    | exact h105 r b
    | exact h106 r b
    | exact h107 r b

end Zpd.FZPDM2.V0F4

#print axioms Zpd.FZPDM2.V0F4.packedColumnCodeData_check_group08
