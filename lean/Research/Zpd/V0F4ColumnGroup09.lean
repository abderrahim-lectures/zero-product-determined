import Research.Zpd.V0F4ColumnCheck09

open scoped BigOperators
open Matrix
open Zpd Zpd.FzpdM2
open Zpd.FZPDM2.OrbitDeg4M9

namespace Zpd.FZPDM2.V0F4

/-- Numeric sparse-column checks 108 through 119, indexed uniformly. -/
theorem packedColumnCodeData_check_group09 (j : Fin 12) (r : Fin 8) (b : Bool) :
    packedColumnCodeData ⟨108 + j.val, by omega⟩ r b =
      packedVecCode ((packedColumnsOfMatrix
        (v0f4ActionData ⟨108 + j.val, by omega⟩)).col r b) := by
  have h108 := packedColumnCodeData_check_108
  have h109 := packedColumnCodeData_check_109
  have h110 := packedColumnCodeData_check_110
  have h111 := packedColumnCodeData_check_111
  have h112 := packedColumnCodeData_check_112
  have h113 := packedColumnCodeData_check_113
  have h114 := packedColumnCodeData_check_114
  have h115 := packedColumnCodeData_check_115
  have h116 := packedColumnCodeData_check_116
  have h117 := packedColumnCodeData_check_117
  have h118 := packedColumnCodeData_check_118
  have h119 := packedColumnCodeData_check_119
  fin_cases j <;> first
    | exact h108 r b
    | exact h109 r b
    | exact h110 r b
    | exact h111 r b
    | exact h112 r b
    | exact h113 r b
    | exact h114 r b
    | exact h115 r b
    | exact h116 r b
    | exact h117 r b
    | exact h118 r b
    | exact h119 r b

end Zpd.FZPDM2.V0F4

#print axioms Zpd.FZPDM2.V0F4.packedColumnCodeData_check_group09
