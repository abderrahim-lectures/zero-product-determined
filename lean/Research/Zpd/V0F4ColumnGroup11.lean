import Research.Zpd.V0F4ColumnCheck11

open scoped BigOperators
open Matrix
open Zpd Zpd.FzpdM2
open Zpd.FZPDM2.OrbitDeg4M9

namespace Zpd.FZPDM2.V0F4

/-- Numeric sparse-column checks 132 through 143, indexed uniformly. -/
theorem packedColumnCodeData_check_group11 (j : Fin 12) (r : Fin 8) (b : Bool) :
    packedColumnCodeData ⟨132 + j.val, by omega⟩ r b =
      packedVecCode ((packedColumnsOfMatrix
        (v0f4ActionData ⟨132 + j.val, by omega⟩)).col r b) := by
  have h132 := packedColumnCodeData_check_132
  have h133 := packedColumnCodeData_check_133
  have h134 := packedColumnCodeData_check_134
  have h135 := packedColumnCodeData_check_135
  have h136 := packedColumnCodeData_check_136
  have h137 := packedColumnCodeData_check_137
  have h138 := packedColumnCodeData_check_138
  have h139 := packedColumnCodeData_check_139
  have h140 := packedColumnCodeData_check_140
  have h141 := packedColumnCodeData_check_141
  have h142 := packedColumnCodeData_check_142
  have h143 := packedColumnCodeData_check_143
  fin_cases j <;> first
    | exact h132 r b
    | exact h133 r b
    | exact h134 r b
    | exact h135 r b
    | exact h136 r b
    | exact h137 r b
    | exact h138 r b
    | exact h139 r b
    | exact h140 r b
    | exact h141 r b
    | exact h142 r b
    | exact h143 r b

end Zpd.FZPDM2.V0F4

#print axioms Zpd.FZPDM2.V0F4.packedColumnCodeData_check_group11
