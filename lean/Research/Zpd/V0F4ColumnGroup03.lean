import Research.Zpd.V0F4ColumnCheck03

open scoped BigOperators
open Matrix
open Zpd Zpd.FzpdM2
open Zpd.FZPDM2.OrbitDeg4M9

namespace Zpd.FZPDM2.V0F4

/-- Numeric sparse-column checks 36 through 47, indexed uniformly. -/
theorem packedColumnCodeData_check_group03 (j : Fin 12) (r : Fin 8) (b : Bool) :
    packedColumnCodeData ⟨36 + j.val, by omega⟩ r b =
      packedVecCode ((packedColumnsOfMatrix
        (v0f4ActionData ⟨36 + j.val, by omega⟩)).col r b) := by
  have h036 := packedColumnCodeData_check_036
  have h037 := packedColumnCodeData_check_037
  have h038 := packedColumnCodeData_check_038
  have h039 := packedColumnCodeData_check_039
  have h040 := packedColumnCodeData_check_040
  have h041 := packedColumnCodeData_check_041
  have h042 := packedColumnCodeData_check_042
  have h043 := packedColumnCodeData_check_043
  have h044 := packedColumnCodeData_check_044
  have h045 := packedColumnCodeData_check_045
  have h046 := packedColumnCodeData_check_046
  have h047 := packedColumnCodeData_check_047
  fin_cases j <;> first
    | exact h036 r b
    | exact h037 r b
    | exact h038 r b
    | exact h039 r b
    | exact h040 r b
    | exact h041 r b
    | exact h042 r b
    | exact h043 r b
    | exact h044 r b
    | exact h045 r b
    | exact h046 r b
    | exact h047 r b

end Zpd.FZPDM2.V0F4

#print axioms Zpd.FZPDM2.V0F4.packedColumnCodeData_check_group03
