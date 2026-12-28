import Research.Zpd.V0F4ColumnCheck07

open scoped BigOperators
open Matrix
open Zpd Zpd.FzpdM2
open Zpd.FZPDM2.OrbitDeg4M9

namespace Zpd.FZPDM2.V0F4

/-- Numeric sparse-column checks 84 through 95, indexed uniformly. -/
theorem packedColumnCodeData_check_group07 (j : Fin 12) (r : Fin 8) (b : Bool) :
    packedColumnCodeData ⟨84 + j.val, by omega⟩ r b =
      packedVecCode ((packedColumnsOfMatrix
        (v0f4ActionData ⟨84 + j.val, by omega⟩)).col r b) := by
  have h084 := packedColumnCodeData_check_084
  have h085 := packedColumnCodeData_check_085
  have h086 := packedColumnCodeData_check_086
  have h087 := packedColumnCodeData_check_087
  have h088 := packedColumnCodeData_check_088
  have h089 := packedColumnCodeData_check_089
  have h090 := packedColumnCodeData_check_090
  have h091 := packedColumnCodeData_check_091
  have h092 := packedColumnCodeData_check_092
  have h093 := packedColumnCodeData_check_093
  have h094 := packedColumnCodeData_check_094
  have h095 := packedColumnCodeData_check_095
  fin_cases j <;> first
    | exact h084 r b
    | exact h085 r b
    | exact h086 r b
    | exact h087 r b
    | exact h088 r b
    | exact h089 r b
    | exact h090 r b
    | exact h091 r b
    | exact h092 r b
    | exact h093 r b
    | exact h094 r b
    | exact h095 r b

end Zpd.FZPDM2.V0F4

#print axioms Zpd.FZPDM2.V0F4.packedColumnCodeData_check_group07
