import Research.Zpd.V0F4ColumnCheck01

open scoped BigOperators
open Matrix
open Zpd Zpd.FzpdM2
open Zpd.FZPDM2.OrbitDeg4M9

namespace Zpd.FZPDM2.V0F4

/-- Numeric sparse-column checks 12 through 23, indexed uniformly. -/
theorem packedColumnCodeData_check_group01 (j : Fin 12) (r : Fin 8) (b : Bool) :
    packedColumnCodeData ⟨12 + j.val, by omega⟩ r b =
      packedVecCode ((packedColumnsOfMatrix
        (v0f4ActionData ⟨12 + j.val, by omega⟩)).col r b) := by
  have h012 := packedColumnCodeData_check_012
  have h013 := packedColumnCodeData_check_013
  have h014 := packedColumnCodeData_check_014
  have h015 := packedColumnCodeData_check_015
  have h016 := packedColumnCodeData_check_016
  have h017 := packedColumnCodeData_check_017
  have h018 := packedColumnCodeData_check_018
  have h019 := packedColumnCodeData_check_019
  have h020 := packedColumnCodeData_check_020
  have h021 := packedColumnCodeData_check_021
  have h022 := packedColumnCodeData_check_022
  have h023 := packedColumnCodeData_check_023
  fin_cases j <;> first
    | exact h012 r b
    | exact h013 r b
    | exact h014 r b
    | exact h015 r b
    | exact h016 r b
    | exact h017 r b
    | exact h018 r b
    | exact h019 r b
    | exact h020 r b
    | exact h021 r b
    | exact h022 r b
    | exact h023 r b

end Zpd.FZPDM2.V0F4

#print axioms Zpd.FZPDM2.V0F4.packedColumnCodeData_check_group01
