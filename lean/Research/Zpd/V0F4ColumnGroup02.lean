import Research.Zpd.V0F4ColumnCheck02

open scoped BigOperators
open Matrix
open Zpd Zpd.FzpdM2
open Zpd.FZPDM2.OrbitDeg4M9

namespace Zpd.FZPDM2.V0F4

/-- Numeric sparse-column checks 24 through 35, indexed uniformly. -/
theorem packedColumnCodeData_check_group02 (j : Fin 12) (r : Fin 8) (b : Bool) :
    packedColumnCodeData ⟨24 + j.val, by omega⟩ r b =
      packedVecCode ((packedColumnsOfMatrix
        (v0f4ActionData ⟨24 + j.val, by omega⟩)).col r b) := by
  have h024 := packedColumnCodeData_check_024
  have h025 := packedColumnCodeData_check_025
  have h026 := packedColumnCodeData_check_026
  have h027 := packedColumnCodeData_check_027
  have h028 := packedColumnCodeData_check_028
  have h029 := packedColumnCodeData_check_029
  have h030 := packedColumnCodeData_check_030
  have h031 := packedColumnCodeData_check_031
  have h032 := packedColumnCodeData_check_032
  have h033 := packedColumnCodeData_check_033
  have h034 := packedColumnCodeData_check_034
  have h035 := packedColumnCodeData_check_035
  fin_cases j <;> first
    | exact h024 r b
    | exact h025 r b
    | exact h026 r b
    | exact h027 r b
    | exact h028 r b
    | exact h029 r b
    | exact h030 r b
    | exact h031 r b
    | exact h032 r b
    | exact h033 r b
    | exact h034 r b
    | exact h035 r b

end Zpd.FZPDM2.V0F4

#print axioms Zpd.FZPDM2.V0F4.packedColumnCodeData_check_group02
