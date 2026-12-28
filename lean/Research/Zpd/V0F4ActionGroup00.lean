import Research.Zpd.V0F4ActionCheck00

open scoped BigOperators
open Matrix
open Zpd Zpd.FzpdM2
open Zpd.FZPDM2.OrbitDeg4M9

namespace Zpd.FZPDM2.V0F4

/-- The first twelve semantic matrix checks, indexed uniformly. -/
theorem v0f4ActionData_check_group00 (j : Fin 12) :
    v0f4ActionData ⟨j.val, by omega⟩ = coordActionMatrix (hOf144 ⟨j.val, by omega⟩) := by
  have h000 := v0f4ActionData_check_000
  have h001 := v0f4ActionData_check_001
  have h002 := v0f4ActionData_check_002
  have h003 := v0f4ActionData_check_003
  have h004 := v0f4ActionData_check_004
  have h005 := v0f4ActionData_check_005
  have h006 := v0f4ActionData_check_006
  have h007 := v0f4ActionData_check_007
  have h008 := v0f4ActionData_check_008
  have h009 := v0f4ActionData_check_009
  have h010 := v0f4ActionData_check_010
  have h011 := v0f4ActionData_check_011
  fin_cases j <;> assumption

/-- Transport of a bounded index into the uniform first block. -/
theorem v0f4ActionData_check_of_lt12 (i : Fin 144) (hi : i.val < 12) :
    v0f4ActionData i = coordActionMatrix (hOf144 i) := by
  let j : Fin 12 := ⟨i.val, hi⟩
  have hj := v0f4ActionData_check_group00 j
  have hij : (⟨j.val, by omega⟩ : Fin 144) = i := by
    apply Fin.ext
    rfl
  rw [← hij]
  exact hj

end Zpd.FZPDM2.V0F4

#print axioms Zpd.FZPDM2.V0F4.v0f4ActionData_check_group00
#print axioms Zpd.FZPDM2.V0F4.v0f4ActionData_check_of_lt12
