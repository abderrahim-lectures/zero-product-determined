import Research.Zpd.V0F4ColumnGroup00
import Research.Zpd.V0F4ColumnGroup01
import Research.Zpd.V0F4ColumnGroup02
import Research.Zpd.V0F4ColumnGroup03
import Research.Zpd.V0F4ColumnGroup04
import Research.Zpd.V0F4ColumnGroup05
import Research.Zpd.V0F4ColumnGroup06
import Research.Zpd.V0F4ColumnGroup07
import Research.Zpd.V0F4ColumnGroup08
import Research.Zpd.V0F4ColumnGroup09
import Research.Zpd.V0F4ColumnGroup10
import Research.Zpd.V0F4ColumnGroup11

/-!
# Assembled numeric sparse-column semantics -/

open scoped BigOperators
open Matrix
open Zpd Zpd.FzpdM2
open Zpd.FZPDM2.OrbitDeg4M9

set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000

namespace Zpd.FZPDM2.V0F4

/-- Every numeric sparse-column code is the packed code of the actual matrix
column. -/
theorem packedColumnCodeData_check (i : Fin 144) (r : Fin 8) (b : Bool) :
    packedColumnCodeData i r b =
      packedVecCode ((packedColumnsOfMatrix (v0f4ActionData i)).col r b) := by
  by_cases h0 : i.val < 12
  · let j : Fin 12 := ⟨i.val, h0⟩
    have hj := packedColumnCodeData_check_group00 j r b
    have hij : (⟨j.val, by omega⟩ : Fin 144) = i := by
      apply Fin.ext
      rfl
    rw [← hij]
    exact hj
  by_cases h1 : i.val < 24
  · let j : Fin 12 := ⟨i.val - 12, by omega⟩
    have hj := packedColumnCodeData_check_group01 j r b
    have hij : (⟨12 + j.val, by omega⟩ : Fin 144) = i := by
      apply Fin.ext
      dsimp [j]
      exact Nat.add_sub_cancel' (Nat.le_of_not_gt h0)
    rw [← hij]
    exact hj
  by_cases h2 : i.val < 36
  · let j : Fin 12 := ⟨i.val - 24, by omega⟩
    have hj := packedColumnCodeData_check_group02 j r b
    have hij : (⟨24 + j.val, by omega⟩ : Fin 144) = i := by
      apply Fin.ext
      dsimp [j]
      exact Nat.add_sub_cancel' (Nat.le_of_not_gt h1)
    rw [← hij]
    exact hj
  by_cases h3 : i.val < 48
  · let j : Fin 12 := ⟨i.val - 36, by omega⟩
    have hj := packedColumnCodeData_check_group03 j r b
    have hij : (⟨36 + j.val, by omega⟩ : Fin 144) = i := by
      apply Fin.ext
      dsimp [j]
      exact Nat.add_sub_cancel' (Nat.le_of_not_gt h2)
    rw [← hij]
    exact hj
  by_cases h4 : i.val < 60
  · let j : Fin 12 := ⟨i.val - 48, by omega⟩
    have hj := packedColumnCodeData_check_group04 j r b
    have hij : (⟨48 + j.val, by omega⟩ : Fin 144) = i := by
      apply Fin.ext
      dsimp [j]
      exact Nat.add_sub_cancel' (Nat.le_of_not_gt h3)
    rw [← hij]
    exact hj
  by_cases h5 : i.val < 72
  · let j : Fin 12 := ⟨i.val - 60, by omega⟩
    have hj := packedColumnCodeData_check_group05 j r b
    have hij : (⟨60 + j.val, by omega⟩ : Fin 144) = i := by
      apply Fin.ext
      dsimp [j]
      exact Nat.add_sub_cancel' (Nat.le_of_not_gt h4)
    rw [← hij]
    exact hj
  by_cases h6 : i.val < 84
  · let j : Fin 12 := ⟨i.val - 72, by omega⟩
    have hj := packedColumnCodeData_check_group06 j r b
    have hij : (⟨72 + j.val, by omega⟩ : Fin 144) = i := by
      apply Fin.ext
      dsimp [j]
      exact Nat.add_sub_cancel' (Nat.le_of_not_gt h5)
    rw [← hij]
    exact hj
  by_cases h7 : i.val < 96
  · let j : Fin 12 := ⟨i.val - 84, by omega⟩
    have hj := packedColumnCodeData_check_group07 j r b
    have hij : (⟨84 + j.val, by omega⟩ : Fin 144) = i := by
      apply Fin.ext
      dsimp [j]
      exact Nat.add_sub_cancel' (Nat.le_of_not_gt h6)
    rw [← hij]
    exact hj
  by_cases h8 : i.val < 108
  · let j : Fin 12 := ⟨i.val - 96, by omega⟩
    have hj := packedColumnCodeData_check_group08 j r b
    have hij : (⟨96 + j.val, by omega⟩ : Fin 144) = i := by
      apply Fin.ext
      dsimp [j]
      exact Nat.add_sub_cancel' (Nat.le_of_not_gt h7)
    rw [← hij]
    exact hj
  by_cases h9 : i.val < 120
  · let j : Fin 12 := ⟨i.val - 108, by omega⟩
    have hj := packedColumnCodeData_check_group09 j r b
    have hij : (⟨108 + j.val, by omega⟩ : Fin 144) = i := by
      apply Fin.ext
      dsimp [j]
      exact Nat.add_sub_cancel' (Nat.le_of_not_gt h8)
    rw [← hij]
    exact hj
  by_cases h10 : i.val < 132
  · let j : Fin 12 := ⟨i.val - 120, by omega⟩
    have hj := packedColumnCodeData_check_group10 j r b
    have hij : (⟨120 + j.val, by omega⟩ : Fin 144) = i := by
      apply Fin.ext
      dsimp [j]
      exact Nat.add_sub_cancel' (Nat.le_of_not_gt h9)
    rw [← hij]
    exact hj
  · let j : Fin 12 := ⟨i.val - 132, by omega⟩
    have hj := packedColumnCodeData_check_group11 j r b
    have hij : (⟨132 + j.val, by omega⟩ : Fin 144) = i := by
      apply Fin.ext
      dsimp [j]
      exact Nat.add_sub_cancel' (Nat.le_of_not_gt h10)
    rw [← hij]
    exact hj

/-- The fast packed list is the original raw orbit-code list. -/
theorem packedFastOrbitCodeList_eq (z : Fin 8 → GF4c) :
    packedFastOrbitCodeList z = dataOrbitCodeList z := by
  exact packedFastOrbitCodeList_eq_of_spec packedColumnCodeData_check z

/-- The fast and original raw minima agree. -/
theorem packedFastOrbitRawMin_eq_dataOrbitRawMin (z : Fin 8 → GF4c) :
    packedFastOrbitRawMin z = dataOrbitRawMin z := by
  unfold packedFastOrbitRawMin dataOrbitRawMin
  rw [packedFastOrbitCodeList_eq]

end Zpd.FZPDM2.V0F4

#print axioms Zpd.FZPDM2.V0F4.packedColumnCodeData_check
#print axioms Zpd.FZPDM2.V0F4.packedFastOrbitCodeList_eq
#print axioms Zpd.FZPDM2.V0F4.packedFastOrbitRawMin_eq_dataOrbitRawMin
