import Research.Zpd.V0F4ActionGroup00
import Research.Zpd.V0F4ActionGroup01
import Research.Zpd.V0F4ActionGroup02
import Research.Zpd.V0F4ActionGroup03
import Research.Zpd.V0F4ActionGroup04
import Research.Zpd.V0F4ActionGroup05
import Research.Zpd.V0F4ActionGroup06
import Research.Zpd.V0F4ActionGroup07
import Research.Zpd.V0F4ActionGroup08
import Research.Zpd.V0F4ActionGroup09
import Research.Zpd.V0F4ActionGroup10
import Research.Zpd.V0F4ActionGroup11
import Research.Zpd.V0F4RawMin

/-!
# Assembled semantic action certificates and raw-minimum orbit infrastructure -/

open scoped BigOperators
open Matrix
open Zpd Zpd.FzpdM2
open Zpd.FZPDM2.OrbitDeg4M9

set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000

namespace Zpd.FZPDM2.V0F4

/-- Every literal action matrix implements the canonical normalized scaled
word action.  Twelve bounded branches avoid a monolithic 144-case proof term. -/
theorem v0f4ActionData_check (i : Fin 144) :
    v0f4ActionData i = coordActionMatrix (hOf144 i) := by
  by_cases h0 : i.val < 12
  · let j : Fin 12 := ⟨i.val - 0, by omega⟩
    have hj := v0f4ActionData_check_group00 j
    have hij : (⟨0 + j.val, by omega⟩ : Fin 144) = i := by
      apply Fin.ext
      dsimp [j]
      exact Nat.add_sub_cancel' (Nat.zero_le _)
    rw [← hij]
    simpa only [Nat.zero_add] using hj
  by_cases h1 : i.val < 24
  · let j : Fin 12 := ⟨i.val - 12, by omega⟩
    have hj := v0f4ActionData_check_group01 j
    have hij : (⟨12 + j.val, by omega⟩ : Fin 144) = i := by
      apply Fin.ext
      dsimp [j]
      exact Nat.add_sub_cancel' (Nat.le_of_not_gt h0)
    rw [← hij]
    exact hj
  by_cases h2 : i.val < 36
  · let j : Fin 12 := ⟨i.val - 24, by omega⟩
    have hj := v0f4ActionData_check_group02 j
    have hij : (⟨24 + j.val, by omega⟩ : Fin 144) = i := by
      apply Fin.ext
      dsimp [j]
      exact Nat.add_sub_cancel' (Nat.le_of_not_gt h1)
    rw [← hij]
    exact hj
  by_cases h3 : i.val < 48
  · let j : Fin 12 := ⟨i.val - 36, by omega⟩
    have hj := v0f4ActionData_check_group03 j
    have hij : (⟨36 + j.val, by omega⟩ : Fin 144) = i := by
      apply Fin.ext
      dsimp [j]
      exact Nat.add_sub_cancel' (Nat.le_of_not_gt h2)
    rw [← hij]
    exact hj
  by_cases h4 : i.val < 60
  · let j : Fin 12 := ⟨i.val - 48, by omega⟩
    have hj := v0f4ActionData_check_group04 j
    have hij : (⟨48 + j.val, by omega⟩ : Fin 144) = i := by
      apply Fin.ext
      dsimp [j]
      exact Nat.add_sub_cancel' (Nat.le_of_not_gt h3)
    rw [← hij]
    exact hj
  by_cases h5 : i.val < 72
  · let j : Fin 12 := ⟨i.val - 60, by omega⟩
    have hj := v0f4ActionData_check_group05 j
    have hij : (⟨60 + j.val, by omega⟩ : Fin 144) = i := by
      apply Fin.ext
      dsimp [j]
      exact Nat.add_sub_cancel' (Nat.le_of_not_gt h4)
    rw [← hij]
    exact hj
  by_cases h6 : i.val < 84
  · let j : Fin 12 := ⟨i.val - 72, by omega⟩
    have hj := v0f4ActionData_check_group06 j
    have hij : (⟨72 + j.val, by omega⟩ : Fin 144) = i := by
      apply Fin.ext
      dsimp [j]
      exact Nat.add_sub_cancel' (Nat.le_of_not_gt h5)
    rw [← hij]
    exact hj
  by_cases h7 : i.val < 96
  · let j : Fin 12 := ⟨i.val - 84, by omega⟩
    have hj := v0f4ActionData_check_group07 j
    have hij : (⟨84 + j.val, by omega⟩ : Fin 144) = i := by
      apply Fin.ext
      dsimp [j]
      exact Nat.add_sub_cancel' (Nat.le_of_not_gt h6)
    rw [← hij]
    exact hj
  by_cases h8 : i.val < 108
  · let j : Fin 12 := ⟨i.val - 96, by omega⟩
    have hj := v0f4ActionData_check_group08 j
    have hij : (⟨96 + j.val, by omega⟩ : Fin 144) = i := by
      apply Fin.ext
      dsimp [j]
      exact Nat.add_sub_cancel' (Nat.le_of_not_gt h7)
    rw [← hij]
    exact hj
  by_cases h9 : i.val < 120
  · let j : Fin 12 := ⟨i.val - 108, by omega⟩
    have hj := v0f4ActionData_check_group09 j
    have hij : (⟨108 + j.val, by omega⟩ : Fin 144) = i := by
      apply Fin.ext
      dsimp [j]
      exact Nat.add_sub_cancel' (Nat.le_of_not_gt h8)
    rw [← hij]
    exact hj
  by_cases h10 : i.val < 132
  · let j : Fin 12 := ⟨i.val - 120, by omega⟩
    have hj := v0f4ActionData_check_group10 j
    have hij : (⟨120 + j.val, by omega⟩ : Fin 144) = i := by
      apply Fin.ext
      dsimp [j]
      exact Nat.add_sub_cancel' (Nat.le_of_not_gt h9)
    rw [← hij]
    exact hj
  · let j : Fin 12 := ⟨i.val - 132, by omega⟩
    have hj := v0f4ActionData_check_group11 j
    have hij : (⟨132 + j.val, by omega⟩ : Fin 144) = i := by
      apply Fin.ext
      dsimp [j]
      exact Nat.add_sub_cancel' (Nat.le_of_not_gt h10)
    rw [← hij]
    exact hj

/-- The raw code list is invariant, up to permutation, under the full corrected
scaled-symmetry action. -/
theorem dataOrbitCodeList_perm_smul (k : GF4cˣ × G4Paper) (x : XV0) :
    List.Perm (dataOrbitCodeList (v0CoordEquiv (k • x).1))
      (dataOrbitCodeList (v0CoordEquiv x.1)) := by
  exact dataOrbitCodeList_perm_smul_of_check v0f4ActionData_check k x

/-- Distinct raw minima imply distinct corrected paper quotient classes. -/
theorem paperNodup_underlying_of_rawMin_nodup (reps : List XV0)
    (hmin : (reps.map (fun x => dataOrbitRawMin (v0CoordEquiv x.1))).Nodup) :
    ((reps.map v0OfX).map (Quotient.mk (g4OrbitSetoidV0Paper GF4c))).Nodup := by
  exact paperNodup_underlying_of_rawMin_nodup_of_check
    v0f4ActionData_check reps hmin

end Zpd.FZPDM2.V0F4

#print axioms Zpd.FZPDM2.V0F4.v0f4ActionData_check
#print axioms Zpd.FZPDM2.V0F4.dataOrbitCodeList_perm_smul
#print axioms Zpd.FZPDM2.V0F4.paperNodup_underlying_of_rawMin_nodup
