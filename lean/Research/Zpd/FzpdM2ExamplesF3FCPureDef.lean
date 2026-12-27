import Research.Zpd.FzpdM2ExamplesF3FCLaterDef

/-!
# Pure-coordinate certificates for fC

This module defines the pure-coordinate certificate checks.
-/

open scoped BigOperators
open Matrix
open Zpd Zpd.FzpdM2
open Zpd.FzpdM2.Squarefree4
open Zpd.FZPDM2.Bits4
open Module
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000
namespace Zpd.FzpdM2.ExamplesF3.FC
open Zpd.FzpdM2.ExamplesF3

/-- A singleton sparse form vanishes when its only coordinate has a zero factor. -/
lemma evalTerms_single_eq_zero_of_coordZero (q : Fin 256) (c : Nat) (x : Fin 4 → Vec3)
    (h : coordZero q x = true) : evalTerms [(q, c)] x = 0 := by
  rw [evalTerms, coordCode_eq_zero_of_coordZero h]
  simp only [evalTerms, mul3, add3, Nat.mul_zero, Nat.zero_mod, Nat.add_zero]

/-- Check a singleton coordinate on exactly the later zero tuples. -/
def pureLaterCheck (j : Fin 251) (q : Fin 256) : Bool :=
  (List.range' (j.val + 1) (251 - j.val - 1)).all fun i =>
    coordZero q (Zcodes (laterIdx i))

/-- Soundness of the singleton later-range check. -/
lemma coordZero_of_pureLater {j i : Fin 251} {q : Fin 256} (hji : j < i)
    (h : pureLaterCheck j q = true) : coordZero q (Zcodes i) = true := by
  have h0 := (List.all_eq_true.mp h) i.val (mem_later hji)
  simpa only [laterIdx, Nat.mod_eq_of_lt i.isLt, Fin.eta] using h0

end Zpd.FzpdM2.ExamplesF3.FC
