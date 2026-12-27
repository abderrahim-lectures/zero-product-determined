import Research.Zpd.FzpdM2ExamplesF3FCFastData

/-!
# Later-range certificates for fC

This module defines and checks the later-range certificate terms.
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
local notation "F3" => ZMod 3
local notation "α" => fCcoeff (ZMod 3)

/-- A natural index converted to `Fin 251`; range proofs eliminate the modulus. -/
def laterIdx (i : Nat) : Fin 251 := ⟨i % 251, Nat.mod_lt _ (by norm_num)⟩

/-- Check a test form exactly on the later zero tuples needed for triangularity. -/
def laterCheck (j : Fin 251) : Bool :=
  (List.range' (j.val + 1) (251 - j.val - 1)).all fun i =>
    decide (evalDTerms (fastPsiTerms j) (Zcodes (laterIdx i)) = 0)

/-- Membership in the later-index range. -/
lemma mem_later {j i : Fin 251} (hji : j < i) :
    i.val ∈ List.range' (j.val + 1) (251 - j.val - 1) := by
  apply List.mem_range'.mpr
  refine ⟨i.val - j.val - 1, ?_, ?_⟩
  · rw [Nat.sub_sub, Nat.sub_sub]
    exact Nat.sub_lt_sub_right hji i.isLt
  · rw [Nat.sub_sub, Nat.one_mul]
    exact (Nat.add_sub_of_le hji).symm

/-- Soundness of the later-range checker. -/
lemma evalDTerms_eq_zero_of_later {j i : Fin 251} (hji : j < i)
    (h : laterCheck j = true) : evalDTerms (fastPsiTerms j) (Zcodes i) = 0 := by
  have hm := mem_later hji
  have h0 := (List.all_eq_true.mp h) i.val hm
  have h1 := of_decide_eq_true h0
  simpa only [laterIdx, Nat.mod_eq_of_lt i.isLt, Fin.eta] using h1

end Zpd.FzpdM2.ExamplesF3.FC
