import M11FS3Data

/-! Generic size and injection lemmas for fast factor checkers. -/

open Zpd Zpd.FzpdM2 Zpd.FzpdM2.ExamplesF3

local notation "F3" => ZMod 3

namespace Zpd.FzpdM2.ExamplesF3.FastCalc

lemma addVec_lt3 (a b : Vec3) (r : Fin 4) : addVec a b r < 3 := by
  fin_cases r <;> exact Nat.mod_lt _ (by norm_num)

lemma evalVec_lt3 (ac : Fin 24 → Nat) (x : Fin 4 → Vec3) (r : Fin 4) : evalVec ac x r < 3 := by
  unfold evalVec
  exact addVec_lt3 _ _ r

lemma sliceVec_lt3 (ac : Fin 24 → Nat) (a b c : Vec3) (r s : Fin 4) : sliceVec ac a b c r s < 3 := by
  unfold sliceVec
  exact evalVec_lt3 _ _ r

lemma evalTerms_lt3 (ts : Terms) (x : Fin 4 → Vec3) : evalTerms ts x < 3 := by
  induction ts with
  | nil => exact Nat.zero_lt_succ 2
  | cons qc ts ih =>
      rcases qc with ⟨q,c⟩
      unfold evalTerms
      exact Nat.mod_lt _ (by norm_num)

lemma ellTerms_lt3 (ts : Terms) (a b c : Vec3) (r : Fin 4) : ellTerms ts a b c r < 3 := by
  unfold ellTerms
  exact evalTerms_lt3 _ _

lemma rowComb_lt3 (u : Vec3) (M : Matrix (Fin 4) (Fin 4) Nat) (r : Fin 4) : rowComb u M r < 3 := by
  unfold rowComb add3
  exact Nat.mod_lt _ (by norm_num)

lemma val_inj3 {a b : Nat} (ha : a < 3) (hb : b < 3) (h : (a : F3) = (b : F3)) : a = b := by
  have hv := congrArg ZMod.val h
  simpa [ZMod.val_natCast, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using hv

end Zpd.FzpdM2.ExamplesF3.FastCalc
