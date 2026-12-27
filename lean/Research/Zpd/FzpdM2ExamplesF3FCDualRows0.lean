import Research.Zpd.FzpdM2ExamplesF3FCDualDef

/-!
# Dual certificate rows for the fC example

This module defines and checks one block of the 251-row dual certificate.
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

lemma dualRow_0 : dualCheckRow ⟨0, by norm_num⟩ = true := by norm_num [dualCheckRow, allFin]
lemma dualRow_1 : dualCheckRow ⟨1, by norm_num⟩ = true := by rfl
lemma dualRow_2 : dualCheckRow ⟨2, by norm_num⟩ = true := by rfl
lemma dualRow_3 : dualCheckRow ⟨3, by norm_num⟩ = true := by rfl
lemma dualRow_4 : dualCheckRow ⟨4, by norm_num⟩ = true := by rfl
lemma dualRow_5 : dualCheckRow ⟨5, by norm_num⟩ = true := by rfl
lemma dualRow_6 : dualCheckRow ⟨6, by norm_num⟩ = true := by rfl
lemma dualRow_7 : dualCheckRow ⟨7, by norm_num⟩ = true := by rfl
lemma dualRow_8 : dualCheckRow ⟨8, by norm_num⟩ = true := by rfl
lemma dualRow_9 : dualCheckRow ⟨9, by norm_num⟩ = true := by rfl
lemma dualRow_10 : dualCheckRow ⟨10, by norm_num⟩ = true := by rfl
lemma dualRow_11 : dualCheckRow ⟨11, by norm_num⟩ = true := by rfl
lemma dualRow_12 : dualCheckRow ⟨12, by norm_num⟩ = true := by rfl
lemma dualRow_13 : dualCheckRow ⟨13, by norm_num⟩ = true := by rfl
lemma dualRow_14 : dualCheckRow ⟨14, by norm_num⟩ = true := by rfl
lemma dualRow_15 : dualCheckRow ⟨15, by norm_num⟩ = true := by rfl
end Zpd.FzpdM2.ExamplesF3.FC
