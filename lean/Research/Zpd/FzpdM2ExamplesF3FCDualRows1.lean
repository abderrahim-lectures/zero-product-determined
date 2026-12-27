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

lemma dualRow_16 : dualCheckRow ⟨16, by norm_num⟩ = true := by rfl
lemma dualRow_17 : dualCheckRow ⟨17, by norm_num⟩ = true := by rfl
lemma dualRow_18 : dualCheckRow ⟨18, by norm_num⟩ = true := by rfl
lemma dualRow_19 : dualCheckRow ⟨19, by norm_num⟩ = true := by rfl
lemma dualRow_20 : dualCheckRow ⟨20, by norm_num⟩ = true := by rfl
lemma dualRow_21 : dualCheckRow ⟨21, by norm_num⟩ = true := by rfl
lemma dualRow_22 : dualCheckRow ⟨22, by norm_num⟩ = true := by rfl
lemma dualRow_23 : dualCheckRow ⟨23, by norm_num⟩ = true := by rfl
lemma dualRow_24 : dualCheckRow ⟨24, by norm_num⟩ = true := by rfl
lemma dualRow_25 : dualCheckRow ⟨25, by norm_num⟩ = true := by rfl
lemma dualRow_26 : dualCheckRow ⟨26, by norm_num⟩ = true := by rfl
lemma dualRow_27 : dualCheckRow ⟨27, by norm_num⟩ = true := by rfl
lemma dualRow_28 : dualCheckRow ⟨28, by norm_num⟩ = true := by rfl
lemma dualRow_29 : dualCheckRow ⟨29, by norm_num⟩ = true := by rfl
lemma dualRow_30 : dualCheckRow ⟨30, by norm_num⟩ = true := by rfl
lemma dualRow_31 : dualCheckRow ⟨31, by norm_num⟩ = true := by rfl
end Zpd.FzpdM2.ExamplesF3.FC
