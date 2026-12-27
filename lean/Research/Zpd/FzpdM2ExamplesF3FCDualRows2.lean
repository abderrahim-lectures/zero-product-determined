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

lemma dualRow_32 : dualCheckRow ⟨32, by norm_num⟩ = true := by rfl
lemma dualRow_33 : dualCheckRow ⟨33, by norm_num⟩ = true := by rfl
lemma dualRow_34 : dualCheckRow ⟨34, by norm_num⟩ = true := by rfl
lemma dualRow_35 : dualCheckRow ⟨35, by norm_num⟩ = true := by rfl
lemma dualRow_36 : dualCheckRow ⟨36, by norm_num⟩ = true := by rfl
lemma dualRow_37 : dualCheckRow ⟨37, by norm_num⟩ = true := by rfl
lemma dualRow_38 : dualCheckRow ⟨38, by norm_num⟩ = true := by rfl
lemma dualRow_39 : dualCheckRow ⟨39, by norm_num⟩ = true := by rfl
lemma dualRow_40 : dualCheckRow ⟨40, by norm_num⟩ = true := by rfl
lemma dualRow_41 : dualCheckRow ⟨41, by norm_num⟩ = true := by rfl
lemma dualRow_42 : dualCheckRow ⟨42, by norm_num⟩ = true := by rfl
lemma dualRow_43 : dualCheckRow ⟨43, by norm_num⟩ = true := by rfl
lemma dualRow_44 : dualCheckRow ⟨44, by norm_num⟩ = true := by rfl
lemma dualRow_45 : dualCheckRow ⟨45, by norm_num⟩ = true := by rfl
lemma dualRow_46 : dualCheckRow ⟨46, by norm_num⟩ = true := by rfl
lemma dualRow_47 : dualCheckRow ⟨47, by norm_num⟩ = true := by rfl
end Zpd.FzpdM2.ExamplesF3.FC
