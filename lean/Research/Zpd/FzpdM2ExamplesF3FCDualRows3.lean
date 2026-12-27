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

lemma dualRow_48 : dualCheckRow ⟨48, by norm_num⟩ = true := by rfl
lemma dualRow_49 : dualCheckRow ⟨49, by norm_num⟩ = true := by rfl
lemma dualRow_50 : dualCheckRow ⟨50, by norm_num⟩ = true := by rfl
lemma dualRow_51 : dualCheckRow ⟨51, by norm_num⟩ = true := by rfl
lemma dualRow_52 : dualCheckRow ⟨52, by norm_num⟩ = true := by rfl
lemma dualRow_53 : dualCheckRow ⟨53, by norm_num⟩ = true := by rfl
lemma dualRow_54 : dualCheckRow ⟨54, by norm_num⟩ = true := by rfl
lemma dualRow_55 : dualCheckRow ⟨55, by norm_num⟩ = true := by rfl
lemma dualRow_56 : dualCheckRow ⟨56, by norm_num⟩ = true := by rfl
lemma dualRow_57 : dualCheckRow ⟨57, by norm_num⟩ = true := by rfl
lemma dualRow_58 : dualCheckRow ⟨58, by norm_num⟩ = true := by rfl
lemma dualRow_59 : dualCheckRow ⟨59, by norm_num⟩ = true := by rfl
lemma dualRow_60 : dualCheckRow ⟨60, by norm_num⟩ = true := by rfl
lemma dualRow_61 : dualCheckRow ⟨61, by norm_num⟩ = true := by rfl
lemma dualRow_62 : dualCheckRow ⟨62, by norm_num⟩ = true := by rfl
lemma dualRow_63 : dualCheckRow ⟨63, by norm_num⟩ = true := by rfl
end Zpd.FzpdM2.ExamplesF3.FC
