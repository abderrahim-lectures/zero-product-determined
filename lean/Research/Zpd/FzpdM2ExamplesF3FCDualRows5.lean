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

lemma dualRow_80 : dualCheckRow ⟨80, by norm_num⟩ = true := by rfl
lemma dualRow_81 : dualCheckRow ⟨81, by norm_num⟩ = true := by rfl
lemma dualRow_82 : dualCheckRow ⟨82, by norm_num⟩ = true := by rfl
lemma dualRow_83 : dualCheckRow ⟨83, by norm_num⟩ = true := by rfl
lemma dualRow_84 : dualCheckRow ⟨84, by norm_num⟩ = true := by rfl
lemma dualRow_85 : dualCheckRow ⟨85, by norm_num⟩ = true := by rfl
lemma dualRow_86 : dualCheckRow ⟨86, by norm_num⟩ = true := by rfl
lemma dualRow_87 : dualCheckRow ⟨87, by norm_num⟩ = true := by rfl
lemma dualRow_88 : dualCheckRow ⟨88, by norm_num⟩ = true := by rfl
lemma dualRow_89 : dualCheckRow ⟨89, by norm_num⟩ = true := by rfl
lemma dualRow_90 : dualCheckRow ⟨90, by norm_num⟩ = true := by rfl
lemma dualRow_91 : dualCheckRow ⟨91, by norm_num⟩ = true := by rfl
lemma dualRow_92 : dualCheckRow ⟨92, by norm_num⟩ = true := by rfl
lemma dualRow_93 : dualCheckRow ⟨93, by norm_num⟩ = true := by rfl
lemma dualRow_94 : dualCheckRow ⟨94, by norm_num⟩ = true := by rfl
lemma dualRow_95 : dualCheckRow ⟨95, by norm_num⟩ = true := by rfl
end Zpd.FzpdM2.ExamplesF3.FC
