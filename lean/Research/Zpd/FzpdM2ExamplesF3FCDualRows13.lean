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

lemma dualRow_208 : dualCheckRow ⟨208, by norm_num⟩ = true := by rfl
lemma dualRow_209 : dualCheckRow ⟨209, by norm_num⟩ = true := by rfl
lemma dualRow_210 : dualCheckRow ⟨210, by norm_num⟩ = true := by rfl
lemma dualRow_211 : dualCheckRow ⟨211, by norm_num⟩ = true := by rfl
lemma dualRow_212 : dualCheckRow ⟨212, by norm_num⟩ = true := by rfl
lemma dualRow_213 : dualCheckRow ⟨213, by norm_num⟩ = true := by rfl
lemma dualRow_214 : dualCheckRow ⟨214, by norm_num⟩ = true := by rfl
lemma dualRow_215 : dualCheckRow ⟨215, by norm_num⟩ = true := by rfl
lemma dualRow_216 : dualCheckRow ⟨216, by norm_num⟩ = true := by rfl
lemma dualRow_217 : dualCheckRow ⟨217, by norm_num⟩ = true := by rfl
lemma dualRow_218 : dualCheckRow ⟨218, by norm_num⟩ = true := by rfl
lemma dualRow_219 : dualCheckRow ⟨219, by norm_num⟩ = true := by rfl
lemma dualRow_220 : dualCheckRow ⟨220, by norm_num⟩ = true := by rfl
lemma dualRow_221 : dualCheckRow ⟨221, by norm_num⟩ = true := by rfl
lemma dualRow_222 : dualCheckRow ⟨222, by norm_num⟩ = true := by rfl
lemma dualRow_223 : dualCheckRow ⟨223, by norm_num⟩ = true := by rfl
end Zpd.FzpdM2.ExamplesF3.FC
