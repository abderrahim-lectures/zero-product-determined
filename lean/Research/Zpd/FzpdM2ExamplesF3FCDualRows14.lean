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

lemma dualRow_224 : dualCheckRow ⟨224, by norm_num⟩ = true := by rfl
lemma dualRow_225 : dualCheckRow ⟨225, by norm_num⟩ = true := by rfl
lemma dualRow_226 : dualCheckRow ⟨226, by norm_num⟩ = true := by rfl
lemma dualRow_227 : dualCheckRow ⟨227, by norm_num⟩ = true := by rfl
lemma dualRow_228 : dualCheckRow ⟨228, by norm_num⟩ = true := by rfl
lemma dualRow_229 : dualCheckRow ⟨229, by norm_num⟩ = true := by rfl
lemma dualRow_230 : dualCheckRow ⟨230, by norm_num⟩ = true := by rfl
lemma dualRow_231 : dualCheckRow ⟨231, by norm_num⟩ = true := by rfl
lemma dualRow_232 : dualCheckRow ⟨232, by norm_num⟩ = true := by rfl
lemma dualRow_233 : dualCheckRow ⟨233, by norm_num⟩ = true := by rfl
lemma dualRow_234 : dualCheckRow ⟨234, by norm_num⟩ = true := by rfl
lemma dualRow_235 : dualCheckRow ⟨235, by norm_num⟩ = true := by rfl
lemma dualRow_236 : dualCheckRow ⟨236, by norm_num⟩ = true := by rfl
lemma dualRow_237 : dualCheckRow ⟨237, by norm_num⟩ = true := by rfl
lemma dualRow_238 : dualCheckRow ⟨238, by norm_num⟩ = true := by rfl
lemma dualRow_239 : dualCheckRow ⟨239, by norm_num⟩ = true := by rfl
end Zpd.FzpdM2.ExamplesF3.FC
