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

lemma dualRow_240 : dualCheckRow ⟨240, by norm_num⟩ = true := by rfl
lemma dualRow_241 : dualCheckRow ⟨241, by norm_num⟩ = true := by rfl
lemma dualRow_242 : dualCheckRow ⟨242, by norm_num⟩ = true := by rfl
lemma dualRow_243 : dualCheckRow ⟨243, by norm_num⟩ = true := by rfl
lemma dualRow_244 : dualCheckRow ⟨244, by norm_num⟩ = true := by rfl
lemma dualRow_245 : dualCheckRow ⟨245, by norm_num⟩ = true := by rfl
lemma dualRow_246 : dualCheckRow ⟨246, by norm_num⟩ = true := by rfl
lemma dualRow_247 : dualCheckRow ⟨247, by norm_num⟩ = true := by rfl
lemma dualRow_248 : dualCheckRow ⟨248, by norm_num⟩ = true := by rfl
lemma dualRow_249 : dualCheckRow ⟨249, by norm_num⟩ = true := by rfl
lemma dualRow_250 : dualCheckRow ⟨250, by norm_num⟩ = true := by rfl
end Zpd.FzpdM2.ExamplesF3.FC
