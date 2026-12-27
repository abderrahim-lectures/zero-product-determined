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

lemma dualRow_192 : dualCheckRow ⟨192, by norm_num⟩ = true := by rfl
lemma dualRow_193 : dualCheckRow ⟨193, by norm_num⟩ = true := by rfl
lemma dualRow_194 : dualCheckRow ⟨194, by norm_num⟩ = true := by rfl
lemma dualRow_195 : dualCheckRow ⟨195, by norm_num⟩ = true := by rfl
lemma dualRow_196 : dualCheckRow ⟨196, by norm_num⟩ = true := by rfl
lemma dualRow_197 : dualCheckRow ⟨197, by norm_num⟩ = true := by rfl
lemma dualRow_198 : dualCheckRow ⟨198, by norm_num⟩ = true := by rfl
lemma dualRow_199 : dualCheckRow ⟨199, by norm_num⟩ = true := by rfl
lemma dualRow_200 : dualCheckRow ⟨200, by norm_num⟩ = true := by rfl
lemma dualRow_201 : dualCheckRow ⟨201, by norm_num⟩ = true := by rfl
lemma dualRow_202 : dualCheckRow ⟨202, by norm_num⟩ = true := by rfl
lemma dualRow_203 : dualCheckRow ⟨203, by norm_num⟩ = true := by rfl
lemma dualRow_204 : dualCheckRow ⟨204, by norm_num⟩ = true := by rfl
lemma dualRow_205 : dualCheckRow ⟨205, by norm_num⟩ = true := by rfl
lemma dualRow_206 : dualCheckRow ⟨206, by norm_num⟩ = true := by rfl
lemma dualRow_207 : dualCheckRow ⟨207, by norm_num⟩ = true := by rfl
end Zpd.FzpdM2.ExamplesF3.FC
