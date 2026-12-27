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

lemma dualRow_176 : dualCheckRow ⟨176, by norm_num⟩ = true := by rfl
lemma dualRow_177 : dualCheckRow ⟨177, by norm_num⟩ = true := by rfl
lemma dualRow_178 : dualCheckRow ⟨178, by norm_num⟩ = true := by rfl
lemma dualRow_179 : dualCheckRow ⟨179, by norm_num⟩ = true := by rfl
lemma dualRow_180 : dualCheckRow ⟨180, by norm_num⟩ = true := by rfl
lemma dualRow_181 : dualCheckRow ⟨181, by norm_num⟩ = true := by rfl
lemma dualRow_182 : dualCheckRow ⟨182, by norm_num⟩ = true := by rfl
lemma dualRow_183 : dualCheckRow ⟨183, by norm_num⟩ = true := by rfl
lemma dualRow_184 : dualCheckRow ⟨184, by norm_num⟩ = true := by rfl
lemma dualRow_185 : dualCheckRow ⟨185, by norm_num⟩ = true := by rfl
lemma dualRow_186 : dualCheckRow ⟨186, by norm_num⟩ = true := by rfl
lemma dualRow_187 : dualCheckRow ⟨187, by norm_num⟩ = true := by rfl
lemma dualRow_188 : dualCheckRow ⟨188, by norm_num⟩ = true := by rfl
lemma dualRow_189 : dualCheckRow ⟨189, by norm_num⟩ = true := by rfl
lemma dualRow_190 : dualCheckRow ⟨190, by norm_num⟩ = true := by rfl
lemma dualRow_191 : dualCheckRow ⟨191, by norm_num⟩ = true := by rfl
end Zpd.FzpdM2.ExamplesF3.FC
