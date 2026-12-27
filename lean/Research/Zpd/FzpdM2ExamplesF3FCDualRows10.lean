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

lemma dualRow_160 : dualCheckRow ⟨160, by norm_num⟩ = true := by rfl
lemma dualRow_161 : dualCheckRow ⟨161, by norm_num⟩ = true := by rfl
lemma dualRow_162 : dualCheckRow ⟨162, by norm_num⟩ = true := by rfl
lemma dualRow_163 : dualCheckRow ⟨163, by norm_num⟩ = true := by rfl
lemma dualRow_164 : dualCheckRow ⟨164, by norm_num⟩ = true := by rfl
lemma dualRow_165 : dualCheckRow ⟨165, by norm_num⟩ = true := by rfl
lemma dualRow_166 : dualCheckRow ⟨166, by norm_num⟩ = true := by rfl
lemma dualRow_167 : dualCheckRow ⟨167, by norm_num⟩ = true := by rfl
lemma dualRow_168 : dualCheckRow ⟨168, by norm_num⟩ = true := by rfl
lemma dualRow_169 : dualCheckRow ⟨169, by norm_num⟩ = true := by rfl
lemma dualRow_170 : dualCheckRow ⟨170, by norm_num⟩ = true := by rfl
lemma dualRow_171 : dualCheckRow ⟨171, by norm_num⟩ = true := by rfl
lemma dualRow_172 : dualCheckRow ⟨172, by norm_num⟩ = true := by rfl
lemma dualRow_173 : dualCheckRow ⟨173, by norm_num⟩ = true := by rfl
lemma dualRow_174 : dualCheckRow ⟨174, by norm_num⟩ = true := by rfl
lemma dualRow_175 : dualCheckRow ⟨175, by norm_num⟩ = true := by rfl
end Zpd.FzpdM2.ExamplesF3.FC
