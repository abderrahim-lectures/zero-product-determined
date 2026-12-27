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

lemma dualRow_144 : dualCheckRow ⟨144, by norm_num⟩ = true := by rfl
lemma dualRow_145 : dualCheckRow ⟨145, by norm_num⟩ = true := by rfl
lemma dualRow_146 : dualCheckRow ⟨146, by norm_num⟩ = true := by rfl
lemma dualRow_147 : dualCheckRow ⟨147, by norm_num⟩ = true := by rfl
lemma dualRow_148 : dualCheckRow ⟨148, by norm_num⟩ = true := by rfl
lemma dualRow_149 : dualCheckRow ⟨149, by norm_num⟩ = true := by rfl
lemma dualRow_150 : dualCheckRow ⟨150, by norm_num⟩ = true := by rfl
lemma dualRow_151 : dualCheckRow ⟨151, by norm_num⟩ = true := by rfl
lemma dualRow_152 : dualCheckRow ⟨152, by norm_num⟩ = true := by rfl
lemma dualRow_153 : dualCheckRow ⟨153, by norm_num⟩ = true := by rfl
lemma dualRow_154 : dualCheckRow ⟨154, by norm_num⟩ = true := by rfl
lemma dualRow_155 : dualCheckRow ⟨155, by norm_num⟩ = true := by rfl
lemma dualRow_156 : dualCheckRow ⟨156, by norm_num⟩ = true := by rfl
lemma dualRow_157 : dualCheckRow ⟨157, by norm_num⟩ = true := by rfl
lemma dualRow_158 : dualCheckRow ⟨158, by norm_num⟩ = true := by rfl
lemma dualRow_159 : dualCheckRow ⟨159, by norm_num⟩ = true := by rfl
end Zpd.FzpdM2.ExamplesF3.FC
