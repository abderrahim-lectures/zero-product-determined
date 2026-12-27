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

lemma dualRow_128 : dualCheckRow ⟨128, by norm_num⟩ = true := by rfl
lemma dualRow_129 : dualCheckRow ⟨129, by norm_num⟩ = true := by rfl
lemma dualRow_130 : dualCheckRow ⟨130, by norm_num⟩ = true := by rfl
lemma dualRow_131 : dualCheckRow ⟨131, by norm_num⟩ = true := by rfl
lemma dualRow_132 : dualCheckRow ⟨132, by norm_num⟩ = true := by rfl
lemma dualRow_133 : dualCheckRow ⟨133, by norm_num⟩ = true := by rfl
lemma dualRow_134 : dualCheckRow ⟨134, by norm_num⟩ = true := by rfl
lemma dualRow_135 : dualCheckRow ⟨135, by norm_num⟩ = true := by rfl
lemma dualRow_136 : dualCheckRow ⟨136, by norm_num⟩ = true := by rfl
lemma dualRow_137 : dualCheckRow ⟨137, by norm_num⟩ = true := by rfl
lemma dualRow_138 : dualCheckRow ⟨138, by norm_num⟩ = true := by rfl
lemma dualRow_139 : dualCheckRow ⟨139, by norm_num⟩ = true := by rfl
lemma dualRow_140 : dualCheckRow ⟨140, by norm_num⟩ = true := by rfl
lemma dualRow_141 : dualCheckRow ⟨141, by norm_num⟩ = true := by rfl
lemma dualRow_142 : dualCheckRow ⟨142, by norm_num⟩ = true := by rfl
lemma dualRow_143 : dualCheckRow ⟨143, by norm_num⟩ = true := by rfl
end Zpd.FzpdM2.ExamplesF3.FC
