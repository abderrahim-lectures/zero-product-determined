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

lemma dualRow_112 : dualCheckRow ⟨112, by norm_num⟩ = true := by rfl
lemma dualRow_113 : dualCheckRow ⟨113, by norm_num⟩ = true := by rfl
lemma dualRow_114 : dualCheckRow ⟨114, by norm_num⟩ = true := by rfl
lemma dualRow_115 : dualCheckRow ⟨115, by norm_num⟩ = true := by rfl
lemma dualRow_116 : dualCheckRow ⟨116, by norm_num⟩ = true := by rfl
lemma dualRow_117 : dualCheckRow ⟨117, by norm_num⟩ = true := by rfl
lemma dualRow_118 : dualCheckRow ⟨118, by norm_num⟩ = true := by rfl
lemma dualRow_119 : dualCheckRow ⟨119, by norm_num⟩ = true := by rfl
lemma dualRow_120 : dualCheckRow ⟨120, by norm_num⟩ = true := by rfl
lemma dualRow_121 : dualCheckRow ⟨121, by norm_num⟩ = true := by rfl
lemma dualRow_122 : dualCheckRow ⟨122, by norm_num⟩ = true := by rfl
lemma dualRow_123 : dualCheckRow ⟨123, by norm_num⟩ = true := by rfl
lemma dualRow_124 : dualCheckRow ⟨124, by norm_num⟩ = true := by rfl
lemma dualRow_125 : dualCheckRow ⟨125, by norm_num⟩ = true := by rfl
lemma dualRow_126 : dualCheckRow ⟨126, by norm_num⟩ = true := by rfl
lemma dualRow_127 : dualCheckRow ⟨127, by norm_num⟩ = true := by rfl
end Zpd.FzpdM2.ExamplesF3.FC
