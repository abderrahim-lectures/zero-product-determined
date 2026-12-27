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

lemma dualRow_96 : dualCheckRow ⟨96, by norm_num⟩ = true := by rfl
lemma dualRow_97 : dualCheckRow ⟨97, by norm_num⟩ = true := by rfl
lemma dualRow_98 : dualCheckRow ⟨98, by norm_num⟩ = true := by rfl
lemma dualRow_99 : dualCheckRow ⟨99, by norm_num⟩ = true := by rfl
lemma dualRow_100 : dualCheckRow ⟨100, by norm_num⟩ = true := by rfl
lemma dualRow_101 : dualCheckRow ⟨101, by norm_num⟩ = true := by rfl
lemma dualRow_102 : dualCheckRow ⟨102, by norm_num⟩ = true := by rfl
lemma dualRow_103 : dualCheckRow ⟨103, by norm_num⟩ = true := by rfl
lemma dualRow_104 : dualCheckRow ⟨104, by norm_num⟩ = true := by rfl
lemma dualRow_105 : dualCheckRow ⟨105, by norm_num⟩ = true := by rfl
lemma dualRow_106 : dualCheckRow ⟨106, by norm_num⟩ = true := by rfl
lemma dualRow_107 : dualCheckRow ⟨107, by norm_num⟩ = true := by rfl
lemma dualRow_108 : dualCheckRow ⟨108, by norm_num⟩ = true := by rfl
lemma dualRow_109 : dualCheckRow ⟨109, by norm_num⟩ = true := by rfl
lemma dualRow_110 : dualCheckRow ⟨110, by norm_num⟩ = true := by rfl
lemma dualRow_111 : dualCheckRow ⟨111, by norm_num⟩ = true := by rfl
end Zpd.FzpdM2.ExamplesF3.FC
