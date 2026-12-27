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

lemma dualRow_64 : dualCheckRow ⟨64, by norm_num⟩ = true := by rfl
lemma dualRow_65 : dualCheckRow ⟨65, by norm_num⟩ = true := by rfl
lemma dualRow_66 : dualCheckRow ⟨66, by norm_num⟩ = true := by rfl
lemma dualRow_67 : dualCheckRow ⟨67, by norm_num⟩ = true := by rfl
lemma dualRow_68 : dualCheckRow ⟨68, by norm_num⟩ = true := by rfl
lemma dualRow_69 : dualCheckRow ⟨69, by norm_num⟩ = true := by rfl
lemma dualRow_70 : dualCheckRow ⟨70, by norm_num⟩ = true := by rfl
lemma dualRow_71 : dualCheckRow ⟨71, by norm_num⟩ = true := by rfl
lemma dualRow_72 : dualCheckRow ⟨72, by norm_num⟩ = true := by rfl
lemma dualRow_73 : dualCheckRow ⟨73, by norm_num⟩ = true := by rfl
lemma dualRow_74 : dualCheckRow ⟨74, by norm_num⟩ = true := by rfl
lemma dualRow_75 : dualCheckRow ⟨75, by norm_num⟩ = true := by rfl
lemma dualRow_76 : dualCheckRow ⟨76, by norm_num⟩ = true := by rfl
lemma dualRow_77 : dualCheckRow ⟨77, by norm_num⟩ = true := by rfl
lemma dualRow_78 : dualCheckRow ⟨78, by norm_num⟩ = true := by rfl
lemma dualRow_79 : dualCheckRow ⟨79, by norm_num⟩ = true := by rfl
end Zpd.FzpdM2.ExamplesF3.FC
