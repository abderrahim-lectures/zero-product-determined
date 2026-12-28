import FzpdM2ExamplesF3FDenseDualDef
import FzpdM2ExamplesF3FDenseFastZero

open scoped BigOperators
open Matrix
open Zpd Zpd.FzpdM2
open Zpd.FzpdM2.Squarefree4
open Zpd.FZPDM2.Bits4
open Module
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000
namespace Zpd.FzpdM2.ExamplesF3.FDense
open Zpd.FzpdM2.ExamplesF3
local notation "F3" => ZMod 3
local notation "α" => fdensecoeff (ZMod 3)

/-- Kernel check of the dense prefix at zero tuple 64. -/
lemma dualRow_64 : dualCheckRow ⟨64, by norm_num⟩ = true :=
  dualCheckRow_of_fast (by rfl)
/-- Kernel check of the dense prefix at zero tuple 65. -/
lemma dualRow_65 : dualCheckRow ⟨65, by norm_num⟩ = true :=
  dualCheckRow_of_fast (by rfl)
/-- Kernel check of the dense prefix at zero tuple 66. -/
lemma dualRow_66 : dualCheckRow ⟨66, by norm_num⟩ = true :=
  dualCheckRow_of_fast (by rfl)
/-- Kernel check of the dense prefix at zero tuple 67. -/
lemma dualRow_67 : dualCheckRow ⟨67, by norm_num⟩ = true :=
  dualCheckRow_of_fast (by rfl)
/-- Kernel check of the dense prefix at zero tuple 68. -/
lemma dualRow_68 : dualCheckRow ⟨68, by norm_num⟩ = true :=
  dualCheckRow_of_fast (by rfl)
/-- Kernel check of the dense prefix at zero tuple 69. -/
lemma dualRow_69 : dualCheckRow ⟨69, by norm_num⟩ = true :=
  dualCheckRow_of_fast (by rfl)
/-- Kernel check of the dense prefix at zero tuple 70. -/
lemma dualRow_70 : dualCheckRow ⟨70, by norm_num⟩ = true :=
  dualCheckRow_of_fast (by rfl)
/-- Kernel check of the dense prefix at zero tuple 71. -/
lemma dualRow_71 : dualCheckRow ⟨71, by norm_num⟩ = true :=
  dualCheckRow_of_fast (by rfl)
/-- Kernel check of the dense prefix at zero tuple 72. -/
lemma dualRow_72 : dualCheckRow ⟨72, by norm_num⟩ = true :=
  dualCheckRow_of_fast (by rfl)
/-- Kernel check of the dense prefix at zero tuple 73. -/
lemma dualRow_73 : dualCheckRow ⟨73, by norm_num⟩ = true :=
  dualCheckRow_of_fast (by rfl)
/-- Kernel check of the dense prefix at zero tuple 74. -/
lemma dualRow_74 : dualCheckRow ⟨74, by norm_num⟩ = true :=
  dualCheckRow_of_fast (by rfl)
/-- Kernel check of the dense prefix at zero tuple 75. -/
lemma dualRow_75 : dualCheckRow ⟨75, by norm_num⟩ = true :=
  dualCheckRow_of_fast (by rfl)
/-- Kernel check of the dense prefix at zero tuple 76. -/
lemma dualRow_76 : dualCheckRow ⟨76, by norm_num⟩ = true :=
  dualCheckRow_of_fast (by rfl)
/-- Kernel check of the dense prefix at zero tuple 77. -/
lemma dualRow_77 : dualCheckRow ⟨77, by norm_num⟩ = true :=
  dualCheckRow_of_fast (by rfl)
/-- Kernel check of the dense prefix at zero tuple 78. -/
lemma dualRow_78 : dualCheckRow ⟨78, by norm_num⟩ = true :=
  dualCheckRow_of_fast (by rfl)
/-- Kernel check of the dense prefix at zero tuple 79. -/
lemma dualRow_79 : dualCheckRow ⟨79, by norm_num⟩ = true :=
  dualCheckRow_of_fast (by rfl)
/-- Kernel check of the dense prefix at zero tuple 80. -/
lemma dualRow_80 : dualCheckRow ⟨80, by norm_num⟩ = true :=
  dualCheckRow_of_fast (by rfl)
/-- Kernel check of the dense prefix at zero tuple 81. -/
lemma dualRow_81 : dualCheckRow ⟨81, by norm_num⟩ = true :=
  dualCheckRow_of_fast (by rfl)
/-- Kernel check of the dense prefix at zero tuple 82. -/
lemma dualRow_82 : dualCheckRow ⟨82, by norm_num⟩ = true :=
  dualCheckRow_of_fast (by rfl)
/-- Kernel check of the dense prefix at zero tuple 83. -/
lemma dualRow_83 : dualCheckRow ⟨83, by norm_num⟩ = true :=
  dualCheckRow_of_fast (by rfl)
/-- Kernel check of the dense prefix at zero tuple 84. -/
lemma dualRow_84 : dualCheckRow ⟨84, by norm_num⟩ = true :=
  dualCheckRow_of_fast (by rfl)
/-- Kernel check of the dense prefix at zero tuple 85. -/
lemma dualRow_85 : dualCheckRow ⟨85, by norm_num⟩ = true :=
  dualCheckRow_of_fast (by rfl)
/-- Kernel check of the dense prefix at zero tuple 86. -/
lemma dualRow_86 : dualCheckRow ⟨86, by norm_num⟩ = true :=
  dualCheckRow_of_fast (by rfl)
/-- Kernel check of the dense prefix at zero tuple 87. -/
lemma dualRow_87 : dualCheckRow ⟨87, by norm_num⟩ = true :=
  dualCheckRow_of_fast (by rfl)
/-- Kernel check of the dense prefix at zero tuple 88. -/
lemma dualRow_88 : dualCheckRow ⟨88, by norm_num⟩ = true :=
  dualCheckRow_of_fast (by rfl)
/-- Kernel check of the dense prefix at zero tuple 89. -/
lemma dualRow_89 : dualCheckRow ⟨89, by norm_num⟩ = true :=
  dualCheckRow_of_fast (by rfl)
/-- Kernel check of the dense prefix at zero tuple 90. -/
lemma dualRow_90 : dualCheckRow ⟨90, by norm_num⟩ = true :=
  dualCheckRow_of_fast (by rfl)
/-- Kernel check of the dense prefix at zero tuple 91. -/
lemma dualRow_91 : dualCheckRow ⟨91, by norm_num⟩ = true :=
  dualCheckRow_of_fast (by rfl)
/-- Kernel check of the dense prefix at zero tuple 92. -/
lemma dualRow_92 : dualCheckRow ⟨92, by norm_num⟩ = true :=
  dualCheckRow_of_fast (by rfl)
/-- Kernel check of the dense prefix at zero tuple 93. -/
lemma dualRow_93 : dualCheckRow ⟨93, by norm_num⟩ = true :=
  dualCheckRow_of_fast (by rfl)
/-- Kernel check of the dense prefix at zero tuple 94. -/
lemma dualRow_94 : dualCheckRow ⟨94, by norm_num⟩ = true :=
  dualCheckRow_of_fast (by rfl)
/-- Kernel check of the dense prefix at zero tuple 95. -/
lemma dualRow_95 : dualCheckRow ⟨95, by norm_num⟩ = true :=
  dualCheckRow_of_fast (by rfl)
end Zpd.FzpdM2.ExamplesF3.FDense
