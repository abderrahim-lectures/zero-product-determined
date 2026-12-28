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

/-- Kernel check of the dense prefix at zero tuple 96. -/
lemma dualRow_96 : dualCheckRow ⟨96, by norm_num⟩ = true :=
  dualCheckRow_of_fast (by rfl)
/-- Kernel check of the dense prefix at zero tuple 97. -/
lemma dualRow_97 : dualCheckRow ⟨97, by norm_num⟩ = true :=
  dualCheckRow_of_fast (by rfl)
/-- Kernel check of the dense prefix at zero tuple 98. -/
lemma dualRow_98 : dualCheckRow ⟨98, by norm_num⟩ = true :=
  dualCheckRow_of_fast (by rfl)
/-- Kernel check of the dense prefix at zero tuple 99. -/
lemma dualRow_99 : dualCheckRow ⟨99, by norm_num⟩ = true :=
  dualCheckRow_of_fast (by rfl)
/-- Kernel check of the dense prefix at zero tuple 100. -/
lemma dualRow_100 : dualCheckRow ⟨100, by norm_num⟩ = true :=
  dualCheckRow_of_fast (by rfl)
/-- Kernel check of the dense prefix at zero tuple 101. -/
lemma dualRow_101 : dualCheckRow ⟨101, by norm_num⟩ = true :=
  dualCheckRow_of_fast (by rfl)
/-- Kernel check of the dense prefix at zero tuple 102. -/
lemma dualRow_102 : dualCheckRow ⟨102, by norm_num⟩ = true :=
  dualCheckRow_of_fast (by rfl)
/-- Kernel check of the dense prefix at zero tuple 103. -/
lemma dualRow_103 : dualCheckRow ⟨103, by norm_num⟩ = true :=
  dualCheckRow_of_fast (by rfl)
/-- Kernel check of the dense prefix at zero tuple 104. -/
lemma dualRow_104 : dualCheckRow ⟨104, by norm_num⟩ = true :=
  dualCheckRow_of_fast (by rfl)
/-- Kernel check of the dense prefix at zero tuple 105. -/
lemma dualRow_105 : dualCheckRow ⟨105, by norm_num⟩ = true :=
  dualCheckRow_of_fast (by rfl)
/-- Kernel check of the dense prefix at zero tuple 106. -/
lemma dualRow_106 : dualCheckRow ⟨106, by norm_num⟩ = true :=
  dualCheckRow_of_fast (by rfl)
/-- Kernel check of the dense prefix at zero tuple 107. -/
lemma dualRow_107 : dualCheckRow ⟨107, by norm_num⟩ = true :=
  dualCheckRow_of_fast (by rfl)
/-- Kernel check of the dense prefix at zero tuple 108. -/
lemma dualRow_108 : dualCheckRow ⟨108, by norm_num⟩ = true :=
  dualCheckRow_of_fast (by rfl)
/-- Kernel check of the dense prefix at zero tuple 109. -/
lemma dualRow_109 : dualCheckRow ⟨109, by norm_num⟩ = true :=
  dualCheckRow_of_fast (by rfl)
/-- Kernel check of the dense prefix at zero tuple 110. -/
lemma dualRow_110 : dualCheckRow ⟨110, by norm_num⟩ = true :=
  dualCheckRow_of_fast (by rfl)
/-- Kernel check of the dense prefix at zero tuple 111. -/
lemma dualRow_111 : dualCheckRow ⟨111, by norm_num⟩ = true :=
  dualCheckRow_of_fast (by rfl)
/-- Kernel check of the dense prefix at zero tuple 112. -/
lemma dualRow_112 : dualCheckRow ⟨112, by norm_num⟩ = true :=
  dualCheckRow_of_fast (by rfl)
/-- Kernel check of the dense prefix at zero tuple 113. -/
lemma dualRow_113 : dualCheckRow ⟨113, by norm_num⟩ = true :=
  dualCheckRow_of_fast (by rfl)
/-- Kernel check of the dense prefix at zero tuple 114. -/
lemma dualRow_114 : dualCheckRow ⟨114, by norm_num⟩ = true :=
  dualCheckRow_of_fast (by rfl)
/-- Kernel check of the dense prefix at zero tuple 115. -/
lemma dualRow_115 : dualCheckRow ⟨115, by norm_num⟩ = true :=
  dualCheckRow_of_fast (by rfl)
/-- Kernel check of the dense prefix at zero tuple 116. -/
lemma dualRow_116 : dualCheckRow ⟨116, by norm_num⟩ = true :=
  dualCheckRow_of_fast (by rfl)
/-- Kernel check of the dense prefix at zero tuple 117. -/
lemma dualRow_117 : dualCheckRow ⟨117, by norm_num⟩ = true :=
  dualCheckRow_of_fast (by rfl)
/-- Kernel check of the dense prefix at zero tuple 118. -/
lemma dualRow_118 : dualCheckRow ⟨118, by norm_num⟩ = true :=
  dualCheckRow_of_fast (by rfl)
/-- Kernel check of the dense prefix at zero tuple 119. -/
lemma dualRow_119 : dualCheckRow ⟨119, by norm_num⟩ = true :=
  dualCheckRow_of_fast (by rfl)
/-- Kernel check of the dense prefix at zero tuple 120. -/
lemma dualRow_120 : dualCheckRow ⟨120, by norm_num⟩ = true :=
  dualCheckRow_of_fast (by rfl)
/-- Kernel check of the dense prefix at zero tuple 121. -/
lemma dualRow_121 : dualCheckRow ⟨121, by norm_num⟩ = true :=
  dualCheckRow_of_fast (by rfl)
/-- Kernel check of the dense prefix at zero tuple 122. -/
lemma dualRow_122 : dualCheckRow ⟨122, by norm_num⟩ = true :=
  dualCheckRow_of_fast (by rfl)
/-- Kernel check of the dense prefix at zero tuple 123. -/
lemma dualRow_123 : dualCheckRow ⟨123, by norm_num⟩ = true :=
  dualCheckRow_of_fast (by rfl)
/-- Kernel check of the dense prefix at zero tuple 124. -/
lemma dualRow_124 : dualCheckRow ⟨124, by norm_num⟩ = true :=
  dualCheckRow_of_fast (by rfl)
/-- Kernel check of the dense prefix at zero tuple 125. -/
lemma dualRow_125 : dualCheckRow ⟨125, by norm_num⟩ = true :=
  dualCheckRow_of_fast (by rfl)
/-- Kernel check of the dense prefix at zero tuple 126. -/
lemma dualRow_126 : dualCheckRow ⟨126, by norm_num⟩ = true :=
  dualCheckRow_of_fast (by rfl)
/-- Kernel check of the dense prefix at zero tuple 127. -/
lemma dualRow_127 : dualCheckRow ⟨127, by norm_num⟩ = true :=
  dualCheckRow_of_fast (by rfl)
end Zpd.FzpdM2.ExamplesF3.FDense
