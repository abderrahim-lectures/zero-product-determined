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

/-- Kernel check of the dense prefix at zero tuple 128. -/
lemma dualRow_128 : dualCheckRow ⟨128, by norm_num⟩ = true :=
  dualCheckRow_of_fast (by rfl)
/-- Kernel check of the dense prefix at zero tuple 129. -/
lemma dualRow_129 : dualCheckRow ⟨129, by norm_num⟩ = true :=
  dualCheckRow_of_fast (by rfl)
/-- Kernel check of the dense prefix at zero tuple 130. -/
lemma dualRow_130 : dualCheckRow ⟨130, by norm_num⟩ = true :=
  dualCheckRow_of_fast (by rfl)
/-- Kernel check of the dense prefix at zero tuple 131. -/
lemma dualRow_131 : dualCheckRow ⟨131, by norm_num⟩ = true :=
  dualCheckRow_of_fast (by rfl)
/-- Kernel check of the dense prefix at zero tuple 132. -/
lemma dualRow_132 : dualCheckRow ⟨132, by norm_num⟩ = true :=
  dualCheckRow_of_fast (by rfl)
/-- Kernel check of the dense prefix at zero tuple 133. -/
lemma dualRow_133 : dualCheckRow ⟨133, by norm_num⟩ = true :=
  dualCheckRow_of_fast (by rfl)
/-- Kernel check of the dense prefix at zero tuple 134. -/
lemma dualRow_134 : dualCheckRow ⟨134, by norm_num⟩ = true :=
  dualCheckRow_of_fast (by rfl)
/-- Kernel check of the dense prefix at zero tuple 135. -/
lemma dualRow_135 : dualCheckRow ⟨135, by norm_num⟩ = true :=
  dualCheckRow_of_fast (by rfl)
/-- Kernel check of the dense prefix at zero tuple 136. -/
lemma dualRow_136 : dualCheckRow ⟨136, by norm_num⟩ = true :=
  dualCheckRow_of_fast (by rfl)
/-- Kernel check of the dense prefix at zero tuple 137. -/
lemma dualRow_137 : dualCheckRow ⟨137, by norm_num⟩ = true :=
  dualCheckRow_of_fast (by rfl)
/-- Kernel check of the dense prefix at zero tuple 138. -/
lemma dualRow_138 : dualCheckRow ⟨138, by norm_num⟩ = true :=
  dualCheckRow_of_fast (by rfl)
/-- Kernel check of the dense prefix at zero tuple 139. -/
lemma dualRow_139 : dualCheckRow ⟨139, by norm_num⟩ = true :=
  dualCheckRow_of_fast (by rfl)
/-- Kernel check of the dense prefix at zero tuple 140. -/
lemma dualRow_140 : dualCheckRow ⟨140, by norm_num⟩ = true :=
  dualCheckRow_of_fast (by rfl)
/-- Kernel check of the dense prefix at zero tuple 141. -/
lemma dualRow_141 : dualCheckRow ⟨141, by norm_num⟩ = true :=
  dualCheckRow_of_fast (by rfl)
/-- Kernel check of the dense prefix at zero tuple 142. -/
lemma dualRow_142 : dualCheckRow ⟨142, by norm_num⟩ = true :=
  dualCheckRow_of_fast (by rfl)
/-- Kernel check of the dense prefix at zero tuple 143. -/
lemma dualRow_143 : dualCheckRow ⟨143, by norm_num⟩ = true :=
  dualCheckRow_of_fast (by rfl)
/-- Kernel check of the dense prefix at zero tuple 144. -/
lemma dualRow_144 : dualCheckRow ⟨144, by norm_num⟩ = true :=
  dualCheckRow_of_fast (by rfl)
/-- Kernel check of the dense prefix at zero tuple 145. -/
lemma dualRow_145 : dualCheckRow ⟨145, by norm_num⟩ = true :=
  dualCheckRow_of_fast (by rfl)
/-- Kernel check of the dense prefix at zero tuple 146. -/
lemma dualRow_146 : dualCheckRow ⟨146, by norm_num⟩ = true :=
  dualCheckRow_of_fast (by rfl)
/-- Kernel check of the dense prefix at zero tuple 147. -/
lemma dualRow_147 : dualCheckRow ⟨147, by norm_num⟩ = true :=
  dualCheckRow_of_fast (by rfl)
/-- Kernel check of the dense prefix at zero tuple 148. -/
lemma dualRow_148 : dualCheckRow ⟨148, by norm_num⟩ = true :=
  dualCheckRow_of_fast (by rfl)
/-- Kernel check of the dense prefix at zero tuple 149. -/
lemma dualRow_149 : dualCheckRow ⟨149, by norm_num⟩ = true :=
  dualCheckRow_of_fast (by rfl)
/-- Kernel check of the dense prefix at zero tuple 150. -/
lemma dualRow_150 : dualCheckRow ⟨150, by norm_num⟩ = true :=
  dualCheckRow_of_fast (by rfl)
/-- Kernel check of the dense prefix at zero tuple 151. -/
lemma dualRow_151 : dualCheckRow ⟨151, by norm_num⟩ = true :=
  dualCheckRow_of_fast (by rfl)
/-- Kernel check of the dense prefix at zero tuple 152. -/
lemma dualRow_152 : dualCheckRow ⟨152, by norm_num⟩ = true :=
  dualCheckRow_of_fast (by rfl)
/-- Kernel check of the dense prefix at zero tuple 153. -/
lemma dualRow_153 : dualCheckRow ⟨153, by norm_num⟩ = true :=
  dualCheckRow_of_fast (by rfl)
/-- Kernel check of the dense prefix at zero tuple 154. -/
lemma dualRow_154 : dualCheckRow ⟨154, by norm_num⟩ = true :=
  dualCheckRow_of_fast (by rfl)
/-- Kernel check of the dense prefix at zero tuple 155. -/
lemma dualRow_155 : dualCheckRow ⟨155, by norm_num⟩ = true :=
  dualCheckRow_of_fast (by rfl)
/-- Kernel check of the dense prefix at zero tuple 156. -/
lemma dualRow_156 : dualCheckRow ⟨156, by norm_num⟩ = true :=
  dualCheckRow_of_fast (by rfl)
/-- Kernel check of the dense prefix at zero tuple 157. -/
lemma dualRow_157 : dualCheckRow ⟨157, by norm_num⟩ = true :=
  dualCheckRow_of_fast (by rfl)
/-- Kernel check of the dense prefix at zero tuple 158. -/
lemma dualRow_158 : dualCheckRow ⟨158, by norm_num⟩ = true :=
  dualCheckRow_of_fast (by rfl)
/-- Kernel check of the dense prefix at zero tuple 159. -/
lemma dualRow_159 : dualCheckRow ⟨159, by norm_num⟩ = true :=
  dualCheckRow_of_fast (by rfl)
end Zpd.FzpdM2.ExamplesF3.FDense
