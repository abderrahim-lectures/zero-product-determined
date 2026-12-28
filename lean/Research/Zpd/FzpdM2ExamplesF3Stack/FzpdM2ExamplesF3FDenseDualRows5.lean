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

/-- Kernel check of the dense prefix at zero tuple 160. -/
lemma dualRow_160 : dualCheckRow ⟨160, by norm_num⟩ = true :=
  dualCheckRow_of_fast (by rfl)
/-- Kernel check of the dense prefix at zero tuple 161. -/
lemma dualRow_161 : dualCheckRow ⟨161, by norm_num⟩ = true :=
  dualCheckRow_of_fast (by rfl)
/-- Kernel check of the dense prefix at zero tuple 162. -/
lemma dualRow_162 : dualCheckRow ⟨162, by norm_num⟩ = true :=
  dualCheckRow_of_fast (by rfl)
/-- Kernel check of the dense prefix at zero tuple 163. -/
lemma dualRow_163 : dualCheckRow ⟨163, by norm_num⟩ = true :=
  dualCheckRow_of_fast (by rfl)
/-- Kernel check of the dense prefix at zero tuple 164. -/
lemma dualRow_164 : dualCheckRow ⟨164, by norm_num⟩ = true :=
  dualCheckRow_of_fast (by rfl)
/-- Kernel check of the dense prefix at zero tuple 165. -/
lemma dualRow_165 : dualCheckRow ⟨165, by norm_num⟩ = true :=
  dualCheckRow_of_fast (by rfl)
/-- Kernel check of the dense prefix at zero tuple 166. -/
lemma dualRow_166 : dualCheckRow ⟨166, by norm_num⟩ = true :=
  dualCheckRow_of_fast (by rfl)
/-- Kernel check of the dense prefix at zero tuple 167. -/
lemma dualRow_167 : dualCheckRow ⟨167, by norm_num⟩ = true :=
  dualCheckRow_of_fast (by rfl)
/-- Kernel check of the dense prefix at zero tuple 168. -/
lemma dualRow_168 : dualCheckRow ⟨168, by norm_num⟩ = true :=
  dualCheckRow_of_fast (by rfl)
/-- Kernel check of the dense prefix at zero tuple 169. -/
lemma dualRow_169 : dualCheckRow ⟨169, by norm_num⟩ = true :=
  dualCheckRow_of_fast (by rfl)
/-- Kernel check of the dense prefix at zero tuple 170. -/
lemma dualRow_170 : dualCheckRow ⟨170, by norm_num⟩ = true :=
  dualCheckRow_of_fast (by rfl)
/-- Kernel check of the dense prefix at zero tuple 171. -/
lemma dualRow_171 : dualCheckRow ⟨171, by norm_num⟩ = true :=
  dualCheckRow_of_fast (by rfl)
/-- Kernel check of the dense prefix at zero tuple 172. -/
lemma dualRow_172 : dualCheckRow ⟨172, by norm_num⟩ = true :=
  dualCheckRow_of_fast (by rfl)
/-- Kernel check of the dense prefix at zero tuple 173. -/
lemma dualRow_173 : dualCheckRow ⟨173, by norm_num⟩ = true :=
  dualCheckRow_of_fast (by rfl)
/-- Kernel check of the dense prefix at zero tuple 174. -/
lemma dualRow_174 : dualCheckRow ⟨174, by norm_num⟩ = true :=
  dualCheckRow_of_fast (by rfl)
/-- Kernel check of the dense prefix at zero tuple 175. -/
lemma dualRow_175 : dualCheckRow ⟨175, by norm_num⟩ = true :=
  dualCheckRow_of_fast (by rfl)
/-- Kernel check of the dense prefix at zero tuple 176. -/
lemma dualRow_176 : dualCheckRow ⟨176, by norm_num⟩ = true :=
  dualCheckRow_of_fast (by rfl)
/-- Kernel check of the dense prefix at zero tuple 177. -/
lemma dualRow_177 : dualCheckRow ⟨177, by norm_num⟩ = true :=
  dualCheckRow_of_fast (by rfl)
/-- Kernel check of the dense prefix at zero tuple 178. -/
lemma dualRow_178 : dualCheckRow ⟨178, by norm_num⟩ = true :=
  dualCheckRow_of_fast (by rfl)
/-- Kernel check of the dense prefix at zero tuple 179. -/
lemma dualRow_179 : dualCheckRow ⟨179, by norm_num⟩ = true :=
  dualCheckRow_of_fast (by rfl)
/-- Kernel check of the dense prefix at zero tuple 180. -/
lemma dualRow_180 : dualCheckRow ⟨180, by norm_num⟩ = true :=
  dualCheckRow_of_fast (by rfl)
/-- Kernel check of the dense prefix at zero tuple 181. -/
lemma dualRow_181 : dualCheckRow ⟨181, by norm_num⟩ = true :=
  dualCheckRow_of_fast (by rfl)
/-- Kernel check of the dense prefix at zero tuple 182. -/
lemma dualRow_182 : dualCheckRow ⟨182, by norm_num⟩ = true :=
  dualCheckRow_of_fast (by rfl)
/-- Kernel check of the dense prefix at zero tuple 183. -/
lemma dualRow_183 : dualCheckRow ⟨183, by norm_num⟩ = true :=
  dualCheckRow_of_fast (by rfl)
/-- Kernel check of the dense prefix at zero tuple 184. -/
lemma dualRow_184 : dualCheckRow ⟨184, by norm_num⟩ = true :=
  dualCheckRow_of_fast (by rfl)
/-- Kernel check of the dense prefix at zero tuple 185. -/
lemma dualRow_185 : dualCheckRow ⟨185, by norm_num⟩ = true :=
  dualCheckRow_of_fast (by rfl)
/-- Kernel check of the dense prefix at zero tuple 186. -/
lemma dualRow_186 : dualCheckRow ⟨186, by norm_num⟩ = true :=
  dualCheckRow_of_fast (by rfl)
/-- Kernel check of the dense prefix at zero tuple 187. -/
lemma dualRow_187 : dualCheckRow ⟨187, by norm_num⟩ = true :=
  dualCheckRow_of_fast (by rfl)
/-- Kernel check of the dense prefix at zero tuple 188. -/
lemma dualRow_188 : dualCheckRow ⟨188, by norm_num⟩ = true :=
  dualCheckRow_of_fast (by rfl)
/-- Kernel check of the dense prefix at zero tuple 189. -/
lemma dualRow_189 : dualCheckRow ⟨189, by norm_num⟩ = true :=
  dualCheckRow_of_fast (by rfl)
/-- Kernel check of the dense prefix at zero tuple 190. -/
lemma dualRow_190 : dualCheckRow ⟨190, by norm_num⟩ = true :=
  dualCheckRow_of_fast (by rfl)
/-- Kernel check of the dense prefix at zero tuple 191. -/
lemma dualRow_191 : dualCheckRow ⟨191, by norm_num⟩ = true :=
  dualCheckRow_of_fast (by rfl)
end Zpd.FzpdM2.ExamplesF3.FDense
