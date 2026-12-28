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

/-- Kernel check of the dense prefix at zero tuple 192. -/
lemma dualRow_192 : dualCheckRow ⟨192, by norm_num⟩ = true :=
  dualCheckRow_of_fast (by rfl)
/-- Kernel check of the dense prefix at zero tuple 193. -/
lemma dualRow_193 : dualCheckRow ⟨193, by norm_num⟩ = true :=
  dualCheckRow_of_fast (by rfl)
/-- Kernel check of the dense prefix at zero tuple 194. -/
lemma dualRow_194 : dualCheckRow ⟨194, by norm_num⟩ = true :=
  dualCheckRow_of_fast (by rfl)
/-- Kernel check of the dense prefix at zero tuple 195. -/
lemma dualRow_195 : dualCheckRow ⟨195, by norm_num⟩ = true :=
  dualCheckRow_of_fast (by rfl)
/-- Kernel check of the dense prefix at zero tuple 196. -/
lemma dualRow_196 : dualCheckRow ⟨196, by norm_num⟩ = true :=
  dualCheckRow_of_fast (by rfl)
/-- Kernel check of the dense prefix at zero tuple 197. -/
lemma dualRow_197 : dualCheckRow ⟨197, by norm_num⟩ = true :=
  dualCheckRow_of_fast (by rfl)
/-- Kernel check of the dense prefix at zero tuple 198. -/
lemma dualRow_198 : dualCheckRow ⟨198, by norm_num⟩ = true :=
  dualCheckRow_of_fast (by rfl)
/-- Kernel check of the dense prefix at zero tuple 199. -/
lemma dualRow_199 : dualCheckRow ⟨199, by norm_num⟩ = true :=
  dualCheckRow_of_fast (by rfl)
/-- Kernel check of the dense prefix at zero tuple 200. -/
lemma dualRow_200 : dualCheckRow ⟨200, by norm_num⟩ = true :=
  dualCheckRow_of_fast (by rfl)
/-- Kernel check of the dense prefix at zero tuple 201. -/
lemma dualRow_201 : dualCheckRow ⟨201, by norm_num⟩ = true :=
  dualCheckRow_of_fast (by rfl)
/-- Kernel check of the dense prefix at zero tuple 202. -/
lemma dualRow_202 : dualCheckRow ⟨202, by norm_num⟩ = true :=
  dualCheckRow_of_fast (by rfl)
/-- Kernel check of the dense prefix at zero tuple 203. -/
lemma dualRow_203 : dualCheckRow ⟨203, by norm_num⟩ = true :=
  dualCheckRow_of_fast (by rfl)
/-- Kernel check of the dense prefix at zero tuple 204. -/
lemma dualRow_204 : dualCheckRow ⟨204, by norm_num⟩ = true :=
  dualCheckRow_of_fast (by rfl)
/-- Kernel check of the dense prefix at zero tuple 205. -/
lemma dualRow_205 : dualCheckRow ⟨205, by norm_num⟩ = true :=
  dualCheckRow_of_fast (by rfl)
/-- Kernel check of the dense prefix at zero tuple 206. -/
lemma dualRow_206 : dualCheckRow ⟨206, by norm_num⟩ = true :=
  dualCheckRow_of_fast (by rfl)
/-- Kernel check of the dense prefix at zero tuple 207. -/
lemma dualRow_207 : dualCheckRow ⟨207, by norm_num⟩ = true :=
  dualCheckRow_of_fast (by rfl)
/-- Kernel check of the dense prefix at zero tuple 208. -/
lemma dualRow_208 : dualCheckRow ⟨208, by norm_num⟩ = true :=
  dualCheckRow_of_fast (by rfl)
/-- Kernel check of the dense prefix at zero tuple 209. -/
lemma dualRow_209 : dualCheckRow ⟨209, by norm_num⟩ = true :=
  dualCheckRow_of_fast (by rfl)
/-- Kernel check of the dense prefix at zero tuple 210. -/
lemma dualRow_210 : dualCheckRow ⟨210, by norm_num⟩ = true :=
  dualCheckRow_of_fast (by rfl)
/-- Kernel check of the dense prefix at zero tuple 211. -/
lemma dualRow_211 : dualCheckRow ⟨211, by norm_num⟩ = true :=
  dualCheckRow_of_fast (by rfl)
/-- Kernel check of the dense prefix at zero tuple 212. -/
lemma dualRow_212 : dualCheckRow ⟨212, by norm_num⟩ = true :=
  dualCheckRow_of_fast (by rfl)
/-- Kernel check of the dense prefix at zero tuple 213. -/
lemma dualRow_213 : dualCheckRow ⟨213, by norm_num⟩ = true :=
  dualCheckRow_of_fast (by rfl)
/-- Kernel check of the dense prefix at zero tuple 214. -/
lemma dualRow_214 : dualCheckRow ⟨214, by norm_num⟩ = true :=
  dualCheckRow_of_fast (by rfl)
/-- Kernel check of the dense prefix at zero tuple 215. -/
lemma dualRow_215 : dualCheckRow ⟨215, by norm_num⟩ = true :=
  dualCheckRow_of_fast (by rfl)
/-- Kernel check of the dense prefix at zero tuple 216. -/
lemma dualRow_216 : dualCheckRow ⟨216, by norm_num⟩ = true :=
  dualCheckRow_of_fast (by rfl)
/-- Kernel check of the dense prefix at zero tuple 217. -/
lemma dualRow_217 : dualCheckRow ⟨217, by norm_num⟩ = true :=
  dualCheckRow_of_fast (by rfl)
/-- Kernel check of the dense prefix at zero tuple 218. -/
lemma dualRow_218 : dualCheckRow ⟨218, by norm_num⟩ = true :=
  dualCheckRow_of_fast (by rfl)
/-- Kernel check of the dense prefix at zero tuple 219. -/
lemma dualRow_219 : dualCheckRow ⟨219, by norm_num⟩ = true :=
  dualCheckRow_of_fast (by rfl)
/-- Kernel check of the dense prefix at zero tuple 220. -/
lemma dualRow_220 : dualCheckRow ⟨220, by norm_num⟩ = true :=
  dualCheckRow_of_fast (by rfl)
/-- Kernel check of the dense prefix at zero tuple 221. -/
lemma dualRow_221 : dualCheckRow ⟨221, by norm_num⟩ = true :=
  dualCheckRow_of_fast (by rfl)
/-- Kernel check of the dense prefix at zero tuple 222. -/
lemma dualRow_222 : dualCheckRow ⟨222, by norm_num⟩ = true :=
  dualCheckRow_of_fast (by rfl)
/-- Kernel check of the dense prefix at zero tuple 223. -/
lemma dualRow_223 : dualCheckRow ⟨223, by norm_num⟩ = true :=
  dualCheckRow_of_fast (by rfl)
end Zpd.FzpdM2.ExamplesF3.FDense
