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

/-- Kernel check of the dense prefix at zero tuple 32. -/
lemma dualRow_32 : dualCheckRow ⟨32, by norm_num⟩ = true :=
  dualCheckRow_of_fast (by rfl)
/-- Kernel check of the dense prefix at zero tuple 33. -/
lemma dualRow_33 : dualCheckRow ⟨33, by norm_num⟩ = true :=
  dualCheckRow_of_fast (by rfl)
/-- Kernel check of the dense prefix at zero tuple 34. -/
lemma dualRow_34 : dualCheckRow ⟨34, by norm_num⟩ = true :=
  dualCheckRow_of_fast (by rfl)
/-- Kernel check of the dense prefix at zero tuple 35. -/
lemma dualRow_35 : dualCheckRow ⟨35, by norm_num⟩ = true :=
  dualCheckRow_of_fast (by rfl)
/-- Kernel check of the dense prefix at zero tuple 36. -/
lemma dualRow_36 : dualCheckRow ⟨36, by norm_num⟩ = true :=
  dualCheckRow_of_fast (by rfl)
/-- Kernel check of the dense prefix at zero tuple 37. -/
lemma dualRow_37 : dualCheckRow ⟨37, by norm_num⟩ = true :=
  dualCheckRow_of_fast (by rfl)
/-- Kernel check of the dense prefix at zero tuple 38. -/
lemma dualRow_38 : dualCheckRow ⟨38, by norm_num⟩ = true :=
  dualCheckRow_of_fast (by rfl)
/-- Kernel check of the dense prefix at zero tuple 39. -/
lemma dualRow_39 : dualCheckRow ⟨39, by norm_num⟩ = true :=
  dualCheckRow_of_fast (by rfl)
/-- Kernel check of the dense prefix at zero tuple 40. -/
lemma dualRow_40 : dualCheckRow ⟨40, by norm_num⟩ = true :=
  dualCheckRow_of_fast (by rfl)
/-- Kernel check of the dense prefix at zero tuple 41. -/
lemma dualRow_41 : dualCheckRow ⟨41, by norm_num⟩ = true :=
  dualCheckRow_of_fast (by rfl)
/-- Kernel check of the dense prefix at zero tuple 42. -/
lemma dualRow_42 : dualCheckRow ⟨42, by norm_num⟩ = true :=
  dualCheckRow_of_fast (by rfl)
/-- Kernel check of the dense prefix at zero tuple 43. -/
lemma dualRow_43 : dualCheckRow ⟨43, by norm_num⟩ = true :=
  dualCheckRow_of_fast (by rfl)
/-- Kernel check of the dense prefix at zero tuple 44. -/
lemma dualRow_44 : dualCheckRow ⟨44, by norm_num⟩ = true :=
  dualCheckRow_of_fast (by rfl)
/-- Kernel check of the dense prefix at zero tuple 45. -/
lemma dualRow_45 : dualCheckRow ⟨45, by norm_num⟩ = true :=
  dualCheckRow_of_fast (by rfl)
/-- Kernel check of the dense prefix at zero tuple 46. -/
lemma dualRow_46 : dualCheckRow ⟨46, by norm_num⟩ = true :=
  dualCheckRow_of_fast (by rfl)
/-- Kernel check of the dense prefix at zero tuple 47. -/
lemma dualRow_47 : dualCheckRow ⟨47, by norm_num⟩ = true :=
  dualCheckRow_of_fast (by rfl)
/-- Kernel check of the dense prefix at zero tuple 48. -/
lemma dualRow_48 : dualCheckRow ⟨48, by norm_num⟩ = true :=
  dualCheckRow_of_fast (by rfl)
/-- Kernel check of the dense prefix at zero tuple 49. -/
lemma dualRow_49 : dualCheckRow ⟨49, by norm_num⟩ = true :=
  dualCheckRow_of_fast (by rfl)
/-- Kernel check of the dense prefix at zero tuple 50. -/
lemma dualRow_50 : dualCheckRow ⟨50, by norm_num⟩ = true :=
  dualCheckRow_of_fast (by rfl)
/-- Kernel check of the dense prefix at zero tuple 51. -/
lemma dualRow_51 : dualCheckRow ⟨51, by norm_num⟩ = true :=
  dualCheckRow_of_fast (by rfl)
/-- Kernel check of the dense prefix at zero tuple 52. -/
lemma dualRow_52 : dualCheckRow ⟨52, by norm_num⟩ = true :=
  dualCheckRow_of_fast (by rfl)
/-- Kernel check of the dense prefix at zero tuple 53. -/
lemma dualRow_53 : dualCheckRow ⟨53, by norm_num⟩ = true :=
  dualCheckRow_of_fast (by rfl)
/-- Kernel check of the dense prefix at zero tuple 54. -/
lemma dualRow_54 : dualCheckRow ⟨54, by norm_num⟩ = true :=
  dualCheckRow_of_fast (by rfl)
/-- Kernel check of the dense prefix at zero tuple 55. -/
lemma dualRow_55 : dualCheckRow ⟨55, by norm_num⟩ = true :=
  dualCheckRow_of_fast (by rfl)
/-- Kernel check of the dense prefix at zero tuple 56. -/
lemma dualRow_56 : dualCheckRow ⟨56, by norm_num⟩ = true :=
  dualCheckRow_of_fast (by rfl)
/-- Kernel check of the dense prefix at zero tuple 57. -/
lemma dualRow_57 : dualCheckRow ⟨57, by norm_num⟩ = true :=
  dualCheckRow_of_fast (by rfl)
/-- Kernel check of the dense prefix at zero tuple 58. -/
lemma dualRow_58 : dualCheckRow ⟨58, by norm_num⟩ = true :=
  dualCheckRow_of_fast (by rfl)
/-- Kernel check of the dense prefix at zero tuple 59. -/
lemma dualRow_59 : dualCheckRow ⟨59, by norm_num⟩ = true :=
  dualCheckRow_of_fast (by rfl)
/-- Kernel check of the dense prefix at zero tuple 60. -/
lemma dualRow_60 : dualCheckRow ⟨60, by norm_num⟩ = true :=
  dualCheckRow_of_fast (by rfl)
/-- Kernel check of the dense prefix at zero tuple 61. -/
lemma dualRow_61 : dualCheckRow ⟨61, by norm_num⟩ = true :=
  dualCheckRow_of_fast (by rfl)
/-- Kernel check of the dense prefix at zero tuple 62. -/
lemma dualRow_62 : dualCheckRow ⟨62, by norm_num⟩ = true :=
  dualCheckRow_of_fast (by rfl)
/-- Kernel check of the dense prefix at zero tuple 63. -/
lemma dualRow_63 : dualCheckRow ⟨63, by norm_num⟩ = true :=
  dualCheckRow_of_fast (by rfl)
end Zpd.FzpdM2.ExamplesF3.FDense
