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

/-- Kernel check of the dense prefix at zero tuple 0. -/
lemma dualRow_0 : dualCheckRow ⟨0, by norm_num⟩ = true := by norm_num [dualCheckRow, allFin]
/-- Kernel check of the dense prefix at zero tuple 1. -/
lemma dualRow_1 : dualCheckRow ⟨1, by norm_num⟩ = true :=
  dualCheckRow_of_fast (by rfl)
/-- Kernel check of the dense prefix at zero tuple 2. -/
lemma dualRow_2 : dualCheckRow ⟨2, by norm_num⟩ = true :=
  dualCheckRow_of_fast (by rfl)
/-- Kernel check of the dense prefix at zero tuple 3. -/
lemma dualRow_3 : dualCheckRow ⟨3, by norm_num⟩ = true :=
  dualCheckRow_of_fast (by rfl)
/-- Kernel check of the dense prefix at zero tuple 4. -/
lemma dualRow_4 : dualCheckRow ⟨4, by norm_num⟩ = true :=
  dualCheckRow_of_fast (by rfl)
/-- Kernel check of the dense prefix at zero tuple 5. -/
lemma dualRow_5 : dualCheckRow ⟨5, by norm_num⟩ = true :=
  dualCheckRow_of_fast (by rfl)
/-- Kernel check of the dense prefix at zero tuple 6. -/
lemma dualRow_6 : dualCheckRow ⟨6, by norm_num⟩ = true :=
  dualCheckRow_of_fast (by rfl)
/-- Kernel check of the dense prefix at zero tuple 7. -/
lemma dualRow_7 : dualCheckRow ⟨7, by norm_num⟩ = true :=
  dualCheckRow_of_fast (by rfl)
/-- Kernel check of the dense prefix at zero tuple 8. -/
lemma dualRow_8 : dualCheckRow ⟨8, by norm_num⟩ = true :=
  dualCheckRow_of_fast (by rfl)
/-- Kernel check of the dense prefix at zero tuple 9. -/
lemma dualRow_9 : dualCheckRow ⟨9, by norm_num⟩ = true :=
  dualCheckRow_of_fast (by rfl)
/-- Kernel check of the dense prefix at zero tuple 10. -/
lemma dualRow_10 : dualCheckRow ⟨10, by norm_num⟩ = true :=
  dualCheckRow_of_fast (by rfl)
/-- Kernel check of the dense prefix at zero tuple 11. -/
lemma dualRow_11 : dualCheckRow ⟨11, by norm_num⟩ = true :=
  dualCheckRow_of_fast (by rfl)
/-- Kernel check of the dense prefix at zero tuple 12. -/
lemma dualRow_12 : dualCheckRow ⟨12, by norm_num⟩ = true :=
  dualCheckRow_of_fast (by rfl)
/-- Kernel check of the dense prefix at zero tuple 13. -/
lemma dualRow_13 : dualCheckRow ⟨13, by norm_num⟩ = true :=
  dualCheckRow_of_fast (by rfl)
/-- Kernel check of the dense prefix at zero tuple 14. -/
lemma dualRow_14 : dualCheckRow ⟨14, by norm_num⟩ = true :=
  dualCheckRow_of_fast (by rfl)
/-- Kernel check of the dense prefix at zero tuple 15. -/
lemma dualRow_15 : dualCheckRow ⟨15, by norm_num⟩ = true :=
  dualCheckRow_of_fast (by rfl)
/-- Kernel check of the dense prefix at zero tuple 16. -/
lemma dualRow_16 : dualCheckRow ⟨16, by norm_num⟩ = true :=
  dualCheckRow_of_fast (by rfl)
/-- Kernel check of the dense prefix at zero tuple 17. -/
lemma dualRow_17 : dualCheckRow ⟨17, by norm_num⟩ = true :=
  dualCheckRow_of_fast (by rfl)
/-- Kernel check of the dense prefix at zero tuple 18. -/
lemma dualRow_18 : dualCheckRow ⟨18, by norm_num⟩ = true :=
  dualCheckRow_of_fast (by rfl)
/-- Kernel check of the dense prefix at zero tuple 19. -/
lemma dualRow_19 : dualCheckRow ⟨19, by norm_num⟩ = true :=
  dualCheckRow_of_fast (by rfl)
/-- Kernel check of the dense prefix at zero tuple 20. -/
lemma dualRow_20 : dualCheckRow ⟨20, by norm_num⟩ = true :=
  dualCheckRow_of_fast (by rfl)
/-- Kernel check of the dense prefix at zero tuple 21. -/
lemma dualRow_21 : dualCheckRow ⟨21, by norm_num⟩ = true :=
  dualCheckRow_of_fast (by rfl)
/-- Kernel check of the dense prefix at zero tuple 22. -/
lemma dualRow_22 : dualCheckRow ⟨22, by norm_num⟩ = true :=
  dualCheckRow_of_fast (by rfl)
/-- Kernel check of the dense prefix at zero tuple 23. -/
lemma dualRow_23 : dualCheckRow ⟨23, by norm_num⟩ = true :=
  dualCheckRow_of_fast (by rfl)
/-- Kernel check of the dense prefix at zero tuple 24. -/
lemma dualRow_24 : dualCheckRow ⟨24, by norm_num⟩ = true :=
  dualCheckRow_of_fast (by rfl)
/-- Kernel check of the dense prefix at zero tuple 25. -/
lemma dualRow_25 : dualCheckRow ⟨25, by norm_num⟩ = true :=
  dualCheckRow_of_fast (by rfl)
/-- Kernel check of the dense prefix at zero tuple 26. -/
lemma dualRow_26 : dualCheckRow ⟨26, by norm_num⟩ = true :=
  dualCheckRow_of_fast (by rfl)
/-- Kernel check of the dense prefix at zero tuple 27. -/
lemma dualRow_27 : dualCheckRow ⟨27, by norm_num⟩ = true :=
  dualCheckRow_of_fast (by rfl)
/-- Kernel check of the dense prefix at zero tuple 28. -/
lemma dualRow_28 : dualCheckRow ⟨28, by norm_num⟩ = true :=
  dualCheckRow_of_fast (by rfl)
/-- Kernel check of the dense prefix at zero tuple 29. -/
lemma dualRow_29 : dualCheckRow ⟨29, by norm_num⟩ = true :=
  dualCheckRow_of_fast (by rfl)
/-- Kernel check of the dense prefix at zero tuple 30. -/
lemma dualRow_30 : dualCheckRow ⟨30, by norm_num⟩ = true :=
  dualCheckRow_of_fast (by rfl)
/-- Kernel check of the dense prefix at zero tuple 31. -/
lemma dualRow_31 : dualCheckRow ⟨31, by norm_num⟩ = true :=
  dualCheckRow_of_fast (by rfl)
end Zpd.FzpdM2.ExamplesF3.FDense
