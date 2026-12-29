import Research.Zpd.V0F3Neg073PairBase

open scoped BigOperators
open Matrix
open Zpd Zpd.FzpdM2
open Zpd.FzpdM2.ExamplesF3
open Zpd.FZPDM2.OrbitDeg4M9
open Zpd.FZPDM2.V0F3
open Zpd.FzpdM2.ExactCountCertificate

set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Zpd.FzpdM2.ExamplesF3.V0Negative.Cert073

local notation "F3" => ZMod 3

/-- Symmetry image 24 does not identify representatives 023 and 73. -/
lemma normalized_ne_073_023_24 :
    hOf96 24 • normX Cert023.v023 v023_nonline_fast ≠ normX v073 v073_nonline :=
  of_decide_eq_true rfl

/-- Symmetry image 25 does not identify representatives 023 and 73. -/
lemma normalized_ne_073_023_25 :
    hOf96 25 • normX Cert023.v023 v023_nonline_fast ≠ normX v073 v073_nonline :=
  of_decide_eq_true rfl

/-- Symmetry image 26 does not identify representatives 023 and 73. -/
lemma normalized_ne_073_023_26 :
    hOf96 26 • normX Cert023.v023 v023_nonline_fast ≠ normX v073 v073_nonline :=
  of_decide_eq_true rfl

/-- Symmetry image 27 does not identify representatives 023 and 73. -/
lemma normalized_ne_073_023_27 :
    hOf96 27 • normX Cert023.v023 v023_nonline_fast ≠ normX v073 v073_nonline :=
  of_decide_eq_true rfl

/-- Symmetry image 28 does not identify representatives 023 and 73. -/
lemma normalized_ne_073_023_28 :
    hOf96 28 • normX Cert023.v023 v023_nonline_fast ≠ normX v073 v073_nonline :=
  of_decide_eq_true rfl

/-- Symmetry image 29 does not identify representatives 023 and 73. -/
lemma normalized_ne_073_023_29 :
    hOf96 29 • normX Cert023.v023 v023_nonline_fast ≠ normX v073 v073_nonline :=
  of_decide_eq_true rfl

/-- Symmetry image 30 does not identify representatives 023 and 73. -/
lemma normalized_ne_073_023_30 :
    hOf96 30 • normX Cert023.v023 v023_nonline_fast ≠ normX v073 v073_nonline :=
  of_decide_eq_true rfl

/-- Symmetry image 31 does not identify representatives 023 and 73. -/
lemma normalized_ne_073_023_31 :
    hOf96 31 • normX Cert023.v023 v023_nonline_fast ≠ normX v073 v073_nonline :=
  of_decide_eq_true rfl

end Zpd.FzpdM2.ExamplesF3.V0Negative.Cert073
