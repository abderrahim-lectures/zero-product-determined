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

/-- Symmetry image 40 does not identify representatives 023 and 73. -/
lemma normalized_ne_073_023_40 :
    hOf96 40 • normX Cert023.v023 v023_nonline_fast ≠ normX v073 v073_nonline :=
  of_decide_eq_true rfl

/-- Symmetry image 41 does not identify representatives 023 and 73. -/
lemma normalized_ne_073_023_41 :
    hOf96 41 • normX Cert023.v023 v023_nonline_fast ≠ normX v073 v073_nonline :=
  of_decide_eq_true rfl

/-- Symmetry image 42 does not identify representatives 023 and 73. -/
lemma normalized_ne_073_023_42 :
    hOf96 42 • normX Cert023.v023 v023_nonline_fast ≠ normX v073 v073_nonline :=
  of_decide_eq_true rfl

/-- Symmetry image 43 does not identify representatives 023 and 73. -/
lemma normalized_ne_073_023_43 :
    hOf96 43 • normX Cert023.v023 v023_nonline_fast ≠ normX v073 v073_nonline :=
  of_decide_eq_true rfl

/-- Symmetry image 44 does not identify representatives 023 and 73. -/
lemma normalized_ne_073_023_44 :
    hOf96 44 • normX Cert023.v023 v023_nonline_fast ≠ normX v073 v073_nonline :=
  of_decide_eq_true rfl

/-- Symmetry image 45 does not identify representatives 023 and 73. -/
lemma normalized_ne_073_023_45 :
    hOf96 45 • normX Cert023.v023 v023_nonline_fast ≠ normX v073 v073_nonline :=
  of_decide_eq_true rfl

/-- Symmetry image 46 does not identify representatives 023 and 73. -/
lemma normalized_ne_073_023_46 :
    hOf96 46 • normX Cert023.v023 v023_nonline_fast ≠ normX v073 v073_nonline :=
  of_decide_eq_true rfl

/-- Symmetry image 47 does not identify representatives 023 and 73. -/
lemma normalized_ne_073_023_47 :
    hOf96 47 • normX Cert023.v023 v023_nonline_fast ≠ normX v073 v073_nonline :=
  of_decide_eq_true rfl

end Zpd.FzpdM2.ExamplesF3.V0Negative.Cert073
