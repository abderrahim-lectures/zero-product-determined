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

/-- Symmetry image 8 does not identify representatives 000 and 73. -/
lemma normalized_ne_073_000_08 :
    hOf96 8 • normX Cert000.v000 v000_nonline_fast ≠ normX v073 v073_nonline :=
  of_decide_eq_true rfl

/-- Symmetry image 9 does not identify representatives 000 and 73. -/
lemma normalized_ne_073_000_09 :
    hOf96 9 • normX Cert000.v000 v000_nonline_fast ≠ normX v073 v073_nonline :=
  of_decide_eq_true rfl

/-- Symmetry image 10 does not identify representatives 000 and 73. -/
lemma normalized_ne_073_000_10 :
    hOf96 10 • normX Cert000.v000 v000_nonline_fast ≠ normX v073 v073_nonline :=
  of_decide_eq_true rfl

/-- Symmetry image 11 does not identify representatives 000 and 73. -/
lemma normalized_ne_073_000_11 :
    hOf96 11 • normX Cert000.v000 v000_nonline_fast ≠ normX v073 v073_nonline :=
  of_decide_eq_true rfl

/-- Symmetry image 12 does not identify representatives 000 and 73. -/
lemma normalized_ne_073_000_12 :
    hOf96 12 • normX Cert000.v000 v000_nonline_fast ≠ normX v073 v073_nonline :=
  of_decide_eq_true rfl

/-- Symmetry image 13 does not identify representatives 000 and 73. -/
lemma normalized_ne_073_000_13 :
    hOf96 13 • normX Cert000.v000 v000_nonline_fast ≠ normX v073 v073_nonline :=
  of_decide_eq_true rfl

/-- Symmetry image 14 does not identify representatives 000 and 73. -/
lemma normalized_ne_073_000_14 :
    hOf96 14 • normX Cert000.v000 v000_nonline_fast ≠ normX v073 v073_nonline :=
  of_decide_eq_true rfl

/-- Symmetry image 15 does not identify representatives 000 and 73. -/
lemma normalized_ne_073_000_15 :
    hOf96 15 • normX Cert000.v000 v000_nonline_fast ≠ normX v073 v073_nonline :=
  of_decide_eq_true rfl

end Zpd.FzpdM2.ExamplesF3.V0Negative.Cert073
