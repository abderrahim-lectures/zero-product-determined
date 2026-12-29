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

/-- Symmetry image 32 does not identify representatives 000 and 73. -/
lemma normalized_ne_073_000_32 :
    hOf96 32 • normX Cert000.v000 v000_nonline_fast ≠ normX v073 v073_nonline :=
  of_decide_eq_true rfl

/-- Symmetry image 33 does not identify representatives 000 and 73. -/
lemma normalized_ne_073_000_33 :
    hOf96 33 • normX Cert000.v000 v000_nonline_fast ≠ normX v073 v073_nonline :=
  of_decide_eq_true rfl

/-- Symmetry image 34 does not identify representatives 000 and 73. -/
lemma normalized_ne_073_000_34 :
    hOf96 34 • normX Cert000.v000 v000_nonline_fast ≠ normX v073 v073_nonline :=
  of_decide_eq_true rfl

/-- Symmetry image 35 does not identify representatives 000 and 73. -/
lemma normalized_ne_073_000_35 :
    hOf96 35 • normX Cert000.v000 v000_nonline_fast ≠ normX v073 v073_nonline :=
  of_decide_eq_true rfl

/-- Symmetry image 36 does not identify representatives 000 and 73. -/
lemma normalized_ne_073_000_36 :
    hOf96 36 • normX Cert000.v000 v000_nonline_fast ≠ normX v073 v073_nonline :=
  of_decide_eq_true rfl

/-- Symmetry image 37 does not identify representatives 000 and 73. -/
lemma normalized_ne_073_000_37 :
    hOf96 37 • normX Cert000.v000 v000_nonline_fast ≠ normX v073 v073_nonline :=
  of_decide_eq_true rfl

/-- Symmetry image 38 does not identify representatives 000 and 73. -/
lemma normalized_ne_073_000_38 :
    hOf96 38 • normX Cert000.v000 v000_nonline_fast ≠ normX v073 v073_nonline :=
  of_decide_eq_true rfl

/-- Symmetry image 39 does not identify representatives 000 and 73. -/
lemma normalized_ne_073_000_39 :
    hOf96 39 • normX Cert000.v000 v000_nonline_fast ≠ normX v073 v073_nonline :=
  of_decide_eq_true rfl

end Zpd.FzpdM2.ExamplesF3.V0Negative.Cert073
