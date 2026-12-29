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

/-- Symmetry image 48 does not identify representatives 000 and 73. -/
lemma normalized_ne_073_000_48 :
    hOf96 48 • normX Cert000.v000 v000_nonline_fast ≠ normX v073 v073_nonline :=
  of_decide_eq_true rfl

/-- Symmetry image 49 does not identify representatives 000 and 73. -/
lemma normalized_ne_073_000_49 :
    hOf96 49 • normX Cert000.v000 v000_nonline_fast ≠ normX v073 v073_nonline :=
  of_decide_eq_true rfl

/-- Symmetry image 50 does not identify representatives 000 and 73. -/
lemma normalized_ne_073_000_50 :
    hOf96 50 • normX Cert000.v000 v000_nonline_fast ≠ normX v073 v073_nonline :=
  of_decide_eq_true rfl

/-- Symmetry image 51 does not identify representatives 000 and 73. -/
lemma normalized_ne_073_000_51 :
    hOf96 51 • normX Cert000.v000 v000_nonline_fast ≠ normX v073 v073_nonline :=
  of_decide_eq_true rfl

/-- Symmetry image 52 does not identify representatives 000 and 73. -/
lemma normalized_ne_073_000_52 :
    hOf96 52 • normX Cert000.v000 v000_nonline_fast ≠ normX v073 v073_nonline :=
  of_decide_eq_true rfl

/-- Symmetry image 53 does not identify representatives 000 and 73. -/
lemma normalized_ne_073_000_53 :
    hOf96 53 • normX Cert000.v000 v000_nonline_fast ≠ normX v073 v073_nonline :=
  of_decide_eq_true rfl

/-- Symmetry image 54 does not identify representatives 000 and 73. -/
lemma normalized_ne_073_000_54 :
    hOf96 54 • normX Cert000.v000 v000_nonline_fast ≠ normX v073 v073_nonline :=
  of_decide_eq_true rfl

/-- Symmetry image 55 does not identify representatives 000 and 73. -/
lemma normalized_ne_073_000_55 :
    hOf96 55 • normX Cert000.v000 v000_nonline_fast ≠ normX v073 v073_nonline :=
  of_decide_eq_true rfl

end Zpd.FzpdM2.ExamplesF3.V0Negative.Cert073
