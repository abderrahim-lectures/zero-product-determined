import Research.Zpd.V0F3Neg073NormBase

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

/-- Symmetry image 24 does not identify representatives 68 and 73. -/
lemma normalized_ne_24 :
    hOf96 24 • normX Zpd.FzpdM2.ExamplesF3.V0Negative.Cert068.v068 v068_nonline ≠
      normX v073 v073_nonline :=
  of_decide_eq_true rfl

/-- Symmetry image 25 does not identify representatives 68 and 73. -/
lemma normalized_ne_25 :
    hOf96 25 • normX Zpd.FzpdM2.ExamplesF3.V0Negative.Cert068.v068 v068_nonline ≠
      normX v073 v073_nonline :=
  of_decide_eq_true rfl

/-- Symmetry image 26 does not identify representatives 68 and 73. -/
lemma normalized_ne_26 :
    hOf96 26 • normX Zpd.FzpdM2.ExamplesF3.V0Negative.Cert068.v068 v068_nonline ≠
      normX v073 v073_nonline :=
  of_decide_eq_true rfl

/-- Symmetry image 27 does not identify representatives 68 and 73. -/
lemma normalized_ne_27 :
    hOf96 27 • normX Zpd.FzpdM2.ExamplesF3.V0Negative.Cert068.v068 v068_nonline ≠
      normX v073 v073_nonline :=
  of_decide_eq_true rfl

/-- Symmetry image 28 does not identify representatives 68 and 73. -/
lemma normalized_ne_28 :
    hOf96 28 • normX Zpd.FzpdM2.ExamplesF3.V0Negative.Cert068.v068 v068_nonline ≠
      normX v073 v073_nonline :=
  of_decide_eq_true rfl

/-- Symmetry image 29 does not identify representatives 68 and 73. -/
lemma normalized_ne_29 :
    hOf96 29 • normX Zpd.FzpdM2.ExamplesF3.V0Negative.Cert068.v068 v068_nonline ≠
      normX v073 v073_nonline :=
  of_decide_eq_true rfl

/-- Symmetry image 30 does not identify representatives 68 and 73. -/
lemma normalized_ne_30 :
    hOf96 30 • normX Zpd.FzpdM2.ExamplesF3.V0Negative.Cert068.v068 v068_nonline ≠
      normX v073 v073_nonline :=
  of_decide_eq_true rfl

/-- Symmetry image 31 does not identify representatives 68 and 73. -/
lemma normalized_ne_31 :
    hOf96 31 • normX Zpd.FzpdM2.ExamplesF3.V0Negative.Cert068.v068 v068_nonline ≠
      normX v073 v073_nonline :=
  of_decide_eq_true rfl

end Zpd.FzpdM2.ExamplesF3.V0Negative.Cert073
