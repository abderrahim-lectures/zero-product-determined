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

/-- Symmetry image 72 does not identify representatives 68 and 73. -/
lemma normalized_ne_72 :
    hOf96 72 • normX Zpd.FzpdM2.ExamplesF3.V0Negative.Cert068.v068 v068_nonline ≠
      normX v073 v073_nonline :=
  of_decide_eq_true rfl

/-- Symmetry image 73 does not identify representatives 68 and 73. -/
lemma normalized_ne_73 :
    hOf96 73 • normX Zpd.FzpdM2.ExamplesF3.V0Negative.Cert068.v068 v068_nonline ≠
      normX v073 v073_nonline :=
  of_decide_eq_true rfl

/-- Symmetry image 74 does not identify representatives 68 and 73. -/
lemma normalized_ne_74 :
    hOf96 74 • normX Zpd.FzpdM2.ExamplesF3.V0Negative.Cert068.v068 v068_nonline ≠
      normX v073 v073_nonline :=
  of_decide_eq_true rfl

/-- Symmetry image 75 does not identify representatives 68 and 73. -/
lemma normalized_ne_75 :
    hOf96 75 • normX Zpd.FzpdM2.ExamplesF3.V0Negative.Cert068.v068 v068_nonline ≠
      normX v073 v073_nonline :=
  of_decide_eq_true rfl

/-- Symmetry image 76 does not identify representatives 68 and 73. -/
lemma normalized_ne_76 :
    hOf96 76 • normX Zpd.FzpdM2.ExamplesF3.V0Negative.Cert068.v068 v068_nonline ≠
      normX v073 v073_nonline :=
  of_decide_eq_true rfl

/-- Symmetry image 77 does not identify representatives 68 and 73. -/
lemma normalized_ne_77 :
    hOf96 77 • normX Zpd.FzpdM2.ExamplesF3.V0Negative.Cert068.v068 v068_nonline ≠
      normX v073 v073_nonline :=
  of_decide_eq_true rfl

/-- Symmetry image 78 does not identify representatives 68 and 73. -/
lemma normalized_ne_78 :
    hOf96 78 • normX Zpd.FzpdM2.ExamplesF3.V0Negative.Cert068.v068 v068_nonline ≠
      normX v073 v073_nonline :=
  of_decide_eq_true rfl

/-- Symmetry image 79 does not identify representatives 68 and 73. -/
lemma normalized_ne_79 :
    hOf96 79 • normX Zpd.FzpdM2.ExamplesF3.V0Negative.Cert068.v068 v068_nonline ≠
      normX v073 v073_nonline :=
  of_decide_eq_true rfl

end Zpd.FzpdM2.ExamplesF3.V0Negative.Cert073
