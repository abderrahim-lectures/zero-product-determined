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

/-- Symmetry image 88 does not identify representatives 68 and 73. -/
lemma normalized_ne_88 :
    hOf96 88 • normX Zpd.FzpdM2.ExamplesF3.V0Negative.Cert068.v068 v068_nonline ≠
      normX v073 v073_nonline :=
  of_decide_eq_true rfl

/-- Symmetry image 89 does not identify representatives 68 and 73. -/
lemma normalized_ne_89 :
    hOf96 89 • normX Zpd.FzpdM2.ExamplesF3.V0Negative.Cert068.v068 v068_nonline ≠
      normX v073 v073_nonline :=
  of_decide_eq_true rfl

/-- Symmetry image 90 does not identify representatives 68 and 73. -/
lemma normalized_ne_90 :
    hOf96 90 • normX Zpd.FzpdM2.ExamplesF3.V0Negative.Cert068.v068 v068_nonline ≠
      normX v073 v073_nonline :=
  of_decide_eq_true rfl

/-- Symmetry image 91 does not identify representatives 68 and 73. -/
lemma normalized_ne_91 :
    hOf96 91 • normX Zpd.FzpdM2.ExamplesF3.V0Negative.Cert068.v068 v068_nonline ≠
      normX v073 v073_nonline :=
  of_decide_eq_true rfl

/-- Symmetry image 92 does not identify representatives 68 and 73. -/
lemma normalized_ne_92 :
    hOf96 92 • normX Zpd.FzpdM2.ExamplesF3.V0Negative.Cert068.v068 v068_nonline ≠
      normX v073 v073_nonline :=
  of_decide_eq_true rfl

/-- Symmetry image 93 does not identify representatives 68 and 73. -/
lemma normalized_ne_93 :
    hOf96 93 • normX Zpd.FzpdM2.ExamplesF3.V0Negative.Cert068.v068 v068_nonline ≠
      normX v073 v073_nonline :=
  of_decide_eq_true rfl

/-- Symmetry image 94 does not identify representatives 68 and 73. -/
lemma normalized_ne_94 :
    hOf96 94 • normX Zpd.FzpdM2.ExamplesF3.V0Negative.Cert068.v068 v068_nonline ≠
      normX v073 v073_nonline :=
  of_decide_eq_true rfl

/-- Symmetry image 95 does not identify representatives 68 and 73. -/
lemma normalized_ne_95 :
    hOf96 95 • normX Zpd.FzpdM2.ExamplesF3.V0Negative.Cert068.v068 v068_nonline ≠
      normX v073 v073_nonline :=
  of_decide_eq_true rfl

end Zpd.FzpdM2.ExamplesF3.V0Negative.Cert073
