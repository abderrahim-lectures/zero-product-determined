import Research.Zpd.V0F4Positive0Data
import Research.Zpd.V0F4Positive0Zero00
import Research.Zpd.V0F4Positive0Zero01
import Research.Zpd.V0F4Positive0Zero02
import Research.Zpd.V0F4Positive0Zero03
import Research.Zpd.V0F4Positive0Zero04
import Research.Zpd.V0F4Positive0Zero05
import Research.Zpd.V0F4Positive0Zero06
import Research.Zpd.V0F4Positive0Zero07
import Research.Zpd.V0F4Positive0Zero08
import Research.Zpd.V0F4Positive0Zero09
import Research.Zpd.V0F4Positive0Zero10
import Research.Zpd.V0F4Positive0Zero11
import Research.Zpd.V0F4Positive0Zero12
import Research.Zpd.V0F4Positive0Zero13
import Research.Zpd.V0F4Positive0Zero14
import Research.Zpd.V0F4Positive0Zero15
import Research.Zpd.V0F4Positive0Tri00
import Research.Zpd.V0F4Positive0Tri01
import Research.Zpd.V0F4Positive0Tri02
import Research.Zpd.V0F4Positive0Tri03
import Research.Zpd.V0F4Positive0Tri04
import Research.Zpd.V0F4Positive0Tri05
import Research.Zpd.V0F4Positive0Tri06
import Research.Zpd.V0F4Positive0Tri07
import Research.Zpd.V0F4Positive0Tri08
import Research.Zpd.V0F4Positive0Tri09
import Research.Zpd.V0F4Positive0Tri10
import Research.Zpd.V0F4Positive0Tri11
import Research.Zpd.V0F4Positive0Tri12
import Research.Zpd.V0F4Positive0Tri13
import Research.Zpd.V0F4Positive0Tri14
import Research.Zpd.V0F4Positive0Tri15
import Research.Zpd.V0F4Positive0Rank

open scoped BigOperators
open Matrix
open Zpd Zpd.FzpdM2 Zpd.FZPDM2
open Zpd.FZPDM2.OrbitDeg4M9
open Zpd.FZPDM2.Bits4

namespace Zpd.FZPDM2.V0F4.StatusCert
open Zpd.FzpdM2.ExamplesF4Code
open Zpd.FzpdM2.ExamplesF4
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

/-- All sixteen zero blocks of transversal representative zero check by reduction. -/
lemma pos0ZeroBlocks_all (b : Fin 16) : F4LiftCount.ZeroBlock pos0Terms pos0Zeros b = true := by
  fin_cases b
  · exact pos0ZeroBlock00_true
  · exact pos0ZeroBlock01_true
  · exact pos0ZeroBlock02_true
  · exact pos0ZeroBlock03_true
  · exact pos0ZeroBlock04_true
  · exact pos0ZeroBlock05_true
  · exact pos0ZeroBlock06_true
  · exact pos0ZeroBlock07_true
  · exact pos0ZeroBlock08_true
  · exact pos0ZeroBlock09_true
  · exact pos0ZeroBlock10_true
  · exact pos0ZeroBlock11_true
  · exact pos0ZeroBlock12_true
  · exact pos0ZeroBlock13_true
  · exact pos0ZeroBlock14_true
  · exact pos0ZeroBlock15_true

/-- All sixteen triangular blocks of transversal representative zero check by reduction. -/
lemma pos0TriBlocks_all (b : Fin 16) : F4LiftCount.TriBlock pos0Zeros pos0Forms b = true := by
  fin_cases b
  · exact pos0TriBlock00_true
  · exact pos0TriBlock01_true
  · exact pos0TriBlock02_true
  · exact pos0TriBlock03_true
  · exact pos0TriBlock04_true
  · exact pos0TriBlock05_true
  · exact pos0TriBlock06_true
  · exact pos0TriBlock07_true
  · exact pos0TriBlock08_true
  · exact pos0TriBlock09_true
  · exact pos0TriBlock10_true
  · exact pos0TriBlock11_true
  · exact pos0TriBlock12_true
  · exact pos0TriBlock13_true
  · exact pos0TriBlock14_true
  · exact pos0TriBlock15_true

/-- The concrete coefficient vector of transversal representative zero is positive. -/
theorem isFZPD4_pos0 : IsFZPD4 pos0Alpha :=
  isFZPD4_of_blocks evalA_pos0 pos0ZeroBlocks_all pos0TriBlocks_all rf_pos0

/-- The zeroth point of the proved 691-point transversal is positive. -/
theorem isFZPD4_v0f4Rep0 :
    IsFZPD4 (v0OfX (v0f4Reps.get ⟨0, by exact of_decide_eq_true rfl⟩) : P4c GF4c) := by
  rw [pos0Alpha_eq]
  exact isFZPD4_pos0

end Zpd.FZPDM2.V0F4.StatusCert

