import Research.Zpd.F2NegSliceCert
import Research.Zpd.F2UniversalCoreMask7Slice0
import Research.Zpd.F2UniversalCoreMask7Slice1
import Research.Zpd.F2UniversalCoreMask7Slice2
import Research.Zpd.F2UniversalCoreMask7Slice3
import Research.Zpd.F2UniversalCoreMask7Slice4
import Research.Zpd.F2UniversalCoreMask7Slice5
import Research.Zpd.F2UniversalCoreMask7Slice6
import Research.Zpd.F2UniversalCoreMask7Slice7
import Research.Zpd.F2UniversalCoreMask7Slice8

/-! Assemble the nine independent inverse slices without a monolithic check. -/
open scoped BigOperators
open Matrix
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 400000
set_option maxRecDepth 100000

namespace Zpd.FzpdM2.F2UniversalCore.Mask7
open Zpd Zpd.FzpdM2 Zpd.FZPDM2
open Zpd.FZPDM2.Bits4 Zpd.FZPDM2.PaperBits
open Zpd.FzpdM2.CoreNotEnough
open Zpd.FzpdM2.F2UniversalCore
local notation "F2" => ZMod 2

/-- Every inverse row is proved by its independent nine-row slice. -/
theorem coreInverseCheckRow_check (i : Fin 81) : coreInverseCheckRow i = true := by
  fin_cases i
  · exact coreInverseCheckRow_0
  · exact coreInverseCheckRow_1
  · exact coreInverseCheckRow_2
  · exact coreInverseCheckRow_3
  · exact coreInverseCheckRow_4
  · exact coreInverseCheckRow_5
  · exact coreInverseCheckRow_6
  · exact coreInverseCheckRow_7
  · exact coreInverseCheckRow_8
  · exact coreInverseCheckRow_9
  · exact coreInverseCheckRow_10
  · exact coreInverseCheckRow_11
  · exact coreInverseCheckRow_12
  · exact coreInverseCheckRow_13
  · exact coreInverseCheckRow_14
  · exact coreInverseCheckRow_15
  · exact coreInverseCheckRow_16
  · exact coreInverseCheckRow_17
  · exact coreInverseCheckRow_18
  · exact coreInverseCheckRow_19
  · exact coreInverseCheckRow_20
  · exact coreInverseCheckRow_21
  · exact coreInverseCheckRow_22
  · exact coreInverseCheckRow_23
  · exact coreInverseCheckRow_24
  · exact coreInverseCheckRow_25
  · exact coreInverseCheckRow_26
  · exact coreInverseCheckRow_27
  · exact coreInverseCheckRow_28
  · exact coreInverseCheckRow_29
  · exact coreInverseCheckRow_30
  · exact coreInverseCheckRow_31
  · exact coreInverseCheckRow_32
  · exact coreInverseCheckRow_33
  · exact coreInverseCheckRow_34
  · exact coreInverseCheckRow_35
  · exact coreInverseCheckRow_36
  · exact coreInverseCheckRow_37
  · exact coreInverseCheckRow_38
  · exact coreInverseCheckRow_39
  · exact coreInverseCheckRow_40
  · exact coreInverseCheckRow_41
  · exact coreInverseCheckRow_42
  · exact coreInverseCheckRow_43
  · exact coreInverseCheckRow_44
  · exact coreInverseCheckRow_45
  · exact coreInverseCheckRow_46
  · exact coreInverseCheckRow_47
  · exact coreInverseCheckRow_48
  · exact coreInverseCheckRow_49
  · exact coreInverseCheckRow_50
  · exact coreInverseCheckRow_51
  · exact coreInverseCheckRow_52
  · exact coreInverseCheckRow_53
  · exact coreInverseCheckRow_54
  · exact coreInverseCheckRow_55
  · exact coreInverseCheckRow_56
  · exact coreInverseCheckRow_57
  · exact coreInverseCheckRow_58
  · exact coreInverseCheckRow_59
  · exact coreInverseCheckRow_60
  · exact coreInverseCheckRow_61
  · exact coreInverseCheckRow_62
  · exact coreInverseCheckRow_63
  · exact coreInverseCheckRow_64
  · exact coreInverseCheckRow_65
  · exact coreInverseCheckRow_66
  · exact coreInverseCheckRow_67
  · exact coreInverseCheckRow_68
  · exact coreInverseCheckRow_69
  · exact coreInverseCheckRow_70
  · exact coreInverseCheckRow_71
  · exact coreInverseCheckRow_72
  · exact coreInverseCheckRow_73
  · exact coreInverseCheckRow_74
  · exact coreInverseCheckRow_75
  · exact coreInverseCheckRow_76
  · exact coreInverseCheckRow_77
  · exact coreInverseCheckRow_78
  · exact coreInverseCheckRow_79
  · exact coreInverseCheckRow_80

/-- The stored 81-by-81 Boolean inverse check follows from its 81 rows. -/
theorem coreInverseCheck_true : coreInverseCheck = true := by
  apply Zpd.FZPDM2.F2NegCert.allFin_true_of_forall
  exact coreInverseCheckRow_check

/-- The stored matrix is a left inverse of the full coordinate matrix. -/
theorem coreLeft_mul_minor : coreLeftF * coreMinor = 1 := by
  ext i j
  rw [← bitF_boolProduct81, ← bitF_boolIdentity81]
  have hcheck := allFin_spec (allFin_spec coreInverseCheck_true i) j
  rw [boolEq_true hcheck]

end Zpd.FzpdM2.F2UniversalCore.Mask7
