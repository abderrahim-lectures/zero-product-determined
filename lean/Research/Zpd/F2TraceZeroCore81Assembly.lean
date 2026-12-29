import Research.Zpd.F2TraceZeroCore81Semantics
import Research.Zpd.F2TraceZeroCore81Slice0
import Research.Zpd.F2TraceZeroCore81Slice1
import Research.Zpd.F2TraceZeroCore81Slice2
import Research.Zpd.F2TraceZeroCore81Slice3
import Research.Zpd.F2TraceZeroCore81Slice4
import Research.Zpd.F2TraceZeroCore81Slice5
import Research.Zpd.F2TraceZeroCore81Slice6
import Research.Zpd.F2TraceZeroCore81Slice7
import Research.Zpd.F2TraceZeroCore81Slice8

/-! Assemble the nine independent certificate slices without recomputation. -/
open scoped BigOperators
open Matrix
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 400000
set_option maxRecDepth 100000

namespace Zpd.FzpdM2.F2TraceZeroCore
open Zpd Zpd.FzpdM2 Zpd.FZPDM2
open Zpd.FZPDM2.Bits4 Zpd.FZPDM2.PaperBits
open Zpd.FzpdM2.CoreNotEnough
open Zpd.FzpdM2.F2UniversalCore
local notation "F2" => ZMod 2

/-- All 81 zeroCheckRow checks, by reference to the independent slices. -/
theorem zeroCheck_all (i : Fin 81) : zeroCheckRow i = true := by
  fin_cases i
  · exact zeroCheck_0
  · exact zeroCheck_1
  · exact zeroCheck_2
  · exact zeroCheck_3
  · exact zeroCheck_4
  · exact zeroCheck_5
  · exact zeroCheck_6
  · exact zeroCheck_7
  · exact zeroCheck_8
  · exact zeroCheck_9
  · exact zeroCheck_10
  · exact zeroCheck_11
  · exact zeroCheck_12
  · exact zeroCheck_13
  · exact zeroCheck_14
  · exact zeroCheck_15
  · exact zeroCheck_16
  · exact zeroCheck_17
  · exact zeroCheck_18
  · exact zeroCheck_19
  · exact zeroCheck_20
  · exact zeroCheck_21
  · exact zeroCheck_22
  · exact zeroCheck_23
  · exact zeroCheck_24
  · exact zeroCheck_25
  · exact zeroCheck_26
  · exact zeroCheck_27
  · exact zeroCheck_28
  · exact zeroCheck_29
  · exact zeroCheck_30
  · exact zeroCheck_31
  · exact zeroCheck_32
  · exact zeroCheck_33
  · exact zeroCheck_34
  · exact zeroCheck_35
  · exact zeroCheck_36
  · exact zeroCheck_37
  · exact zeroCheck_38
  · exact zeroCheck_39
  · exact zeroCheck_40
  · exact zeroCheck_41
  · exact zeroCheck_42
  · exact zeroCheck_43
  · exact zeroCheck_44
  · exact zeroCheck_45
  · exact zeroCheck_46
  · exact zeroCheck_47
  · exact zeroCheck_48
  · exact zeroCheck_49
  · exact zeroCheck_50
  · exact zeroCheck_51
  · exact zeroCheck_52
  · exact zeroCheck_53
  · exact zeroCheck_54
  · exact zeroCheck_55
  · exact zeroCheck_56
  · exact zeroCheck_57
  · exact zeroCheck_58
  · exact zeroCheck_59
  · exact zeroCheck_60
  · exact zeroCheck_61
  · exact zeroCheck_62
  · exact zeroCheck_63
  · exact zeroCheck_64
  · exact zeroCheck_65
  · exact zeroCheck_66
  · exact zeroCheck_67
  · exact zeroCheck_68
  · exact zeroCheck_69
  · exact zeroCheck_70
  · exact zeroCheck_71
  · exact zeroCheck_72
  · exact zeroCheck_73
  · exact zeroCheck_74
  · exact zeroCheck_75
  · exact zeroCheck_76
  · exact zeroCheck_77
  · exact zeroCheck_78
  · exact zeroCheck_79
  · exact zeroCheck_80

/-- All 81 minorSpecCheckRow checks, by reference to the independent slices. -/
theorem minorSpecCheck_all (i : Fin 81) : minorSpecCheckRow i = true := by
  fin_cases i
  · exact minorSpecCheck_0
  · exact minorSpecCheck_1
  · exact minorSpecCheck_2
  · exact minorSpecCheck_3
  · exact minorSpecCheck_4
  · exact minorSpecCheck_5
  · exact minorSpecCheck_6
  · exact minorSpecCheck_7
  · exact minorSpecCheck_8
  · exact minorSpecCheck_9
  · exact minorSpecCheck_10
  · exact minorSpecCheck_11
  · exact minorSpecCheck_12
  · exact minorSpecCheck_13
  · exact minorSpecCheck_14
  · exact minorSpecCheck_15
  · exact minorSpecCheck_16
  · exact minorSpecCheck_17
  · exact minorSpecCheck_18
  · exact minorSpecCheck_19
  · exact minorSpecCheck_20
  · exact minorSpecCheck_21
  · exact minorSpecCheck_22
  · exact minorSpecCheck_23
  · exact minorSpecCheck_24
  · exact minorSpecCheck_25
  · exact minorSpecCheck_26
  · exact minorSpecCheck_27
  · exact minorSpecCheck_28
  · exact minorSpecCheck_29
  · exact minorSpecCheck_30
  · exact minorSpecCheck_31
  · exact minorSpecCheck_32
  · exact minorSpecCheck_33
  · exact minorSpecCheck_34
  · exact minorSpecCheck_35
  · exact minorSpecCheck_36
  · exact minorSpecCheck_37
  · exact minorSpecCheck_38
  · exact minorSpecCheck_39
  · exact minorSpecCheck_40
  · exact minorSpecCheck_41
  · exact minorSpecCheck_42
  · exact minorSpecCheck_43
  · exact minorSpecCheck_44
  · exact minorSpecCheck_45
  · exact minorSpecCheck_46
  · exact minorSpecCheck_47
  · exact minorSpecCheck_48
  · exact minorSpecCheck_49
  · exact minorSpecCheck_50
  · exact minorSpecCheck_51
  · exact minorSpecCheck_52
  · exact minorSpecCheck_53
  · exact minorSpecCheck_54
  · exact minorSpecCheck_55
  · exact minorSpecCheck_56
  · exact minorSpecCheck_57
  · exact minorSpecCheck_58
  · exact minorSpecCheck_59
  · exact minorSpecCheck_60
  · exact minorSpecCheck_61
  · exact minorSpecCheck_62
  · exact minorSpecCheck_63
  · exact minorSpecCheck_64
  · exact minorSpecCheck_65
  · exact minorSpecCheck_66
  · exact minorSpecCheck_67
  · exact minorSpecCheck_68
  · exact minorSpecCheck_69
  · exact minorSpecCheck_70
  · exact minorSpecCheck_71
  · exact minorSpecCheck_72
  · exact minorSpecCheck_73
  · exact minorSpecCheck_74
  · exact minorSpecCheck_75
  · exact minorSpecCheck_76
  · exact minorSpecCheck_77
  · exact minorSpecCheck_78
  · exact minorSpecCheck_79
  · exact minorSpecCheck_80

/-- All 81 inverseCheckRow checks, by reference to the independent slices. -/
theorem inverseCheck_all (i : Fin 81) : inverseCheckRow i = true := by
  fin_cases i
  · exact inverseCheck_0
  · exact inverseCheck_1
  · exact inverseCheck_2
  · exact inverseCheck_3
  · exact inverseCheck_4
  · exact inverseCheck_5
  · exact inverseCheck_6
  · exact inverseCheck_7
  · exact inverseCheck_8
  · exact inverseCheck_9
  · exact inverseCheck_10
  · exact inverseCheck_11
  · exact inverseCheck_12
  · exact inverseCheck_13
  · exact inverseCheck_14
  · exact inverseCheck_15
  · exact inverseCheck_16
  · exact inverseCheck_17
  · exact inverseCheck_18
  · exact inverseCheck_19
  · exact inverseCheck_20
  · exact inverseCheck_21
  · exact inverseCheck_22
  · exact inverseCheck_23
  · exact inverseCheck_24
  · exact inverseCheck_25
  · exact inverseCheck_26
  · exact inverseCheck_27
  · exact inverseCheck_28
  · exact inverseCheck_29
  · exact inverseCheck_30
  · exact inverseCheck_31
  · exact inverseCheck_32
  · exact inverseCheck_33
  · exact inverseCheck_34
  · exact inverseCheck_35
  · exact inverseCheck_36
  · exact inverseCheck_37
  · exact inverseCheck_38
  · exact inverseCheck_39
  · exact inverseCheck_40
  · exact inverseCheck_41
  · exact inverseCheck_42
  · exact inverseCheck_43
  · exact inverseCheck_44
  · exact inverseCheck_45
  · exact inverseCheck_46
  · exact inverseCheck_47
  · exact inverseCheck_48
  · exact inverseCheck_49
  · exact inverseCheck_50
  · exact inverseCheck_51
  · exact inverseCheck_52
  · exact inverseCheck_53
  · exact inverseCheck_54
  · exact inverseCheck_55
  · exact inverseCheck_56
  · exact inverseCheck_57
  · exact inverseCheck_58
  · exact inverseCheck_59
  · exact inverseCheck_60
  · exact inverseCheck_61
  · exact inverseCheck_62
  · exact inverseCheck_63
  · exact inverseCheck_64
  · exact inverseCheck_65
  · exact inverseCheck_66
  · exact inverseCheck_67
  · exact inverseCheck_68
  · exact inverseCheck_69
  · exact inverseCheck_70
  · exact inverseCheck_71
  · exact inverseCheck_72
  · exact inverseCheck_73
  · exact inverseCheck_74
  · exact inverseCheck_75
  · exact inverseCheck_76
  · exact inverseCheck_77
  · exact inverseCheck_78
  · exact inverseCheck_79
  · exact inverseCheck_80

/-- The concrete odd-sum form has a complete 81-zero core certificate. -/
def certCompletion : CoreCompletion certAlpha :=
  completionOfChecks zeroCheck_all minorSpecCheck_all inverseCheck_all

/-- Its projected zero tensors span the full 81-dimensional quotient core. -/
theorem certCore : CoreLemma4 certAlpha :=
  coreLemma4_of_completion certAlpha certCompletion

#print axioms Zpd.FzpdM2.F2TraceZeroCore.zeroCheck_all
#print axioms Zpd.FzpdM2.F2TraceZeroCore.minorSpecCheck_all
#print axioms Zpd.FzpdM2.F2TraceZeroCore.inverseCheck_all
#print axioms Zpd.FzpdM2.F2TraceZeroCore.certCompletion
#print axioms Zpd.FzpdM2.F2TraceZeroCore.certCore

end Zpd.FzpdM2.F2TraceZeroCore
