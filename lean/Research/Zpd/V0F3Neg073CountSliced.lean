import Research.Zpd.V0F3Neg073NormBase
import Research.Zpd.V0F3Neg073NormSlice00
import Research.Zpd.V0F3Neg073NormSlice01
import Research.Zpd.V0F3Neg073NormSlice02
import Research.Zpd.V0F3Neg073NormSlice03
import Research.Zpd.V0F3Neg073NormSlice04
import Research.Zpd.V0F3Neg073NormSlice05
import Research.Zpd.V0F3Neg073NormSlice06
import Research.Zpd.V0F3Neg073NormSlice07
import Research.Zpd.V0F3Neg073NormSlice08
import Research.Zpd.V0F3Neg073NormSlice09
import Research.Zpd.V0F3Neg073NormSlice10
import Research.Zpd.V0F3Neg073NormSlice11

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

/-- No scaled word symmetry identifies normalized representatives 68 and 73. -/
lemma normalized_ne (i : Fin 96) :
    hOf96 i • normX Zpd.FzpdM2.ExamplesF3.V0Negative.Cert068.v068 v068_nonline ≠
      normX v073 v073_nonline := by
  fin_cases i
  · exact normalized_ne_00
  · exact normalized_ne_01
  · exact normalized_ne_02
  · exact normalized_ne_03
  · exact normalized_ne_04
  · exact normalized_ne_05
  · exact normalized_ne_06
  · exact normalized_ne_07
  · exact normalized_ne_08
  · exact normalized_ne_09
  · exact normalized_ne_10
  · exact normalized_ne_11
  · exact normalized_ne_12
  · exact normalized_ne_13
  · exact normalized_ne_14
  · exact normalized_ne_15
  · exact normalized_ne_16
  · exact normalized_ne_17
  · exact normalized_ne_18
  · exact normalized_ne_19
  · exact normalized_ne_20
  · exact normalized_ne_21
  · exact normalized_ne_22
  · exact normalized_ne_23
  · exact normalized_ne_24
  · exact normalized_ne_25
  · exact normalized_ne_26
  · exact normalized_ne_27
  · exact normalized_ne_28
  · exact normalized_ne_29
  · exact normalized_ne_30
  · exact normalized_ne_31
  · exact normalized_ne_32
  · exact normalized_ne_33
  · exact normalized_ne_34
  · exact normalized_ne_35
  · exact normalized_ne_36
  · exact normalized_ne_37
  · exact normalized_ne_38
  · exact normalized_ne_39
  · exact normalized_ne_40
  · exact normalized_ne_41
  · exact normalized_ne_42
  · exact normalized_ne_43
  · exact normalized_ne_44
  · exact normalized_ne_45
  · exact normalized_ne_46
  · exact normalized_ne_47
  · exact normalized_ne_48
  · exact normalized_ne_49
  · exact normalized_ne_50
  · exact normalized_ne_51
  · exact normalized_ne_52
  · exact normalized_ne_53
  · exact normalized_ne_54
  · exact normalized_ne_55
  · exact normalized_ne_56
  · exact normalized_ne_57
  · exact normalized_ne_58
  · exact normalized_ne_59
  · exact normalized_ne_60
  · exact normalized_ne_61
  · exact normalized_ne_62
  · exact normalized_ne_63
  · exact normalized_ne_64
  · exact normalized_ne_65
  · exact normalized_ne_66
  · exact normalized_ne_67
  · exact normalized_ne_68
  · exact normalized_ne_69
  · exact normalized_ne_70
  · exact normalized_ne_71
  · exact normalized_ne_72
  · exact normalized_ne_73
  · exact normalized_ne_74
  · exact normalized_ne_75
  · exact normalized_ne_76
  · exact normalized_ne_77
  · exact normalized_ne_78
  · exact normalized_ne_79
  · exact normalized_ne_80
  · exact normalized_ne_81
  · exact normalized_ne_82
  · exact normalized_ne_83
  · exact normalized_ne_84
  · exact normalized_ne_85
  · exact normalized_ne_86
  · exact normalized_ne_87
  · exact normalized_ne_88
  · exact normalized_ne_89
  · exact normalized_ne_90
  · exact normalized_ne_91
  · exact normalized_ne_92
  · exact normalized_ne_93
  · exact normalized_ne_94
  · exact normalized_ne_95

/-- The corrected scalar-blind orbits of representatives 73 and 68 are distinct. -/
lemma quotient_ne :
    Quotient.mk (g4OrbitSetoidV0Paper F3) v073 ≠
      Quotient.mk (g4OrbitSetoidV0Paper F3)
        Zpd.FzpdM2.ExamplesF3.V0Negative.Cert068.v068 :=
  OrbitCert.quotient_ne_of_normalized_ne v073
    Zpd.FzpdM2.ExamplesF3.V0Negative.Cert068.v068 v073_nonline v068_nonline normalized_ne

/-- The two explicit negative corrected orbits are unequal. -/
lemma negativeOrbit_ne :
    negativeOrbit ≠ Zpd.FzpdM2.ExamplesF3.V0Negative.Cert068.negativeOrbit := by
  intro h
  exact quotient_ne (congrArg Subtype.val h)

/-- At least two corrected scalar-blind orbits over `ZMod 3` are negative. -/
theorem two_le_v0NegOrbitCountPaper : 2 ≤ v0NegOrbitCountPaper F3 := by
  have hnodup : [negativeOrbit,
      Zpd.FzpdM2.ExamplesF3.V0Negative.Cert068.negativeOrbit].Nodup := by
    apply List.nodup_cons.mpr
    constructor
    · intro hm
      exact negativeOrbit_ne (List.mem_singleton.mp hm)
    · exact List.nodup_singleton _
  have h := length_le_v0NegOrbitCountPaper_of_nodup
    [negativeOrbit, Zpd.FzpdM2.ExamplesF3.V0Negative.Cert068.negativeOrbit] hnodup
  exact h

end Zpd.FzpdM2.ExamplesF3.V0Negative.Cert073
