import Research.Zpd.V0F3Neg073PairBase
import Research.Zpd.V0F3Neg073Vs000Slice00
import Research.Zpd.V0F3Neg073Vs000Slice01
import Research.Zpd.V0F3Neg073Vs000Slice02
import Research.Zpd.V0F3Neg073Vs000Slice03
import Research.Zpd.V0F3Neg073Vs000Slice04
import Research.Zpd.V0F3Neg073Vs000Slice05
import Research.Zpd.V0F3Neg073Vs000Slice06
import Research.Zpd.V0F3Neg073Vs000Slice07
import Research.Zpd.V0F3Neg073Vs000Slice08
import Research.Zpd.V0F3Neg073Vs000Slice09
import Research.Zpd.V0F3Neg073Vs000Slice10
import Research.Zpd.V0F3Neg073Vs000Slice11
import Research.Zpd.V0F3Neg073Vs023Slice00
import Research.Zpd.V0F3Neg073Vs023Slice01
import Research.Zpd.V0F3Neg073Vs023Slice02
import Research.Zpd.V0F3Neg073Vs023Slice03
import Research.Zpd.V0F3Neg073Vs023Slice04
import Research.Zpd.V0F3Neg073Vs023Slice05
import Research.Zpd.V0F3Neg073Vs023Slice06
import Research.Zpd.V0F3Neg073Vs023Slice07
import Research.Zpd.V0F3Neg073Vs023Slice08
import Research.Zpd.V0F3Neg073Vs023Slice09
import Research.Zpd.V0F3Neg073Vs023Slice10
import Research.Zpd.V0F3Neg073Vs023Slice11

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

/-- No scaled word symmetry identifies normalized representatives 000 and 73. -/
lemma normalized_ne_073_000 (i : Fin 96) :
    hOf96 i • normX Cert000.v000 v000_nonline_fast ≠ normX v073 v073_nonline := by
  fin_cases i
  · exact normalized_ne_073_000_00
  · exact normalized_ne_073_000_01
  · exact normalized_ne_073_000_02
  · exact normalized_ne_073_000_03
  · exact normalized_ne_073_000_04
  · exact normalized_ne_073_000_05
  · exact normalized_ne_073_000_06
  · exact normalized_ne_073_000_07
  · exact normalized_ne_073_000_08
  · exact normalized_ne_073_000_09
  · exact normalized_ne_073_000_10
  · exact normalized_ne_073_000_11
  · exact normalized_ne_073_000_12
  · exact normalized_ne_073_000_13
  · exact normalized_ne_073_000_14
  · exact normalized_ne_073_000_15
  · exact normalized_ne_073_000_16
  · exact normalized_ne_073_000_17
  · exact normalized_ne_073_000_18
  · exact normalized_ne_073_000_19
  · exact normalized_ne_073_000_20
  · exact normalized_ne_073_000_21
  · exact normalized_ne_073_000_22
  · exact normalized_ne_073_000_23
  · exact normalized_ne_073_000_24
  · exact normalized_ne_073_000_25
  · exact normalized_ne_073_000_26
  · exact normalized_ne_073_000_27
  · exact normalized_ne_073_000_28
  · exact normalized_ne_073_000_29
  · exact normalized_ne_073_000_30
  · exact normalized_ne_073_000_31
  · exact normalized_ne_073_000_32
  · exact normalized_ne_073_000_33
  · exact normalized_ne_073_000_34
  · exact normalized_ne_073_000_35
  · exact normalized_ne_073_000_36
  · exact normalized_ne_073_000_37
  · exact normalized_ne_073_000_38
  · exact normalized_ne_073_000_39
  · exact normalized_ne_073_000_40
  · exact normalized_ne_073_000_41
  · exact normalized_ne_073_000_42
  · exact normalized_ne_073_000_43
  · exact normalized_ne_073_000_44
  · exact normalized_ne_073_000_45
  · exact normalized_ne_073_000_46
  · exact normalized_ne_073_000_47
  · exact normalized_ne_073_000_48
  · exact normalized_ne_073_000_49
  · exact normalized_ne_073_000_50
  · exact normalized_ne_073_000_51
  · exact normalized_ne_073_000_52
  · exact normalized_ne_073_000_53
  · exact normalized_ne_073_000_54
  · exact normalized_ne_073_000_55
  · exact normalized_ne_073_000_56
  · exact normalized_ne_073_000_57
  · exact normalized_ne_073_000_58
  · exact normalized_ne_073_000_59
  · exact normalized_ne_073_000_60
  · exact normalized_ne_073_000_61
  · exact normalized_ne_073_000_62
  · exact normalized_ne_073_000_63
  · exact normalized_ne_073_000_64
  · exact normalized_ne_073_000_65
  · exact normalized_ne_073_000_66
  · exact normalized_ne_073_000_67
  · exact normalized_ne_073_000_68
  · exact normalized_ne_073_000_69
  · exact normalized_ne_073_000_70
  · exact normalized_ne_073_000_71
  · exact normalized_ne_073_000_72
  · exact normalized_ne_073_000_73
  · exact normalized_ne_073_000_74
  · exact normalized_ne_073_000_75
  · exact normalized_ne_073_000_76
  · exact normalized_ne_073_000_77
  · exact normalized_ne_073_000_78
  · exact normalized_ne_073_000_79
  · exact normalized_ne_073_000_80
  · exact normalized_ne_073_000_81
  · exact normalized_ne_073_000_82
  · exact normalized_ne_073_000_83
  · exact normalized_ne_073_000_84
  · exact normalized_ne_073_000_85
  · exact normalized_ne_073_000_86
  · exact normalized_ne_073_000_87
  · exact normalized_ne_073_000_88
  · exact normalized_ne_073_000_89
  · exact normalized_ne_073_000_90
  · exact normalized_ne_073_000_91
  · exact normalized_ne_073_000_92
  · exact normalized_ne_073_000_93
  · exact normalized_ne_073_000_94
  · exact normalized_ne_073_000_95

/-- The corrected scalar-blind orbits of representatives 73 and 000 are distinct. -/
lemma quotient_ne_073_000 :
    Quotient.mk (g4OrbitSetoidV0Paper F3) v073 ≠
      Quotient.mk (g4OrbitSetoidV0Paper F3) Cert000.v000 :=
  OrbitCert.quotient_ne_of_normalized_ne v073 Cert000.v000
    v073_nonline v000_nonline_fast normalized_ne_073_000

/-- The negative orbits of representatives 73 and 000 are unequal. -/
lemma negativeOrbit_ne_073_000 : negativeOrbit ≠ Cert000.negativeOrbit := by
  intro h
  exact quotient_ne_073_000 (congrArg Subtype.val h)

/-- No scaled word symmetry identifies normalized representatives 023 and 73. -/
lemma normalized_ne_073_023 (i : Fin 96) :
    hOf96 i • normX Cert023.v023 v023_nonline_fast ≠ normX v073 v073_nonline := by
  fin_cases i
  · exact normalized_ne_073_023_00
  · exact normalized_ne_073_023_01
  · exact normalized_ne_073_023_02
  · exact normalized_ne_073_023_03
  · exact normalized_ne_073_023_04
  · exact normalized_ne_073_023_05
  · exact normalized_ne_073_023_06
  · exact normalized_ne_073_023_07
  · exact normalized_ne_073_023_08
  · exact normalized_ne_073_023_09
  · exact normalized_ne_073_023_10
  · exact normalized_ne_073_023_11
  · exact normalized_ne_073_023_12
  · exact normalized_ne_073_023_13
  · exact normalized_ne_073_023_14
  · exact normalized_ne_073_023_15
  · exact normalized_ne_073_023_16
  · exact normalized_ne_073_023_17
  · exact normalized_ne_073_023_18
  · exact normalized_ne_073_023_19
  · exact normalized_ne_073_023_20
  · exact normalized_ne_073_023_21
  · exact normalized_ne_073_023_22
  · exact normalized_ne_073_023_23
  · exact normalized_ne_073_023_24
  · exact normalized_ne_073_023_25
  · exact normalized_ne_073_023_26
  · exact normalized_ne_073_023_27
  · exact normalized_ne_073_023_28
  · exact normalized_ne_073_023_29
  · exact normalized_ne_073_023_30
  · exact normalized_ne_073_023_31
  · exact normalized_ne_073_023_32
  · exact normalized_ne_073_023_33
  · exact normalized_ne_073_023_34
  · exact normalized_ne_073_023_35
  · exact normalized_ne_073_023_36
  · exact normalized_ne_073_023_37
  · exact normalized_ne_073_023_38
  · exact normalized_ne_073_023_39
  · exact normalized_ne_073_023_40
  · exact normalized_ne_073_023_41
  · exact normalized_ne_073_023_42
  · exact normalized_ne_073_023_43
  · exact normalized_ne_073_023_44
  · exact normalized_ne_073_023_45
  · exact normalized_ne_073_023_46
  · exact normalized_ne_073_023_47
  · exact normalized_ne_073_023_48
  · exact normalized_ne_073_023_49
  · exact normalized_ne_073_023_50
  · exact normalized_ne_073_023_51
  · exact normalized_ne_073_023_52
  · exact normalized_ne_073_023_53
  · exact normalized_ne_073_023_54
  · exact normalized_ne_073_023_55
  · exact normalized_ne_073_023_56
  · exact normalized_ne_073_023_57
  · exact normalized_ne_073_023_58
  · exact normalized_ne_073_023_59
  · exact normalized_ne_073_023_60
  · exact normalized_ne_073_023_61
  · exact normalized_ne_073_023_62
  · exact normalized_ne_073_023_63
  · exact normalized_ne_073_023_64
  · exact normalized_ne_073_023_65
  · exact normalized_ne_073_023_66
  · exact normalized_ne_073_023_67
  · exact normalized_ne_073_023_68
  · exact normalized_ne_073_023_69
  · exact normalized_ne_073_023_70
  · exact normalized_ne_073_023_71
  · exact normalized_ne_073_023_72
  · exact normalized_ne_073_023_73
  · exact normalized_ne_073_023_74
  · exact normalized_ne_073_023_75
  · exact normalized_ne_073_023_76
  · exact normalized_ne_073_023_77
  · exact normalized_ne_073_023_78
  · exact normalized_ne_073_023_79
  · exact normalized_ne_073_023_80
  · exact normalized_ne_073_023_81
  · exact normalized_ne_073_023_82
  · exact normalized_ne_073_023_83
  · exact normalized_ne_073_023_84
  · exact normalized_ne_073_023_85
  · exact normalized_ne_073_023_86
  · exact normalized_ne_073_023_87
  · exact normalized_ne_073_023_88
  · exact normalized_ne_073_023_89
  · exact normalized_ne_073_023_90
  · exact normalized_ne_073_023_91
  · exact normalized_ne_073_023_92
  · exact normalized_ne_073_023_93
  · exact normalized_ne_073_023_94
  · exact normalized_ne_073_023_95

/-- The corrected scalar-blind orbits of representatives 73 and 023 are distinct. -/
lemma quotient_ne_073_023 :
    Quotient.mk (g4OrbitSetoidV0Paper F3) v073 ≠
      Quotient.mk (g4OrbitSetoidV0Paper F3) Cert023.v023 :=
  OrbitCert.quotient_ne_of_normalized_ne v073 Cert023.v023
    v073_nonline v023_nonline_fast normalized_ne_073_023

/-- The negative orbits of representatives 73 and 023 are unequal. -/
lemma negativeOrbit_ne_073_023 : negativeOrbit ≠ Cert023.negativeOrbit := by
  intro h
  exact quotient_ne_073_023 (congrArg Subtype.val h)

/-- The four certified negative corrected orbits form a duplicate-free list. -/
lemma negativeOrbitsFour_nodup :
    [negativeOrbit, Cert023.negativeOrbit, Cert000.negativeOrbit,
      Cert068.negativeOrbit].Nodup := by
  apply List.nodup_cons.mpr
  constructor
  · intro hm
    rcases List.mem_cons.mp hm with h23 | hrest
    · exact negativeOrbit_ne_073_023 h23
    · rcases List.mem_cons.mp hrest with h0 | h68
      · exact negativeOrbit_ne_073_000 h0
      · exact negativeOrbit_ne (List.mem_singleton.mp h68)
  · exact Cert023.negativeOrbitsThree_nodup

/-- At least four corrected scalar-blind orbits over `ZMod 3` are negative. -/
theorem four_le_v0NegOrbitCountPaper : 4 ≤ v0NegOrbitCountPaper F3 := by
  have h := length_le_v0NegOrbitCountPaper_of_nodup
    [negativeOrbit, Cert023.negativeOrbit, Cert000.negativeOrbit,
      Cert068.negativeOrbit] negativeOrbitsFour_nodup
  exact h

end Zpd.FzpdM2.ExamplesF3.V0Negative.Cert073

#print axioms Zpd.FzpdM2.ExamplesF3.V0Negative.Cert073.negativeOrbitsFour_nodup
#print axioms Zpd.FzpdM2.ExamplesF3.V0Negative.Cert073.four_le_v0NegOrbitCountPaper
