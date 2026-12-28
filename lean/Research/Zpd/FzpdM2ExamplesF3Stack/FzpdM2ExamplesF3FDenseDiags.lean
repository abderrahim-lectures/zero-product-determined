-- Dense F3 diagonal certificates: diag_0 through diag_250 and psi_diag for fastPsiTerms over ZMod 3.
import FzpdM2ExamplesF3FDenseLaterDef

open scoped BigOperators
open Matrix
open Zpd Zpd.FzpdM2
open Zpd.FzpdM2.Squarefree4
open Zpd.FZPDM2.Bits4
open Module
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000
namespace Zpd.FzpdM2.ExamplesF3.FDense
open Zpd.FzpdM2.ExamplesF3
local notation "F3" => ZMod 3
local notation "α" => fdensecoeff (ZMod 3)

lemma diag_0 : evalDTerms (fastPsiTerms ⟨0, by norm_num⟩) (Zcodes ⟨0, by norm_num⟩) = 1 := by with_unfolding_all rfl
lemma diag_1 : evalDTerms (fastPsiTerms ⟨1, by norm_num⟩) (Zcodes ⟨1, by norm_num⟩) = 1 := by with_unfolding_all rfl
lemma diag_2 : evalDTerms (fastPsiTerms ⟨2, by norm_num⟩) (Zcodes ⟨2, by norm_num⟩) = 1 := by with_unfolding_all rfl
lemma diag_3 : evalDTerms (fastPsiTerms ⟨3, by norm_num⟩) (Zcodes ⟨3, by norm_num⟩) = 1 := by with_unfolding_all rfl
lemma diag_4 : evalDTerms (fastPsiTerms ⟨4, by norm_num⟩) (Zcodes ⟨4, by norm_num⟩) = 1 := by with_unfolding_all rfl
lemma diag_5 : evalDTerms (fastPsiTerms ⟨5, by norm_num⟩) (Zcodes ⟨5, by norm_num⟩) = 1 := by with_unfolding_all rfl
lemma diag_6 : evalDTerms (fastPsiTerms ⟨6, by norm_num⟩) (Zcodes ⟨6, by norm_num⟩) = 1 := by with_unfolding_all rfl
lemma diag_7 : evalDTerms (fastPsiTerms ⟨7, by norm_num⟩) (Zcodes ⟨7, by norm_num⟩) = 1 := by with_unfolding_all rfl
lemma diag_8 : evalDTerms (fastPsiTerms ⟨8, by norm_num⟩) (Zcodes ⟨8, by norm_num⟩) = 1 := by with_unfolding_all rfl
lemma diag_9 : evalDTerms (fastPsiTerms ⟨9, by norm_num⟩) (Zcodes ⟨9, by norm_num⟩) = 1 := by with_unfolding_all rfl
lemma diag_10 : evalDTerms (fastPsiTerms ⟨10, by norm_num⟩) (Zcodes ⟨10, by norm_num⟩) = 1 := by with_unfolding_all rfl
lemma diag_11 : evalDTerms (fastPsiTerms ⟨11, by norm_num⟩) (Zcodes ⟨11, by norm_num⟩) = 1 := by with_unfolding_all rfl
lemma diag_12 : evalDTerms (fastPsiTerms ⟨12, by norm_num⟩) (Zcodes ⟨12, by norm_num⟩) = 1 := by with_unfolding_all rfl
lemma diag_13 : evalDTerms (fastPsiTerms ⟨13, by norm_num⟩) (Zcodes ⟨13, by norm_num⟩) = 1 := by with_unfolding_all rfl
lemma diag_14 : evalDTerms (fastPsiTerms ⟨14, by norm_num⟩) (Zcodes ⟨14, by norm_num⟩) = 1 := by with_unfolding_all rfl
lemma diag_15 : evalDTerms (fastPsiTerms ⟨15, by norm_num⟩) (Zcodes ⟨15, by norm_num⟩) = 1 := by with_unfolding_all rfl
lemma diag_16 : evalDTerms (fastPsiTerms ⟨16, by norm_num⟩) (Zcodes ⟨16, by norm_num⟩) = 1 := by with_unfolding_all rfl
lemma diag_17 : evalDTerms (fastPsiTerms ⟨17, by norm_num⟩) (Zcodes ⟨17, by norm_num⟩) = 1 := by with_unfolding_all rfl
lemma diag_18 : evalDTerms (fastPsiTerms ⟨18, by norm_num⟩) (Zcodes ⟨18, by norm_num⟩) = 1 := by with_unfolding_all rfl
lemma diag_19 : evalDTerms (fastPsiTerms ⟨19, by norm_num⟩) (Zcodes ⟨19, by norm_num⟩) = 1 := by with_unfolding_all rfl
lemma diag_20 : evalDTerms (fastPsiTerms ⟨20, by norm_num⟩) (Zcodes ⟨20, by norm_num⟩) = 1 := by with_unfolding_all rfl
lemma diag_21 : evalDTerms (fastPsiTerms ⟨21, by norm_num⟩) (Zcodes ⟨21, by norm_num⟩) = 1 := by with_unfolding_all rfl
lemma diag_22 : evalDTerms (fastPsiTerms ⟨22, by norm_num⟩) (Zcodes ⟨22, by norm_num⟩) = 1 := by with_unfolding_all rfl
lemma diag_23 : evalDTerms (fastPsiTerms ⟨23, by norm_num⟩) (Zcodes ⟨23, by norm_num⟩) = 1 := by with_unfolding_all rfl
lemma diag_24 : evalDTerms (fastPsiTerms ⟨24, by norm_num⟩) (Zcodes ⟨24, by norm_num⟩) = 1 := by with_unfolding_all rfl
lemma diag_25 : evalDTerms (fastPsiTerms ⟨25, by norm_num⟩) (Zcodes ⟨25, by norm_num⟩) = 1 := by with_unfolding_all rfl
lemma diag_26 : evalDTerms (fastPsiTerms ⟨26, by norm_num⟩) (Zcodes ⟨26, by norm_num⟩) = 1 := by with_unfolding_all rfl
lemma diag_27 : evalDTerms (fastPsiTerms ⟨27, by norm_num⟩) (Zcodes ⟨27, by norm_num⟩) = 1 := by with_unfolding_all rfl
lemma diag_28 : evalDTerms (fastPsiTerms ⟨28, by norm_num⟩) (Zcodes ⟨28, by norm_num⟩) = 1 := by with_unfolding_all rfl
lemma diag_29 : evalDTerms (fastPsiTerms ⟨29, by norm_num⟩) (Zcodes ⟨29, by norm_num⟩) = 1 := by with_unfolding_all rfl
lemma diag_30 : evalDTerms (fastPsiTerms ⟨30, by norm_num⟩) (Zcodes ⟨30, by norm_num⟩) = 1 := by with_unfolding_all rfl
lemma diag_31 : evalDTerms (fastPsiTerms ⟨31, by norm_num⟩) (Zcodes ⟨31, by norm_num⟩) = 1 := by with_unfolding_all rfl
lemma diag_32 : evalDTerms (fastPsiTerms ⟨32, by norm_num⟩) (Zcodes ⟨32, by norm_num⟩) = 1 := by with_unfolding_all rfl
lemma diag_33 : evalDTerms (fastPsiTerms ⟨33, by norm_num⟩) (Zcodes ⟨33, by norm_num⟩) = 1 := by with_unfolding_all rfl
lemma diag_34 : evalDTerms (fastPsiTerms ⟨34, by norm_num⟩) (Zcodes ⟨34, by norm_num⟩) = 1 := by with_unfolding_all rfl
lemma diag_35 : evalDTerms (fastPsiTerms ⟨35, by norm_num⟩) (Zcodes ⟨35, by norm_num⟩) = 1 := by with_unfolding_all rfl
lemma diag_36 : evalDTerms (fastPsiTerms ⟨36, by norm_num⟩) (Zcodes ⟨36, by norm_num⟩) = 1 := by with_unfolding_all rfl
lemma diag_37 : evalDTerms (fastPsiTerms ⟨37, by norm_num⟩) (Zcodes ⟨37, by norm_num⟩) = 1 := by with_unfolding_all rfl
lemma diag_38 : evalDTerms (fastPsiTerms ⟨38, by norm_num⟩) (Zcodes ⟨38, by norm_num⟩) = 1 := by with_unfolding_all rfl
lemma diag_39 : evalDTerms (fastPsiTerms ⟨39, by norm_num⟩) (Zcodes ⟨39, by norm_num⟩) = 1 := by with_unfolding_all rfl
lemma diag_40 : evalDTerms (fastPsiTerms ⟨40, by norm_num⟩) (Zcodes ⟨40, by norm_num⟩) = 1 := by with_unfolding_all rfl
lemma diag_41 : evalDTerms (fastPsiTerms ⟨41, by norm_num⟩) (Zcodes ⟨41, by norm_num⟩) = 1 := by with_unfolding_all rfl
lemma diag_42 : evalDTerms (fastPsiTerms ⟨42, by norm_num⟩) (Zcodes ⟨42, by norm_num⟩) = 1 := by with_unfolding_all rfl
lemma diag_43 : evalDTerms (fastPsiTerms ⟨43, by norm_num⟩) (Zcodes ⟨43, by norm_num⟩) = 1 := by with_unfolding_all rfl
lemma diag_44 : evalDTerms (fastPsiTerms ⟨44, by norm_num⟩) (Zcodes ⟨44, by norm_num⟩) = 1 := by with_unfolding_all rfl
lemma diag_45 : evalDTerms (fastPsiTerms ⟨45, by norm_num⟩) (Zcodes ⟨45, by norm_num⟩) = 1 := by with_unfolding_all rfl
lemma diag_46 : evalDTerms (fastPsiTerms ⟨46, by norm_num⟩) (Zcodes ⟨46, by norm_num⟩) = 1 := by with_unfolding_all rfl
lemma diag_47 : evalDTerms (fastPsiTerms ⟨47, by norm_num⟩) (Zcodes ⟨47, by norm_num⟩) = 1 := by with_unfolding_all rfl
lemma diag_48 : evalDTerms (fastPsiTerms ⟨48, by norm_num⟩) (Zcodes ⟨48, by norm_num⟩) = 1 := by with_unfolding_all rfl
lemma diag_49 : evalDTerms (fastPsiTerms ⟨49, by norm_num⟩) (Zcodes ⟨49, by norm_num⟩) = 1 := by with_unfolding_all rfl
lemma diag_50 : evalDTerms (fastPsiTerms ⟨50, by norm_num⟩) (Zcodes ⟨50, by norm_num⟩) = 1 := by with_unfolding_all rfl
lemma diag_51 : evalDTerms (fastPsiTerms ⟨51, by norm_num⟩) (Zcodes ⟨51, by norm_num⟩) = 1 := by with_unfolding_all rfl
lemma diag_52 : evalDTerms (fastPsiTerms ⟨52, by norm_num⟩) (Zcodes ⟨52, by norm_num⟩) = 1 := by with_unfolding_all rfl
lemma diag_53 : evalDTerms (fastPsiTerms ⟨53, by norm_num⟩) (Zcodes ⟨53, by norm_num⟩) = 1 := by with_unfolding_all rfl
lemma diag_54 : evalDTerms (fastPsiTerms ⟨54, by norm_num⟩) (Zcodes ⟨54, by norm_num⟩) = 1 := by with_unfolding_all rfl
lemma diag_55 : evalDTerms (fastPsiTerms ⟨55, by norm_num⟩) (Zcodes ⟨55, by norm_num⟩) = 1 := by with_unfolding_all rfl
lemma diag_56 : evalDTerms (fastPsiTerms ⟨56, by norm_num⟩) (Zcodes ⟨56, by norm_num⟩) = 1 := by with_unfolding_all rfl
lemma diag_57 : evalDTerms (fastPsiTerms ⟨57, by norm_num⟩) (Zcodes ⟨57, by norm_num⟩) = 1 := by with_unfolding_all rfl
lemma diag_58 : evalDTerms (fastPsiTerms ⟨58, by norm_num⟩) (Zcodes ⟨58, by norm_num⟩) = 1 := by with_unfolding_all rfl
lemma diag_59 : evalDTerms (fastPsiTerms ⟨59, by norm_num⟩) (Zcodes ⟨59, by norm_num⟩) = 1 := by with_unfolding_all rfl
lemma diag_60 : evalDTerms (fastPsiTerms ⟨60, by norm_num⟩) (Zcodes ⟨60, by norm_num⟩) = 1 := by with_unfolding_all rfl
lemma diag_61 : evalDTerms (fastPsiTerms ⟨61, by norm_num⟩) (Zcodes ⟨61, by norm_num⟩) = 1 := by with_unfolding_all rfl
lemma diag_62 : evalDTerms (fastPsiTerms ⟨62, by norm_num⟩) (Zcodes ⟨62, by norm_num⟩) = 1 := by with_unfolding_all rfl
lemma diag_63 : evalDTerms (fastPsiTerms ⟨63, by norm_num⟩) (Zcodes ⟨63, by norm_num⟩) = 1 := by with_unfolding_all rfl
lemma diag_64 : evalDTerms (fastPsiTerms ⟨64, by norm_num⟩) (Zcodes ⟨64, by norm_num⟩) = 1 := by with_unfolding_all rfl
lemma diag_65 : evalDTerms (fastPsiTerms ⟨65, by norm_num⟩) (Zcodes ⟨65, by norm_num⟩) = 1 := by with_unfolding_all rfl
lemma diag_66 : evalDTerms (fastPsiTerms ⟨66, by norm_num⟩) (Zcodes ⟨66, by norm_num⟩) = 1 := by with_unfolding_all rfl
lemma diag_67 : evalDTerms (fastPsiTerms ⟨67, by norm_num⟩) (Zcodes ⟨67, by norm_num⟩) = 1 := by with_unfolding_all rfl
lemma diag_68 : evalDTerms (fastPsiTerms ⟨68, by norm_num⟩) (Zcodes ⟨68, by norm_num⟩) = 1 := by with_unfolding_all rfl
lemma diag_69 : evalDTerms (fastPsiTerms ⟨69, by norm_num⟩) (Zcodes ⟨69, by norm_num⟩) = 1 := by with_unfolding_all rfl
lemma diag_70 : evalDTerms (fastPsiTerms ⟨70, by norm_num⟩) (Zcodes ⟨70, by norm_num⟩) = 1 := by with_unfolding_all rfl
lemma diag_71 : evalDTerms (fastPsiTerms ⟨71, by norm_num⟩) (Zcodes ⟨71, by norm_num⟩) = 1 := by with_unfolding_all rfl
lemma diag_72 : evalDTerms (fastPsiTerms ⟨72, by norm_num⟩) (Zcodes ⟨72, by norm_num⟩) = 1 := by with_unfolding_all rfl
lemma diag_73 : evalDTerms (fastPsiTerms ⟨73, by norm_num⟩) (Zcodes ⟨73, by norm_num⟩) = 1 := by with_unfolding_all rfl
lemma diag_74 : evalDTerms (fastPsiTerms ⟨74, by norm_num⟩) (Zcodes ⟨74, by norm_num⟩) = 1 := by with_unfolding_all rfl
lemma diag_75 : evalDTerms (fastPsiTerms ⟨75, by norm_num⟩) (Zcodes ⟨75, by norm_num⟩) = 1 := by with_unfolding_all rfl
lemma diag_76 : evalDTerms (fastPsiTerms ⟨76, by norm_num⟩) (Zcodes ⟨76, by norm_num⟩) = 1 := by with_unfolding_all rfl
lemma diag_77 : evalDTerms (fastPsiTerms ⟨77, by norm_num⟩) (Zcodes ⟨77, by norm_num⟩) = 1 := by with_unfolding_all rfl
lemma diag_78 : evalDTerms (fastPsiTerms ⟨78, by norm_num⟩) (Zcodes ⟨78, by norm_num⟩) = 1 := by with_unfolding_all rfl
lemma diag_79 : evalDTerms (fastPsiTerms ⟨79, by norm_num⟩) (Zcodes ⟨79, by norm_num⟩) = 1 := by with_unfolding_all rfl
lemma diag_80 : evalDTerms (fastPsiTerms ⟨80, by norm_num⟩) (Zcodes ⟨80, by norm_num⟩) = 1 := by with_unfolding_all rfl
lemma diag_81 : evalDTerms (fastPsiTerms ⟨81, by norm_num⟩) (Zcodes ⟨81, by norm_num⟩) = 1 := by with_unfolding_all rfl
lemma diag_82 : evalDTerms (fastPsiTerms ⟨82, by norm_num⟩) (Zcodes ⟨82, by norm_num⟩) = 1 := by with_unfolding_all rfl
lemma diag_83 : evalDTerms (fastPsiTerms ⟨83, by norm_num⟩) (Zcodes ⟨83, by norm_num⟩) = 1 := by with_unfolding_all rfl
lemma diag_84 : evalDTerms (fastPsiTerms ⟨84, by norm_num⟩) (Zcodes ⟨84, by norm_num⟩) = 1 := by with_unfolding_all rfl
lemma diag_85 : evalDTerms (fastPsiTerms ⟨85, by norm_num⟩) (Zcodes ⟨85, by norm_num⟩) = 1 := by with_unfolding_all rfl
lemma diag_86 : evalDTerms (fastPsiTerms ⟨86, by norm_num⟩) (Zcodes ⟨86, by norm_num⟩) = 1 := by with_unfolding_all rfl
lemma diag_87 : evalDTerms (fastPsiTerms ⟨87, by norm_num⟩) (Zcodes ⟨87, by norm_num⟩) = 1 := by with_unfolding_all rfl
lemma diag_88 : evalDTerms (fastPsiTerms ⟨88, by norm_num⟩) (Zcodes ⟨88, by norm_num⟩) = 1 := by with_unfolding_all rfl
lemma diag_89 : evalDTerms (fastPsiTerms ⟨89, by norm_num⟩) (Zcodes ⟨89, by norm_num⟩) = 1 := by with_unfolding_all rfl
lemma diag_90 : evalDTerms (fastPsiTerms ⟨90, by norm_num⟩) (Zcodes ⟨90, by norm_num⟩) = 1 := by with_unfolding_all rfl
lemma diag_91 : evalDTerms (fastPsiTerms ⟨91, by norm_num⟩) (Zcodes ⟨91, by norm_num⟩) = 1 := by with_unfolding_all rfl
lemma diag_92 : evalDTerms (fastPsiTerms ⟨92, by norm_num⟩) (Zcodes ⟨92, by norm_num⟩) = 1 := by with_unfolding_all rfl
lemma diag_93 : evalDTerms (fastPsiTerms ⟨93, by norm_num⟩) (Zcodes ⟨93, by norm_num⟩) = 1 := by with_unfolding_all rfl
lemma diag_94 : evalDTerms (fastPsiTerms ⟨94, by norm_num⟩) (Zcodes ⟨94, by norm_num⟩) = 1 := by with_unfolding_all rfl
lemma diag_95 : evalDTerms (fastPsiTerms ⟨95, by norm_num⟩) (Zcodes ⟨95, by norm_num⟩) = 1 := by with_unfolding_all rfl
lemma diag_96 : evalDTerms (fastPsiTerms ⟨96, by norm_num⟩) (Zcodes ⟨96, by norm_num⟩) = 1 := by with_unfolding_all rfl
lemma diag_97 : evalDTerms (fastPsiTerms ⟨97, by norm_num⟩) (Zcodes ⟨97, by norm_num⟩) = 1 := by with_unfolding_all rfl
lemma diag_98 : evalDTerms (fastPsiTerms ⟨98, by norm_num⟩) (Zcodes ⟨98, by norm_num⟩) = 1 := by with_unfolding_all rfl
lemma diag_99 : evalDTerms (fastPsiTerms ⟨99, by norm_num⟩) (Zcodes ⟨99, by norm_num⟩) = 1 := by with_unfolding_all rfl
lemma diag_100 : evalDTerms (fastPsiTerms ⟨100, by norm_num⟩) (Zcodes ⟨100, by norm_num⟩) = 1 := by with_unfolding_all rfl
lemma diag_101 : evalDTerms (fastPsiTerms ⟨101, by norm_num⟩) (Zcodes ⟨101, by norm_num⟩) = 1 := by with_unfolding_all rfl
lemma diag_102 : evalDTerms (fastPsiTerms ⟨102, by norm_num⟩) (Zcodes ⟨102, by norm_num⟩) = 1 := by with_unfolding_all rfl
lemma diag_103 : evalDTerms (fastPsiTerms ⟨103, by norm_num⟩) (Zcodes ⟨103, by norm_num⟩) = 1 := by with_unfolding_all rfl
lemma diag_104 : evalDTerms (fastPsiTerms ⟨104, by norm_num⟩) (Zcodes ⟨104, by norm_num⟩) = 1 := by with_unfolding_all rfl
lemma diag_105 : evalDTerms (fastPsiTerms ⟨105, by norm_num⟩) (Zcodes ⟨105, by norm_num⟩) = 1 := by with_unfolding_all rfl
lemma diag_106 : evalDTerms (fastPsiTerms ⟨106, by norm_num⟩) (Zcodes ⟨106, by norm_num⟩) = 1 := by with_unfolding_all rfl
lemma diag_107 : evalDTerms (fastPsiTerms ⟨107, by norm_num⟩) (Zcodes ⟨107, by norm_num⟩) = 1 := by with_unfolding_all rfl
lemma diag_108 : evalDTerms (fastPsiTerms ⟨108, by norm_num⟩) (Zcodes ⟨108, by norm_num⟩) = 1 := by with_unfolding_all rfl
lemma diag_109 : evalDTerms (fastPsiTerms ⟨109, by norm_num⟩) (Zcodes ⟨109, by norm_num⟩) = 1 := by with_unfolding_all rfl
lemma diag_110 : evalDTerms (fastPsiTerms ⟨110, by norm_num⟩) (Zcodes ⟨110, by norm_num⟩) = 1 := by with_unfolding_all rfl
lemma diag_111 : evalDTerms (fastPsiTerms ⟨111, by norm_num⟩) (Zcodes ⟨111, by norm_num⟩) = 1 := by with_unfolding_all rfl
lemma diag_112 : evalDTerms (fastPsiTerms ⟨112, by norm_num⟩) (Zcodes ⟨112, by norm_num⟩) = 1 := by with_unfolding_all rfl
lemma diag_113 : evalDTerms (fastPsiTerms ⟨113, by norm_num⟩) (Zcodes ⟨113, by norm_num⟩) = 1 := by with_unfolding_all rfl
lemma diag_114 : evalDTerms (fastPsiTerms ⟨114, by norm_num⟩) (Zcodes ⟨114, by norm_num⟩) = 1 := by with_unfolding_all rfl
lemma diag_115 : evalDTerms (fastPsiTerms ⟨115, by norm_num⟩) (Zcodes ⟨115, by norm_num⟩) = 1 := by with_unfolding_all rfl
lemma diag_116 : evalDTerms (fastPsiTerms ⟨116, by norm_num⟩) (Zcodes ⟨116, by norm_num⟩) = 1 := by with_unfolding_all rfl
lemma diag_117 : evalDTerms (fastPsiTerms ⟨117, by norm_num⟩) (Zcodes ⟨117, by norm_num⟩) = 1 := by with_unfolding_all rfl
lemma diag_118 : evalDTerms (fastPsiTerms ⟨118, by norm_num⟩) (Zcodes ⟨118, by norm_num⟩) = 1 := by with_unfolding_all rfl
lemma diag_119 : evalDTerms (fastPsiTerms ⟨119, by norm_num⟩) (Zcodes ⟨119, by norm_num⟩) = 1 := by with_unfolding_all rfl
lemma diag_120 : evalDTerms (fastPsiTerms ⟨120, by norm_num⟩) (Zcodes ⟨120, by norm_num⟩) = 1 := by with_unfolding_all rfl
lemma diag_121 : evalDTerms (fastPsiTerms ⟨121, by norm_num⟩) (Zcodes ⟨121, by norm_num⟩) = 1 := by with_unfolding_all rfl
lemma diag_122 : evalDTerms (fastPsiTerms ⟨122, by norm_num⟩) (Zcodes ⟨122, by norm_num⟩) = 1 := by with_unfolding_all rfl
lemma diag_123 : evalDTerms (fastPsiTerms ⟨123, by norm_num⟩) (Zcodes ⟨123, by norm_num⟩) = 1 := by with_unfolding_all rfl
lemma diag_124 : evalDTerms (fastPsiTerms ⟨124, by norm_num⟩) (Zcodes ⟨124, by norm_num⟩) = 1 := by with_unfolding_all rfl
lemma diag_125 : evalDTerms (fastPsiTerms ⟨125, by norm_num⟩) (Zcodes ⟨125, by norm_num⟩) = 1 := by with_unfolding_all rfl
lemma diag_126 : evalDTerms (fastPsiTerms ⟨126, by norm_num⟩) (Zcodes ⟨126, by norm_num⟩) = 1 := by with_unfolding_all rfl
lemma diag_127 : evalDTerms (fastPsiTerms ⟨127, by norm_num⟩) (Zcodes ⟨127, by norm_num⟩) = 1 := by with_unfolding_all rfl
lemma diag_128 : evalDTerms (fastPsiTerms ⟨128, by norm_num⟩) (Zcodes ⟨128, by norm_num⟩) = 1 := by with_unfolding_all rfl
lemma diag_129 : evalDTerms (fastPsiTerms ⟨129, by norm_num⟩) (Zcodes ⟨129, by norm_num⟩) = 1 := by with_unfolding_all rfl
lemma diag_130 : evalDTerms (fastPsiTerms ⟨130, by norm_num⟩) (Zcodes ⟨130, by norm_num⟩) = 1 := by with_unfolding_all rfl
lemma diag_131 : evalDTerms (fastPsiTerms ⟨131, by norm_num⟩) (Zcodes ⟨131, by norm_num⟩) = 1 := by with_unfolding_all rfl
lemma diag_132 : evalDTerms (fastPsiTerms ⟨132, by norm_num⟩) (Zcodes ⟨132, by norm_num⟩) = 1 := by with_unfolding_all rfl
lemma diag_133 : evalDTerms (fastPsiTerms ⟨133, by norm_num⟩) (Zcodes ⟨133, by norm_num⟩) = 1 := by with_unfolding_all rfl
lemma diag_134 : evalDTerms (fastPsiTerms ⟨134, by norm_num⟩) (Zcodes ⟨134, by norm_num⟩) = 1 := by with_unfolding_all rfl
lemma diag_135 : evalDTerms (fastPsiTerms ⟨135, by norm_num⟩) (Zcodes ⟨135, by norm_num⟩) = 1 := by with_unfolding_all rfl
lemma diag_136 : evalDTerms (fastPsiTerms ⟨136, by norm_num⟩) (Zcodes ⟨136, by norm_num⟩) = 1 := by with_unfolding_all rfl
lemma diag_137 : evalDTerms (fastPsiTerms ⟨137, by norm_num⟩) (Zcodes ⟨137, by norm_num⟩) = 1 := by with_unfolding_all rfl
lemma diag_138 : evalDTerms (fastPsiTerms ⟨138, by norm_num⟩) (Zcodes ⟨138, by norm_num⟩) = 1 := by with_unfolding_all rfl
lemma diag_139 : evalDTerms (fastPsiTerms ⟨139, by norm_num⟩) (Zcodes ⟨139, by norm_num⟩) = 1 := by with_unfolding_all rfl
lemma diag_140 : evalDTerms (fastPsiTerms ⟨140, by norm_num⟩) (Zcodes ⟨140, by norm_num⟩) = 1 := by with_unfolding_all rfl
lemma diag_141 : evalDTerms (fastPsiTerms ⟨141, by norm_num⟩) (Zcodes ⟨141, by norm_num⟩) = 1 := by with_unfolding_all rfl
lemma diag_142 : evalDTerms (fastPsiTerms ⟨142, by norm_num⟩) (Zcodes ⟨142, by norm_num⟩) = 1 := by with_unfolding_all rfl
lemma diag_143 : evalDTerms (fastPsiTerms ⟨143, by norm_num⟩) (Zcodes ⟨143, by norm_num⟩) = 1 := by with_unfolding_all rfl
lemma diag_144 : evalDTerms (fastPsiTerms ⟨144, by norm_num⟩) (Zcodes ⟨144, by norm_num⟩) = 1 := by with_unfolding_all rfl
lemma diag_145 : evalDTerms (fastPsiTerms ⟨145, by norm_num⟩) (Zcodes ⟨145, by norm_num⟩) = 1 := by with_unfolding_all rfl
lemma diag_146 : evalDTerms (fastPsiTerms ⟨146, by norm_num⟩) (Zcodes ⟨146, by norm_num⟩) = 1 := by with_unfolding_all rfl
lemma diag_147 : evalDTerms (fastPsiTerms ⟨147, by norm_num⟩) (Zcodes ⟨147, by norm_num⟩) = 1 := by with_unfolding_all rfl
lemma diag_148 : evalDTerms (fastPsiTerms ⟨148, by norm_num⟩) (Zcodes ⟨148, by norm_num⟩) = 1 := by with_unfolding_all rfl
lemma diag_149 : evalDTerms (fastPsiTerms ⟨149, by norm_num⟩) (Zcodes ⟨149, by norm_num⟩) = 1 := by with_unfolding_all rfl
lemma diag_150 : evalDTerms (fastPsiTerms ⟨150, by norm_num⟩) (Zcodes ⟨150, by norm_num⟩) = 1 := by with_unfolding_all rfl
lemma diag_151 : evalDTerms (fastPsiTerms ⟨151, by norm_num⟩) (Zcodes ⟨151, by norm_num⟩) = 1 := by with_unfolding_all rfl
lemma diag_152 : evalDTerms (fastPsiTerms ⟨152, by norm_num⟩) (Zcodes ⟨152, by norm_num⟩) = 1 := by with_unfolding_all rfl
lemma diag_153 : evalDTerms (fastPsiTerms ⟨153, by norm_num⟩) (Zcodes ⟨153, by norm_num⟩) = 1 := by with_unfolding_all rfl
lemma diag_154 : evalDTerms (fastPsiTerms ⟨154, by norm_num⟩) (Zcodes ⟨154, by norm_num⟩) = 1 := by with_unfolding_all rfl
lemma diag_155 : evalDTerms (fastPsiTerms ⟨155, by norm_num⟩) (Zcodes ⟨155, by norm_num⟩) = 1 := by with_unfolding_all rfl
lemma diag_156 : evalDTerms (fastPsiTerms ⟨156, by norm_num⟩) (Zcodes ⟨156, by norm_num⟩) = 1 := by with_unfolding_all rfl
lemma diag_157 : evalDTerms (fastPsiTerms ⟨157, by norm_num⟩) (Zcodes ⟨157, by norm_num⟩) = 1 := by with_unfolding_all rfl
lemma diag_158 : evalDTerms (fastPsiTerms ⟨158, by norm_num⟩) (Zcodes ⟨158, by norm_num⟩) = 1 := by with_unfolding_all rfl
lemma diag_159 : evalDTerms (fastPsiTerms ⟨159, by norm_num⟩) (Zcodes ⟨159, by norm_num⟩) = 1 := by with_unfolding_all rfl
lemma diag_160 : evalDTerms (fastPsiTerms ⟨160, by norm_num⟩) (Zcodes ⟨160, by norm_num⟩) = 1 := by with_unfolding_all rfl
lemma diag_161 : evalDTerms (fastPsiTerms ⟨161, by norm_num⟩) (Zcodes ⟨161, by norm_num⟩) = 1 := by with_unfolding_all rfl
lemma diag_162 : evalDTerms (fastPsiTerms ⟨162, by norm_num⟩) (Zcodes ⟨162, by norm_num⟩) = 1 := by with_unfolding_all rfl
lemma diag_163 : evalDTerms (fastPsiTerms ⟨163, by norm_num⟩) (Zcodes ⟨163, by norm_num⟩) = 1 := by with_unfolding_all rfl
lemma diag_164 : evalDTerms (fastPsiTerms ⟨164, by norm_num⟩) (Zcodes ⟨164, by norm_num⟩) = 1 := by with_unfolding_all rfl
lemma diag_165 : evalDTerms (fastPsiTerms ⟨165, by norm_num⟩) (Zcodes ⟨165, by norm_num⟩) = 1 := by with_unfolding_all rfl
lemma diag_166 : evalDTerms (fastPsiTerms ⟨166, by norm_num⟩) (Zcodes ⟨166, by norm_num⟩) = 1 := by with_unfolding_all rfl
lemma diag_167 : evalDTerms (fastPsiTerms ⟨167, by norm_num⟩) (Zcodes ⟨167, by norm_num⟩) = 1 := by with_unfolding_all rfl
lemma diag_168 : evalDTerms (fastPsiTerms ⟨168, by norm_num⟩) (Zcodes ⟨168, by norm_num⟩) = 1 := by with_unfolding_all rfl
lemma diag_169 : evalDTerms (fastPsiTerms ⟨169, by norm_num⟩) (Zcodes ⟨169, by norm_num⟩) = 1 := by with_unfolding_all rfl
lemma diag_170 : evalDTerms (fastPsiTerms ⟨170, by norm_num⟩) (Zcodes ⟨170, by norm_num⟩) = 1 := by with_unfolding_all rfl
lemma diag_171 : evalDTerms (fastPsiTerms ⟨171, by norm_num⟩) (Zcodes ⟨171, by norm_num⟩) = 1 := by with_unfolding_all rfl
lemma diag_172 : evalDTerms (fastPsiTerms ⟨172, by norm_num⟩) (Zcodes ⟨172, by norm_num⟩) = 1 := by with_unfolding_all rfl
lemma diag_173 : evalDTerms (fastPsiTerms ⟨173, by norm_num⟩) (Zcodes ⟨173, by norm_num⟩) = 1 := by with_unfolding_all rfl
lemma diag_174 : evalDTerms (fastPsiTerms ⟨174, by norm_num⟩) (Zcodes ⟨174, by norm_num⟩) = 1 := by with_unfolding_all rfl
lemma diag_175 : evalDTerms (fastPsiTerms ⟨175, by norm_num⟩) (Zcodes ⟨175, by norm_num⟩) = 1 := by with_unfolding_all rfl
lemma diag_176 : evalDTerms (fastPsiTerms ⟨176, by norm_num⟩) (Zcodes ⟨176, by norm_num⟩) = 1 := by with_unfolding_all rfl
lemma diag_177 : evalDTerms (fastPsiTerms ⟨177, by norm_num⟩) (Zcodes ⟨177, by norm_num⟩) = 1 := by with_unfolding_all rfl
lemma diag_178 : evalDTerms (fastPsiTerms ⟨178, by norm_num⟩) (Zcodes ⟨178, by norm_num⟩) = 1 := by with_unfolding_all rfl
lemma diag_179 : evalDTerms (fastPsiTerms ⟨179, by norm_num⟩) (Zcodes ⟨179, by norm_num⟩) = 1 := by with_unfolding_all rfl
lemma diag_180 : evalDTerms (fastPsiTerms ⟨180, by norm_num⟩) (Zcodes ⟨180, by norm_num⟩) = 1 := by with_unfolding_all rfl
lemma diag_181 : evalDTerms (fastPsiTerms ⟨181, by norm_num⟩) (Zcodes ⟨181, by norm_num⟩) = 1 := by with_unfolding_all rfl
lemma diag_182 : evalDTerms (fastPsiTerms ⟨182, by norm_num⟩) (Zcodes ⟨182, by norm_num⟩) = 1 := by with_unfolding_all rfl
lemma diag_183 : evalDTerms (fastPsiTerms ⟨183, by norm_num⟩) (Zcodes ⟨183, by norm_num⟩) = 1 := by with_unfolding_all rfl
lemma diag_184 : evalDTerms (fastPsiTerms ⟨184, by norm_num⟩) (Zcodes ⟨184, by norm_num⟩) = 1 := by with_unfolding_all rfl
lemma diag_185 : evalDTerms (fastPsiTerms ⟨185, by norm_num⟩) (Zcodes ⟨185, by norm_num⟩) = 1 := by with_unfolding_all rfl
lemma diag_186 : evalDTerms (fastPsiTerms ⟨186, by norm_num⟩) (Zcodes ⟨186, by norm_num⟩) = 1 := by with_unfolding_all rfl
lemma diag_187 : evalDTerms (fastPsiTerms ⟨187, by norm_num⟩) (Zcodes ⟨187, by norm_num⟩) = 1 := by with_unfolding_all rfl
lemma diag_188 : evalDTerms (fastPsiTerms ⟨188, by norm_num⟩) (Zcodes ⟨188, by norm_num⟩) = 1 := by with_unfolding_all rfl
lemma diag_189 : evalDTerms (fastPsiTerms ⟨189, by norm_num⟩) (Zcodes ⟨189, by norm_num⟩) = 1 := by with_unfolding_all rfl
lemma diag_190 : evalDTerms (fastPsiTerms ⟨190, by norm_num⟩) (Zcodes ⟨190, by norm_num⟩) = 1 := by with_unfolding_all rfl
lemma diag_191 : evalDTerms (fastPsiTerms ⟨191, by norm_num⟩) (Zcodes ⟨191, by norm_num⟩) = 1 := by with_unfolding_all rfl
lemma diag_192 : evalDTerms (fastPsiTerms ⟨192, by norm_num⟩) (Zcodes ⟨192, by norm_num⟩) = 1 := by with_unfolding_all rfl
lemma diag_193 : evalDTerms (fastPsiTerms ⟨193, by norm_num⟩) (Zcodes ⟨193, by norm_num⟩) = 1 := by with_unfolding_all rfl
lemma diag_194 : evalDTerms (fastPsiTerms ⟨194, by norm_num⟩) (Zcodes ⟨194, by norm_num⟩) = 1 := by with_unfolding_all rfl
lemma diag_195 : evalDTerms (fastPsiTerms ⟨195, by norm_num⟩) (Zcodes ⟨195, by norm_num⟩) = 1 := by with_unfolding_all rfl
lemma diag_196 : evalDTerms (fastPsiTerms ⟨196, by norm_num⟩) (Zcodes ⟨196, by norm_num⟩) = 1 := by with_unfolding_all rfl
lemma diag_197 : evalDTerms (fastPsiTerms ⟨197, by norm_num⟩) (Zcodes ⟨197, by norm_num⟩) = 1 := by with_unfolding_all rfl
lemma diag_198 : evalDTerms (fastPsiTerms ⟨198, by norm_num⟩) (Zcodes ⟨198, by norm_num⟩) = 1 := by with_unfolding_all rfl
lemma diag_199 : evalDTerms (fastPsiTerms ⟨199, by norm_num⟩) (Zcodes ⟨199, by norm_num⟩) = 1 := by with_unfolding_all rfl
lemma diag_200 : evalDTerms (fastPsiTerms ⟨200, by norm_num⟩) (Zcodes ⟨200, by norm_num⟩) = 1 := by with_unfolding_all rfl
lemma diag_201 : evalDTerms (fastPsiTerms ⟨201, by norm_num⟩) (Zcodes ⟨201, by norm_num⟩) = 1 := by with_unfolding_all rfl
lemma diag_202 : evalDTerms (fastPsiTerms ⟨202, by norm_num⟩) (Zcodes ⟨202, by norm_num⟩) = 1 := by with_unfolding_all rfl
lemma diag_203 : evalDTerms (fastPsiTerms ⟨203, by norm_num⟩) (Zcodes ⟨203, by norm_num⟩) = 1 := by with_unfolding_all rfl
lemma diag_204 : evalDTerms (fastPsiTerms ⟨204, by norm_num⟩) (Zcodes ⟨204, by norm_num⟩) = 1 := by with_unfolding_all rfl
lemma diag_205 : evalDTerms (fastPsiTerms ⟨205, by norm_num⟩) (Zcodes ⟨205, by norm_num⟩) = 1 := by with_unfolding_all rfl
lemma diag_206 : evalDTerms (fastPsiTerms ⟨206, by norm_num⟩) (Zcodes ⟨206, by norm_num⟩) = 1 := by with_unfolding_all rfl
lemma diag_207 : evalDTerms (fastPsiTerms ⟨207, by norm_num⟩) (Zcodes ⟨207, by norm_num⟩) = 1 := by with_unfolding_all rfl
lemma diag_208 : evalDTerms (fastPsiTerms ⟨208, by norm_num⟩) (Zcodes ⟨208, by norm_num⟩) = 1 := by with_unfolding_all rfl
lemma diag_209 : evalDTerms (fastPsiTerms ⟨209, by norm_num⟩) (Zcodes ⟨209, by norm_num⟩) = 1 := by with_unfolding_all rfl
lemma diag_210 : evalDTerms (fastPsiTerms ⟨210, by norm_num⟩) (Zcodes ⟨210, by norm_num⟩) = 1 := by with_unfolding_all rfl
lemma diag_211 : evalDTerms (fastPsiTerms ⟨211, by norm_num⟩) (Zcodes ⟨211, by norm_num⟩) = 1 := by with_unfolding_all rfl
lemma diag_212 : evalDTerms (fastPsiTerms ⟨212, by norm_num⟩) (Zcodes ⟨212, by norm_num⟩) = 1 := by with_unfolding_all rfl
lemma diag_213 : evalDTerms (fastPsiTerms ⟨213, by norm_num⟩) (Zcodes ⟨213, by norm_num⟩) = 1 := by with_unfolding_all rfl
lemma diag_214 : evalDTerms (fastPsiTerms ⟨214, by norm_num⟩) (Zcodes ⟨214, by norm_num⟩) = 1 := by with_unfolding_all rfl
lemma diag_215 : evalDTerms (fastPsiTerms ⟨215, by norm_num⟩) (Zcodes ⟨215, by norm_num⟩) = 1 := by with_unfolding_all rfl
lemma diag_216 : evalDTerms (fastPsiTerms ⟨216, by norm_num⟩) (Zcodes ⟨216, by norm_num⟩) = 1 := by with_unfolding_all rfl
lemma diag_217 : evalDTerms (fastPsiTerms ⟨217, by norm_num⟩) (Zcodes ⟨217, by norm_num⟩) = 1 := by with_unfolding_all rfl
lemma diag_218 : evalDTerms (fastPsiTerms ⟨218, by norm_num⟩) (Zcodes ⟨218, by norm_num⟩) = 1 := by with_unfolding_all rfl
lemma diag_219 : evalDTerms (fastPsiTerms ⟨219, by norm_num⟩) (Zcodes ⟨219, by norm_num⟩) = 1 := by with_unfolding_all rfl
lemma diag_220 : evalDTerms (fastPsiTerms ⟨220, by norm_num⟩) (Zcodes ⟨220, by norm_num⟩) = 1 := by with_unfolding_all rfl
lemma diag_221 : evalDTerms (fastPsiTerms ⟨221, by norm_num⟩) (Zcodes ⟨221, by norm_num⟩) = 1 := by with_unfolding_all rfl
lemma diag_222 : evalDTerms (fastPsiTerms ⟨222, by norm_num⟩) (Zcodes ⟨222, by norm_num⟩) = 1 := by with_unfolding_all rfl
lemma diag_223 : evalDTerms (fastPsiTerms ⟨223, by norm_num⟩) (Zcodes ⟨223, by norm_num⟩) = 1 := by with_unfolding_all rfl
lemma diag_224 : evalDTerms (fastPsiTerms ⟨224, by norm_num⟩) (Zcodes ⟨224, by norm_num⟩) = 1 := by with_unfolding_all rfl
lemma diag_225 : evalDTerms (fastPsiTerms ⟨225, by norm_num⟩) (Zcodes ⟨225, by norm_num⟩) = 1 := by with_unfolding_all rfl
lemma diag_226 : evalDTerms (fastPsiTerms ⟨226, by norm_num⟩) (Zcodes ⟨226, by norm_num⟩) = 1 := by with_unfolding_all rfl
lemma diag_227 : evalDTerms (fastPsiTerms ⟨227, by norm_num⟩) (Zcodes ⟨227, by norm_num⟩) = 1 := by with_unfolding_all rfl
lemma diag_228 : evalDTerms (fastPsiTerms ⟨228, by norm_num⟩) (Zcodes ⟨228, by norm_num⟩) = 1 := by with_unfolding_all rfl
lemma diag_229 : evalDTerms (fastPsiTerms ⟨229, by norm_num⟩) (Zcodes ⟨229, by norm_num⟩) = 1 := by with_unfolding_all rfl
lemma diag_230 : evalDTerms (fastPsiTerms ⟨230, by norm_num⟩) (Zcodes ⟨230, by norm_num⟩) = 1 := by with_unfolding_all rfl
lemma diag_231 : evalDTerms (fastPsiTerms ⟨231, by norm_num⟩) (Zcodes ⟨231, by norm_num⟩) = 1 := by with_unfolding_all rfl
lemma diag_232 : evalDTerms (fastPsiTerms ⟨232, by norm_num⟩) (Zcodes ⟨232, by norm_num⟩) = 1 := by with_unfolding_all rfl
lemma diag_233 : evalDTerms (fastPsiTerms ⟨233, by norm_num⟩) (Zcodes ⟨233, by norm_num⟩) = 1 := by with_unfolding_all rfl
lemma diag_234 : evalDTerms (fastPsiTerms ⟨234, by norm_num⟩) (Zcodes ⟨234, by norm_num⟩) = 1 := by with_unfolding_all rfl
lemma diag_235 : evalDTerms (fastPsiTerms ⟨235, by norm_num⟩) (Zcodes ⟨235, by norm_num⟩) = 1 := by with_unfolding_all rfl
lemma diag_236 : evalDTerms (fastPsiTerms ⟨236, by norm_num⟩) (Zcodes ⟨236, by norm_num⟩) = 1 := by with_unfolding_all rfl
lemma diag_237 : evalDTerms (fastPsiTerms ⟨237, by norm_num⟩) (Zcodes ⟨237, by norm_num⟩) = 1 := by with_unfolding_all rfl
lemma diag_238 : evalDTerms (fastPsiTerms ⟨238, by norm_num⟩) (Zcodes ⟨238, by norm_num⟩) = 1 := by with_unfolding_all rfl
lemma diag_239 : evalDTerms (fastPsiTerms ⟨239, by norm_num⟩) (Zcodes ⟨239, by norm_num⟩) = 1 := by with_unfolding_all rfl
lemma diag_240 : evalDTerms (fastPsiTerms ⟨240, by norm_num⟩) (Zcodes ⟨240, by norm_num⟩) = 1 := by with_unfolding_all rfl
lemma diag_241 : evalDTerms (fastPsiTerms ⟨241, by norm_num⟩) (Zcodes ⟨241, by norm_num⟩) = 1 := by with_unfolding_all rfl
lemma diag_242 : evalDTerms (fastPsiTerms ⟨242, by norm_num⟩) (Zcodes ⟨242, by norm_num⟩) = 1 := by with_unfolding_all rfl
lemma diag_243 : evalDTerms (fastPsiTerms ⟨243, by norm_num⟩) (Zcodes ⟨243, by norm_num⟩) = 1 := by with_unfolding_all rfl
lemma diag_244 : evalDTerms (fastPsiTerms ⟨244, by norm_num⟩) (Zcodes ⟨244, by norm_num⟩) = 1 := by with_unfolding_all rfl
lemma diag_245 : evalDTerms (fastPsiTerms ⟨245, by norm_num⟩) (Zcodes ⟨245, by norm_num⟩) = 1 := by with_unfolding_all rfl
lemma diag_246 : evalDTerms (fastPsiTerms ⟨246, by norm_num⟩) (Zcodes ⟨246, by norm_num⟩) = 1 := by with_unfolding_all rfl
lemma diag_247 : evalDTerms (fastPsiTerms ⟨247, by norm_num⟩) (Zcodes ⟨247, by norm_num⟩) = 1 := by with_unfolding_all rfl
lemma diag_248 : evalDTerms (fastPsiTerms ⟨248, by norm_num⟩) (Zcodes ⟨248, by norm_num⟩) = 1 := by with_unfolding_all rfl
lemma diag_249 : evalDTerms (fastPsiTerms ⟨249, by norm_num⟩) (Zcodes ⟨249, by norm_num⟩) = 1 := by with_unfolding_all rfl
lemma diag_250 : evalDTerms (fastPsiTerms ⟨250, by norm_num⟩) (Zcodes ⟨250, by norm_num⟩) = 1 := by with_unfolding_all rfl
lemma psi_diag (i : Fin N) : psi i (Ztuple i) = 1 := by
  change Fin 251 at i
  fin_cases i
  · have hval : evalTerms (psiTerms ⟨0, by norm_num⟩) (Zcodes ⟨0, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans diag_0
    change formOfTerms (psiTerms ⟨0, by norm_num⟩) (fun s => matOfVec (Zcodes ⟨0, by norm_num⟩ s)) = 1
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨1, by norm_num⟩) (Zcodes ⟨1, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans diag_1
    change formOfTerms (psiTerms ⟨1, by norm_num⟩) (fun s => matOfVec (Zcodes ⟨1, by norm_num⟩ s)) = 1
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨2, by norm_num⟩) (Zcodes ⟨2, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans diag_2
    change formOfTerms (psiTerms ⟨2, by norm_num⟩) (fun s => matOfVec (Zcodes ⟨2, by norm_num⟩ s)) = 1
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨3, by norm_num⟩) (Zcodes ⟨3, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans diag_3
    change formOfTerms (psiTerms ⟨3, by norm_num⟩) (fun s => matOfVec (Zcodes ⟨3, by norm_num⟩ s)) = 1
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨4, by norm_num⟩) (Zcodes ⟨4, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans diag_4
    change formOfTerms (psiTerms ⟨4, by norm_num⟩) (fun s => matOfVec (Zcodes ⟨4, by norm_num⟩ s)) = 1
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨5, by norm_num⟩) (Zcodes ⟨5, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans diag_5
    change formOfTerms (psiTerms ⟨5, by norm_num⟩) (fun s => matOfVec (Zcodes ⟨5, by norm_num⟩ s)) = 1
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨6, by norm_num⟩) (Zcodes ⟨6, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans diag_6
    change formOfTerms (psiTerms ⟨6, by norm_num⟩) (fun s => matOfVec (Zcodes ⟨6, by norm_num⟩ s)) = 1
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨7, by norm_num⟩) (Zcodes ⟨7, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans diag_7
    change formOfTerms (psiTerms ⟨7, by norm_num⟩) (fun s => matOfVec (Zcodes ⟨7, by norm_num⟩ s)) = 1
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨8, by norm_num⟩) (Zcodes ⟨8, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans diag_8
    change formOfTerms (psiTerms ⟨8, by norm_num⟩) (fun s => matOfVec (Zcodes ⟨8, by norm_num⟩ s)) = 1
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨9, by norm_num⟩) (Zcodes ⟨9, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans diag_9
    change formOfTerms (psiTerms ⟨9, by norm_num⟩) (fun s => matOfVec (Zcodes ⟨9, by norm_num⟩ s)) = 1
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨10, by norm_num⟩) (Zcodes ⟨10, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans diag_10
    change formOfTerms (psiTerms ⟨10, by norm_num⟩) (fun s => matOfVec (Zcodes ⟨10, by norm_num⟩ s)) = 1
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨11, by norm_num⟩) (Zcodes ⟨11, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans diag_11
    change formOfTerms (psiTerms ⟨11, by norm_num⟩) (fun s => matOfVec (Zcodes ⟨11, by norm_num⟩ s)) = 1
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨12, by norm_num⟩) (Zcodes ⟨12, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans diag_12
    change formOfTerms (psiTerms ⟨12, by norm_num⟩) (fun s => matOfVec (Zcodes ⟨12, by norm_num⟩ s)) = 1
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨13, by norm_num⟩) (Zcodes ⟨13, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans diag_13
    change formOfTerms (psiTerms ⟨13, by norm_num⟩) (fun s => matOfVec (Zcodes ⟨13, by norm_num⟩ s)) = 1
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨14, by norm_num⟩) (Zcodes ⟨14, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans diag_14
    change formOfTerms (psiTerms ⟨14, by norm_num⟩) (fun s => matOfVec (Zcodes ⟨14, by norm_num⟩ s)) = 1
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨15, by norm_num⟩) (Zcodes ⟨15, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans diag_15
    change formOfTerms (psiTerms ⟨15, by norm_num⟩) (fun s => matOfVec (Zcodes ⟨15, by norm_num⟩ s)) = 1
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨16, by norm_num⟩) (Zcodes ⟨16, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans diag_16
    change formOfTerms (psiTerms ⟨16, by norm_num⟩) (fun s => matOfVec (Zcodes ⟨16, by norm_num⟩ s)) = 1
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨17, by norm_num⟩) (Zcodes ⟨17, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans diag_17
    change formOfTerms (psiTerms ⟨17, by norm_num⟩) (fun s => matOfVec (Zcodes ⟨17, by norm_num⟩ s)) = 1
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨18, by norm_num⟩) (Zcodes ⟨18, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans diag_18
    change formOfTerms (psiTerms ⟨18, by norm_num⟩) (fun s => matOfVec (Zcodes ⟨18, by norm_num⟩ s)) = 1
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨19, by norm_num⟩) (Zcodes ⟨19, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans diag_19
    change formOfTerms (psiTerms ⟨19, by norm_num⟩) (fun s => matOfVec (Zcodes ⟨19, by norm_num⟩ s)) = 1
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨20, by norm_num⟩) (Zcodes ⟨20, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans diag_20
    change formOfTerms (psiTerms ⟨20, by norm_num⟩) (fun s => matOfVec (Zcodes ⟨20, by norm_num⟩ s)) = 1
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨21, by norm_num⟩) (Zcodes ⟨21, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans diag_21
    change formOfTerms (psiTerms ⟨21, by norm_num⟩) (fun s => matOfVec (Zcodes ⟨21, by norm_num⟩ s)) = 1
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨22, by norm_num⟩) (Zcodes ⟨22, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans diag_22
    change formOfTerms (psiTerms ⟨22, by norm_num⟩) (fun s => matOfVec (Zcodes ⟨22, by norm_num⟩ s)) = 1
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨23, by norm_num⟩) (Zcodes ⟨23, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans diag_23
    change formOfTerms (psiTerms ⟨23, by norm_num⟩) (fun s => matOfVec (Zcodes ⟨23, by norm_num⟩ s)) = 1
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨24, by norm_num⟩) (Zcodes ⟨24, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans diag_24
    change formOfTerms (psiTerms ⟨24, by norm_num⟩) (fun s => matOfVec (Zcodes ⟨24, by norm_num⟩ s)) = 1
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨25, by norm_num⟩) (Zcodes ⟨25, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans diag_25
    change formOfTerms (psiTerms ⟨25, by norm_num⟩) (fun s => matOfVec (Zcodes ⟨25, by norm_num⟩ s)) = 1
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨26, by norm_num⟩) (Zcodes ⟨26, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans diag_26
    change formOfTerms (psiTerms ⟨26, by norm_num⟩) (fun s => matOfVec (Zcodes ⟨26, by norm_num⟩ s)) = 1
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨27, by norm_num⟩) (Zcodes ⟨27, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans diag_27
    change formOfTerms (psiTerms ⟨27, by norm_num⟩) (fun s => matOfVec (Zcodes ⟨27, by norm_num⟩ s)) = 1
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨28, by norm_num⟩) (Zcodes ⟨28, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans diag_28
    change formOfTerms (psiTerms ⟨28, by norm_num⟩) (fun s => matOfVec (Zcodes ⟨28, by norm_num⟩ s)) = 1
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨29, by norm_num⟩) (Zcodes ⟨29, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans diag_29
    change formOfTerms (psiTerms ⟨29, by norm_num⟩) (fun s => matOfVec (Zcodes ⟨29, by norm_num⟩ s)) = 1
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨30, by norm_num⟩) (Zcodes ⟨30, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans diag_30
    change formOfTerms (psiTerms ⟨30, by norm_num⟩) (fun s => matOfVec (Zcodes ⟨30, by norm_num⟩ s)) = 1
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨31, by norm_num⟩) (Zcodes ⟨31, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans diag_31
    change formOfTerms (psiTerms ⟨31, by norm_num⟩) (fun s => matOfVec (Zcodes ⟨31, by norm_num⟩ s)) = 1
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨32, by norm_num⟩) (Zcodes ⟨32, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans diag_32
    change formOfTerms (psiTerms ⟨32, by norm_num⟩) (fun s => matOfVec (Zcodes ⟨32, by norm_num⟩ s)) = 1
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨33, by norm_num⟩) (Zcodes ⟨33, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans diag_33
    change formOfTerms (psiTerms ⟨33, by norm_num⟩) (fun s => matOfVec (Zcodes ⟨33, by norm_num⟩ s)) = 1
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨34, by norm_num⟩) (Zcodes ⟨34, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans diag_34
    change formOfTerms (psiTerms ⟨34, by norm_num⟩) (fun s => matOfVec (Zcodes ⟨34, by norm_num⟩ s)) = 1
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨35, by norm_num⟩) (Zcodes ⟨35, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans diag_35
    change formOfTerms (psiTerms ⟨35, by norm_num⟩) (fun s => matOfVec (Zcodes ⟨35, by norm_num⟩ s)) = 1
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨36, by norm_num⟩) (Zcodes ⟨36, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans diag_36
    change formOfTerms (psiTerms ⟨36, by norm_num⟩) (fun s => matOfVec (Zcodes ⟨36, by norm_num⟩ s)) = 1
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨37, by norm_num⟩) (Zcodes ⟨37, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans diag_37
    change formOfTerms (psiTerms ⟨37, by norm_num⟩) (fun s => matOfVec (Zcodes ⟨37, by norm_num⟩ s)) = 1
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨38, by norm_num⟩) (Zcodes ⟨38, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans diag_38
    change formOfTerms (psiTerms ⟨38, by norm_num⟩) (fun s => matOfVec (Zcodes ⟨38, by norm_num⟩ s)) = 1
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨39, by norm_num⟩) (Zcodes ⟨39, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans diag_39
    change formOfTerms (psiTerms ⟨39, by norm_num⟩) (fun s => matOfVec (Zcodes ⟨39, by norm_num⟩ s)) = 1
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨40, by norm_num⟩) (Zcodes ⟨40, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans diag_40
    change formOfTerms (psiTerms ⟨40, by norm_num⟩) (fun s => matOfVec (Zcodes ⟨40, by norm_num⟩ s)) = 1
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨41, by norm_num⟩) (Zcodes ⟨41, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans diag_41
    change formOfTerms (psiTerms ⟨41, by norm_num⟩) (fun s => matOfVec (Zcodes ⟨41, by norm_num⟩ s)) = 1
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨42, by norm_num⟩) (Zcodes ⟨42, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans diag_42
    change formOfTerms (psiTerms ⟨42, by norm_num⟩) (fun s => matOfVec (Zcodes ⟨42, by norm_num⟩ s)) = 1
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨43, by norm_num⟩) (Zcodes ⟨43, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans diag_43
    change formOfTerms (psiTerms ⟨43, by norm_num⟩) (fun s => matOfVec (Zcodes ⟨43, by norm_num⟩ s)) = 1
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨44, by norm_num⟩) (Zcodes ⟨44, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans diag_44
    change formOfTerms (psiTerms ⟨44, by norm_num⟩) (fun s => matOfVec (Zcodes ⟨44, by norm_num⟩ s)) = 1
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨45, by norm_num⟩) (Zcodes ⟨45, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans diag_45
    change formOfTerms (psiTerms ⟨45, by norm_num⟩) (fun s => matOfVec (Zcodes ⟨45, by norm_num⟩ s)) = 1
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨46, by norm_num⟩) (Zcodes ⟨46, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans diag_46
    change formOfTerms (psiTerms ⟨46, by norm_num⟩) (fun s => matOfVec (Zcodes ⟨46, by norm_num⟩ s)) = 1
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨47, by norm_num⟩) (Zcodes ⟨47, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans diag_47
    change formOfTerms (psiTerms ⟨47, by norm_num⟩) (fun s => matOfVec (Zcodes ⟨47, by norm_num⟩ s)) = 1
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨48, by norm_num⟩) (Zcodes ⟨48, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans diag_48
    change formOfTerms (psiTerms ⟨48, by norm_num⟩) (fun s => matOfVec (Zcodes ⟨48, by norm_num⟩ s)) = 1
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨49, by norm_num⟩) (Zcodes ⟨49, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans diag_49
    change formOfTerms (psiTerms ⟨49, by norm_num⟩) (fun s => matOfVec (Zcodes ⟨49, by norm_num⟩ s)) = 1
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨50, by norm_num⟩) (Zcodes ⟨50, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans diag_50
    change formOfTerms (psiTerms ⟨50, by norm_num⟩) (fun s => matOfVec (Zcodes ⟨50, by norm_num⟩ s)) = 1
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨51, by norm_num⟩) (Zcodes ⟨51, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans diag_51
    change formOfTerms (psiTerms ⟨51, by norm_num⟩) (fun s => matOfVec (Zcodes ⟨51, by norm_num⟩ s)) = 1
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨52, by norm_num⟩) (Zcodes ⟨52, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans diag_52
    change formOfTerms (psiTerms ⟨52, by norm_num⟩) (fun s => matOfVec (Zcodes ⟨52, by norm_num⟩ s)) = 1
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨53, by norm_num⟩) (Zcodes ⟨53, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans diag_53
    change formOfTerms (psiTerms ⟨53, by norm_num⟩) (fun s => matOfVec (Zcodes ⟨53, by norm_num⟩ s)) = 1
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨54, by norm_num⟩) (Zcodes ⟨54, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans diag_54
    change formOfTerms (psiTerms ⟨54, by norm_num⟩) (fun s => matOfVec (Zcodes ⟨54, by norm_num⟩ s)) = 1
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨55, by norm_num⟩) (Zcodes ⟨55, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans diag_55
    change formOfTerms (psiTerms ⟨55, by norm_num⟩) (fun s => matOfVec (Zcodes ⟨55, by norm_num⟩ s)) = 1
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨56, by norm_num⟩) (Zcodes ⟨56, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans diag_56
    change formOfTerms (psiTerms ⟨56, by norm_num⟩) (fun s => matOfVec (Zcodes ⟨56, by norm_num⟩ s)) = 1
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨57, by norm_num⟩) (Zcodes ⟨57, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans diag_57
    change formOfTerms (psiTerms ⟨57, by norm_num⟩) (fun s => matOfVec (Zcodes ⟨57, by norm_num⟩ s)) = 1
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨58, by norm_num⟩) (Zcodes ⟨58, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans diag_58
    change formOfTerms (psiTerms ⟨58, by norm_num⟩) (fun s => matOfVec (Zcodes ⟨58, by norm_num⟩ s)) = 1
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨59, by norm_num⟩) (Zcodes ⟨59, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans diag_59
    change formOfTerms (psiTerms ⟨59, by norm_num⟩) (fun s => matOfVec (Zcodes ⟨59, by norm_num⟩ s)) = 1
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨60, by norm_num⟩) (Zcodes ⟨60, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans diag_60
    change formOfTerms (psiTerms ⟨60, by norm_num⟩) (fun s => matOfVec (Zcodes ⟨60, by norm_num⟩ s)) = 1
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨61, by norm_num⟩) (Zcodes ⟨61, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans diag_61
    change formOfTerms (psiTerms ⟨61, by norm_num⟩) (fun s => matOfVec (Zcodes ⟨61, by norm_num⟩ s)) = 1
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨62, by norm_num⟩) (Zcodes ⟨62, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans diag_62
    change formOfTerms (psiTerms ⟨62, by norm_num⟩) (fun s => matOfVec (Zcodes ⟨62, by norm_num⟩ s)) = 1
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨63, by norm_num⟩) (Zcodes ⟨63, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans diag_63
    change formOfTerms (psiTerms ⟨63, by norm_num⟩) (fun s => matOfVec (Zcodes ⟨63, by norm_num⟩ s)) = 1
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨64, by norm_num⟩) (Zcodes ⟨64, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans diag_64
    change formOfTerms (psiTerms ⟨64, by norm_num⟩) (fun s => matOfVec (Zcodes ⟨64, by norm_num⟩ s)) = 1
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨65, by norm_num⟩) (Zcodes ⟨65, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans diag_65
    change formOfTerms (psiTerms ⟨65, by norm_num⟩) (fun s => matOfVec (Zcodes ⟨65, by norm_num⟩ s)) = 1
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨66, by norm_num⟩) (Zcodes ⟨66, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans diag_66
    change formOfTerms (psiTerms ⟨66, by norm_num⟩) (fun s => matOfVec (Zcodes ⟨66, by norm_num⟩ s)) = 1
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨67, by norm_num⟩) (Zcodes ⟨67, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans diag_67
    change formOfTerms (psiTerms ⟨67, by norm_num⟩) (fun s => matOfVec (Zcodes ⟨67, by norm_num⟩ s)) = 1
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨68, by norm_num⟩) (Zcodes ⟨68, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans diag_68
    change formOfTerms (psiTerms ⟨68, by norm_num⟩) (fun s => matOfVec (Zcodes ⟨68, by norm_num⟩ s)) = 1
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨69, by norm_num⟩) (Zcodes ⟨69, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans diag_69
    change formOfTerms (psiTerms ⟨69, by norm_num⟩) (fun s => matOfVec (Zcodes ⟨69, by norm_num⟩ s)) = 1
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨70, by norm_num⟩) (Zcodes ⟨70, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans diag_70
    change formOfTerms (psiTerms ⟨70, by norm_num⟩) (fun s => matOfVec (Zcodes ⟨70, by norm_num⟩ s)) = 1
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨71, by norm_num⟩) (Zcodes ⟨71, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans diag_71
    change formOfTerms (psiTerms ⟨71, by norm_num⟩) (fun s => matOfVec (Zcodes ⟨71, by norm_num⟩ s)) = 1
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨72, by norm_num⟩) (Zcodes ⟨72, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans diag_72
    change formOfTerms (psiTerms ⟨72, by norm_num⟩) (fun s => matOfVec (Zcodes ⟨72, by norm_num⟩ s)) = 1
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨73, by norm_num⟩) (Zcodes ⟨73, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans diag_73
    change formOfTerms (psiTerms ⟨73, by norm_num⟩) (fun s => matOfVec (Zcodes ⟨73, by norm_num⟩ s)) = 1
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨74, by norm_num⟩) (Zcodes ⟨74, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans diag_74
    change formOfTerms (psiTerms ⟨74, by norm_num⟩) (fun s => matOfVec (Zcodes ⟨74, by norm_num⟩ s)) = 1
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨75, by norm_num⟩) (Zcodes ⟨75, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans diag_75
    change formOfTerms (psiTerms ⟨75, by norm_num⟩) (fun s => matOfVec (Zcodes ⟨75, by norm_num⟩ s)) = 1
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨76, by norm_num⟩) (Zcodes ⟨76, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans diag_76
    change formOfTerms (psiTerms ⟨76, by norm_num⟩) (fun s => matOfVec (Zcodes ⟨76, by norm_num⟩ s)) = 1
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨77, by norm_num⟩) (Zcodes ⟨77, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans diag_77
    change formOfTerms (psiTerms ⟨77, by norm_num⟩) (fun s => matOfVec (Zcodes ⟨77, by norm_num⟩ s)) = 1
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨78, by norm_num⟩) (Zcodes ⟨78, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans diag_78
    change formOfTerms (psiTerms ⟨78, by norm_num⟩) (fun s => matOfVec (Zcodes ⟨78, by norm_num⟩ s)) = 1
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨79, by norm_num⟩) (Zcodes ⟨79, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans diag_79
    change formOfTerms (psiTerms ⟨79, by norm_num⟩) (fun s => matOfVec (Zcodes ⟨79, by norm_num⟩ s)) = 1
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨80, by norm_num⟩) (Zcodes ⟨80, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans diag_80
    change formOfTerms (psiTerms ⟨80, by norm_num⟩) (fun s => matOfVec (Zcodes ⟨80, by norm_num⟩ s)) = 1
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨81, by norm_num⟩) (Zcodes ⟨81, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans diag_81
    change formOfTerms (psiTerms ⟨81, by norm_num⟩) (fun s => matOfVec (Zcodes ⟨81, by norm_num⟩ s)) = 1
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨82, by norm_num⟩) (Zcodes ⟨82, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans diag_82
    change formOfTerms (psiTerms ⟨82, by norm_num⟩) (fun s => matOfVec (Zcodes ⟨82, by norm_num⟩ s)) = 1
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨83, by norm_num⟩) (Zcodes ⟨83, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans diag_83
    change formOfTerms (psiTerms ⟨83, by norm_num⟩) (fun s => matOfVec (Zcodes ⟨83, by norm_num⟩ s)) = 1
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨84, by norm_num⟩) (Zcodes ⟨84, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans diag_84
    change formOfTerms (psiTerms ⟨84, by norm_num⟩) (fun s => matOfVec (Zcodes ⟨84, by norm_num⟩ s)) = 1
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨85, by norm_num⟩) (Zcodes ⟨85, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans diag_85
    change formOfTerms (psiTerms ⟨85, by norm_num⟩) (fun s => matOfVec (Zcodes ⟨85, by norm_num⟩ s)) = 1
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨86, by norm_num⟩) (Zcodes ⟨86, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans diag_86
    change formOfTerms (psiTerms ⟨86, by norm_num⟩) (fun s => matOfVec (Zcodes ⟨86, by norm_num⟩ s)) = 1
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨87, by norm_num⟩) (Zcodes ⟨87, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans diag_87
    change formOfTerms (psiTerms ⟨87, by norm_num⟩) (fun s => matOfVec (Zcodes ⟨87, by norm_num⟩ s)) = 1
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨88, by norm_num⟩) (Zcodes ⟨88, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans diag_88
    change formOfTerms (psiTerms ⟨88, by norm_num⟩) (fun s => matOfVec (Zcodes ⟨88, by norm_num⟩ s)) = 1
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨89, by norm_num⟩) (Zcodes ⟨89, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans diag_89
    change formOfTerms (psiTerms ⟨89, by norm_num⟩) (fun s => matOfVec (Zcodes ⟨89, by norm_num⟩ s)) = 1
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨90, by norm_num⟩) (Zcodes ⟨90, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans diag_90
    change formOfTerms (psiTerms ⟨90, by norm_num⟩) (fun s => matOfVec (Zcodes ⟨90, by norm_num⟩ s)) = 1
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨91, by norm_num⟩) (Zcodes ⟨91, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans diag_91
    change formOfTerms (psiTerms ⟨91, by norm_num⟩) (fun s => matOfVec (Zcodes ⟨91, by norm_num⟩ s)) = 1
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨92, by norm_num⟩) (Zcodes ⟨92, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans diag_92
    change formOfTerms (psiTerms ⟨92, by norm_num⟩) (fun s => matOfVec (Zcodes ⟨92, by norm_num⟩ s)) = 1
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨93, by norm_num⟩) (Zcodes ⟨93, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans diag_93
    change formOfTerms (psiTerms ⟨93, by norm_num⟩) (fun s => matOfVec (Zcodes ⟨93, by norm_num⟩ s)) = 1
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨94, by norm_num⟩) (Zcodes ⟨94, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans diag_94
    change formOfTerms (psiTerms ⟨94, by norm_num⟩) (fun s => matOfVec (Zcodes ⟨94, by norm_num⟩ s)) = 1
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨95, by norm_num⟩) (Zcodes ⟨95, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans diag_95
    change formOfTerms (psiTerms ⟨95, by norm_num⟩) (fun s => matOfVec (Zcodes ⟨95, by norm_num⟩ s)) = 1
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨96, by norm_num⟩) (Zcodes ⟨96, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans diag_96
    change formOfTerms (psiTerms ⟨96, by norm_num⟩) (fun s => matOfVec (Zcodes ⟨96, by norm_num⟩ s)) = 1
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨97, by norm_num⟩) (Zcodes ⟨97, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans diag_97
    change formOfTerms (psiTerms ⟨97, by norm_num⟩) (fun s => matOfVec (Zcodes ⟨97, by norm_num⟩ s)) = 1
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨98, by norm_num⟩) (Zcodes ⟨98, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans diag_98
    change formOfTerms (psiTerms ⟨98, by norm_num⟩) (fun s => matOfVec (Zcodes ⟨98, by norm_num⟩ s)) = 1
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨99, by norm_num⟩) (Zcodes ⟨99, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans diag_99
    change formOfTerms (psiTerms ⟨99, by norm_num⟩) (fun s => matOfVec (Zcodes ⟨99, by norm_num⟩ s)) = 1
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨100, by norm_num⟩) (Zcodes ⟨100, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans diag_100
    change formOfTerms (psiTerms ⟨100, by norm_num⟩) (fun s => matOfVec (Zcodes ⟨100, by norm_num⟩ s)) = 1
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨101, by norm_num⟩) (Zcodes ⟨101, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans diag_101
    change formOfTerms (psiTerms ⟨101, by norm_num⟩) (fun s => matOfVec (Zcodes ⟨101, by norm_num⟩ s)) = 1
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨102, by norm_num⟩) (Zcodes ⟨102, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans diag_102
    change formOfTerms (psiTerms ⟨102, by norm_num⟩) (fun s => matOfVec (Zcodes ⟨102, by norm_num⟩ s)) = 1
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨103, by norm_num⟩) (Zcodes ⟨103, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans diag_103
    change formOfTerms (psiTerms ⟨103, by norm_num⟩) (fun s => matOfVec (Zcodes ⟨103, by norm_num⟩ s)) = 1
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨104, by norm_num⟩) (Zcodes ⟨104, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans diag_104
    change formOfTerms (psiTerms ⟨104, by norm_num⟩) (fun s => matOfVec (Zcodes ⟨104, by norm_num⟩ s)) = 1
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨105, by norm_num⟩) (Zcodes ⟨105, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans diag_105
    change formOfTerms (psiTerms ⟨105, by norm_num⟩) (fun s => matOfVec (Zcodes ⟨105, by norm_num⟩ s)) = 1
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨106, by norm_num⟩) (Zcodes ⟨106, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans diag_106
    change formOfTerms (psiTerms ⟨106, by norm_num⟩) (fun s => matOfVec (Zcodes ⟨106, by norm_num⟩ s)) = 1
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨107, by norm_num⟩) (Zcodes ⟨107, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans diag_107
    change formOfTerms (psiTerms ⟨107, by norm_num⟩) (fun s => matOfVec (Zcodes ⟨107, by norm_num⟩ s)) = 1
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨108, by norm_num⟩) (Zcodes ⟨108, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans diag_108
    change formOfTerms (psiTerms ⟨108, by norm_num⟩) (fun s => matOfVec (Zcodes ⟨108, by norm_num⟩ s)) = 1
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨109, by norm_num⟩) (Zcodes ⟨109, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans diag_109
    change formOfTerms (psiTerms ⟨109, by norm_num⟩) (fun s => matOfVec (Zcodes ⟨109, by norm_num⟩ s)) = 1
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨110, by norm_num⟩) (Zcodes ⟨110, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans diag_110
    change formOfTerms (psiTerms ⟨110, by norm_num⟩) (fun s => matOfVec (Zcodes ⟨110, by norm_num⟩ s)) = 1
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨111, by norm_num⟩) (Zcodes ⟨111, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans diag_111
    change formOfTerms (psiTerms ⟨111, by norm_num⟩) (fun s => matOfVec (Zcodes ⟨111, by norm_num⟩ s)) = 1
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨112, by norm_num⟩) (Zcodes ⟨112, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans diag_112
    change formOfTerms (psiTerms ⟨112, by norm_num⟩) (fun s => matOfVec (Zcodes ⟨112, by norm_num⟩ s)) = 1
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨113, by norm_num⟩) (Zcodes ⟨113, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans diag_113
    change formOfTerms (psiTerms ⟨113, by norm_num⟩) (fun s => matOfVec (Zcodes ⟨113, by norm_num⟩ s)) = 1
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨114, by norm_num⟩) (Zcodes ⟨114, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans diag_114
    change formOfTerms (psiTerms ⟨114, by norm_num⟩) (fun s => matOfVec (Zcodes ⟨114, by norm_num⟩ s)) = 1
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨115, by norm_num⟩) (Zcodes ⟨115, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans diag_115
    change formOfTerms (psiTerms ⟨115, by norm_num⟩) (fun s => matOfVec (Zcodes ⟨115, by norm_num⟩ s)) = 1
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨116, by norm_num⟩) (Zcodes ⟨116, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans diag_116
    change formOfTerms (psiTerms ⟨116, by norm_num⟩) (fun s => matOfVec (Zcodes ⟨116, by norm_num⟩ s)) = 1
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨117, by norm_num⟩) (Zcodes ⟨117, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans diag_117
    change formOfTerms (psiTerms ⟨117, by norm_num⟩) (fun s => matOfVec (Zcodes ⟨117, by norm_num⟩ s)) = 1
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨118, by norm_num⟩) (Zcodes ⟨118, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans diag_118
    change formOfTerms (psiTerms ⟨118, by norm_num⟩) (fun s => matOfVec (Zcodes ⟨118, by norm_num⟩ s)) = 1
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨119, by norm_num⟩) (Zcodes ⟨119, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans diag_119
    change formOfTerms (psiTerms ⟨119, by norm_num⟩) (fun s => matOfVec (Zcodes ⟨119, by norm_num⟩ s)) = 1
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨120, by norm_num⟩) (Zcodes ⟨120, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans diag_120
    change formOfTerms (psiTerms ⟨120, by norm_num⟩) (fun s => matOfVec (Zcodes ⟨120, by norm_num⟩ s)) = 1
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨121, by norm_num⟩) (Zcodes ⟨121, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans diag_121
    change formOfTerms (psiTerms ⟨121, by norm_num⟩) (fun s => matOfVec (Zcodes ⟨121, by norm_num⟩ s)) = 1
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨122, by norm_num⟩) (Zcodes ⟨122, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans diag_122
    change formOfTerms (psiTerms ⟨122, by norm_num⟩) (fun s => matOfVec (Zcodes ⟨122, by norm_num⟩ s)) = 1
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨123, by norm_num⟩) (Zcodes ⟨123, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans diag_123
    change formOfTerms (psiTerms ⟨123, by norm_num⟩) (fun s => matOfVec (Zcodes ⟨123, by norm_num⟩ s)) = 1
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨124, by norm_num⟩) (Zcodes ⟨124, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans diag_124
    change formOfTerms (psiTerms ⟨124, by norm_num⟩) (fun s => matOfVec (Zcodes ⟨124, by norm_num⟩ s)) = 1
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨125, by norm_num⟩) (Zcodes ⟨125, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans diag_125
    change formOfTerms (psiTerms ⟨125, by norm_num⟩) (fun s => matOfVec (Zcodes ⟨125, by norm_num⟩ s)) = 1
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨126, by norm_num⟩) (Zcodes ⟨126, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans diag_126
    change formOfTerms (psiTerms ⟨126, by norm_num⟩) (fun s => matOfVec (Zcodes ⟨126, by norm_num⟩ s)) = 1
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨127, by norm_num⟩) (Zcodes ⟨127, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans diag_127
    change formOfTerms (psiTerms ⟨127, by norm_num⟩) (fun s => matOfVec (Zcodes ⟨127, by norm_num⟩ s)) = 1
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨128, by norm_num⟩) (Zcodes ⟨128, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans diag_128
    change formOfTerms (psiTerms ⟨128, by norm_num⟩) (fun s => matOfVec (Zcodes ⟨128, by norm_num⟩ s)) = 1
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨129, by norm_num⟩) (Zcodes ⟨129, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans diag_129
    change formOfTerms (psiTerms ⟨129, by norm_num⟩) (fun s => matOfVec (Zcodes ⟨129, by norm_num⟩ s)) = 1
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨130, by norm_num⟩) (Zcodes ⟨130, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans diag_130
    change formOfTerms (psiTerms ⟨130, by norm_num⟩) (fun s => matOfVec (Zcodes ⟨130, by norm_num⟩ s)) = 1
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨131, by norm_num⟩) (Zcodes ⟨131, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans diag_131
    change formOfTerms (psiTerms ⟨131, by norm_num⟩) (fun s => matOfVec (Zcodes ⟨131, by norm_num⟩ s)) = 1
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨132, by norm_num⟩) (Zcodes ⟨132, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans diag_132
    change formOfTerms (psiTerms ⟨132, by norm_num⟩) (fun s => matOfVec (Zcodes ⟨132, by norm_num⟩ s)) = 1
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨133, by norm_num⟩) (Zcodes ⟨133, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans diag_133
    change formOfTerms (psiTerms ⟨133, by norm_num⟩) (fun s => matOfVec (Zcodes ⟨133, by norm_num⟩ s)) = 1
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨134, by norm_num⟩) (Zcodes ⟨134, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans diag_134
    change formOfTerms (psiTerms ⟨134, by norm_num⟩) (fun s => matOfVec (Zcodes ⟨134, by norm_num⟩ s)) = 1
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨135, by norm_num⟩) (Zcodes ⟨135, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans diag_135
    change formOfTerms (psiTerms ⟨135, by norm_num⟩) (fun s => matOfVec (Zcodes ⟨135, by norm_num⟩ s)) = 1
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨136, by norm_num⟩) (Zcodes ⟨136, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans diag_136
    change formOfTerms (psiTerms ⟨136, by norm_num⟩) (fun s => matOfVec (Zcodes ⟨136, by norm_num⟩ s)) = 1
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨137, by norm_num⟩) (Zcodes ⟨137, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans diag_137
    change formOfTerms (psiTerms ⟨137, by norm_num⟩) (fun s => matOfVec (Zcodes ⟨137, by norm_num⟩ s)) = 1
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨138, by norm_num⟩) (Zcodes ⟨138, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans diag_138
    change formOfTerms (psiTerms ⟨138, by norm_num⟩) (fun s => matOfVec (Zcodes ⟨138, by norm_num⟩ s)) = 1
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨139, by norm_num⟩) (Zcodes ⟨139, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans diag_139
    change formOfTerms (psiTerms ⟨139, by norm_num⟩) (fun s => matOfVec (Zcodes ⟨139, by norm_num⟩ s)) = 1
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨140, by norm_num⟩) (Zcodes ⟨140, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans diag_140
    change formOfTerms (psiTerms ⟨140, by norm_num⟩) (fun s => matOfVec (Zcodes ⟨140, by norm_num⟩ s)) = 1
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨141, by norm_num⟩) (Zcodes ⟨141, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans diag_141
    change formOfTerms (psiTerms ⟨141, by norm_num⟩) (fun s => matOfVec (Zcodes ⟨141, by norm_num⟩ s)) = 1
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨142, by norm_num⟩) (Zcodes ⟨142, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans diag_142
    change formOfTerms (psiTerms ⟨142, by norm_num⟩) (fun s => matOfVec (Zcodes ⟨142, by norm_num⟩ s)) = 1
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨143, by norm_num⟩) (Zcodes ⟨143, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans diag_143
    change formOfTerms (psiTerms ⟨143, by norm_num⟩) (fun s => matOfVec (Zcodes ⟨143, by norm_num⟩ s)) = 1
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨144, by norm_num⟩) (Zcodes ⟨144, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans diag_144
    change formOfTerms (psiTerms ⟨144, by norm_num⟩) (fun s => matOfVec (Zcodes ⟨144, by norm_num⟩ s)) = 1
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨145, by norm_num⟩) (Zcodes ⟨145, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans diag_145
    change formOfTerms (psiTerms ⟨145, by norm_num⟩) (fun s => matOfVec (Zcodes ⟨145, by norm_num⟩ s)) = 1
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨146, by norm_num⟩) (Zcodes ⟨146, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans diag_146
    change formOfTerms (psiTerms ⟨146, by norm_num⟩) (fun s => matOfVec (Zcodes ⟨146, by norm_num⟩ s)) = 1
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨147, by norm_num⟩) (Zcodes ⟨147, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans diag_147
    change formOfTerms (psiTerms ⟨147, by norm_num⟩) (fun s => matOfVec (Zcodes ⟨147, by norm_num⟩ s)) = 1
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨148, by norm_num⟩) (Zcodes ⟨148, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans diag_148
    change formOfTerms (psiTerms ⟨148, by norm_num⟩) (fun s => matOfVec (Zcodes ⟨148, by norm_num⟩ s)) = 1
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨149, by norm_num⟩) (Zcodes ⟨149, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans diag_149
    change formOfTerms (psiTerms ⟨149, by norm_num⟩) (fun s => matOfVec (Zcodes ⟨149, by norm_num⟩ s)) = 1
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨150, by norm_num⟩) (Zcodes ⟨150, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans diag_150
    change formOfTerms (psiTerms ⟨150, by norm_num⟩) (fun s => matOfVec (Zcodes ⟨150, by norm_num⟩ s)) = 1
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨151, by norm_num⟩) (Zcodes ⟨151, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans diag_151
    change formOfTerms (psiTerms ⟨151, by norm_num⟩) (fun s => matOfVec (Zcodes ⟨151, by norm_num⟩ s)) = 1
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨152, by norm_num⟩) (Zcodes ⟨152, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans diag_152
    change formOfTerms (psiTerms ⟨152, by norm_num⟩) (fun s => matOfVec (Zcodes ⟨152, by norm_num⟩ s)) = 1
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨153, by norm_num⟩) (Zcodes ⟨153, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans diag_153
    change formOfTerms (psiTerms ⟨153, by norm_num⟩) (fun s => matOfVec (Zcodes ⟨153, by norm_num⟩ s)) = 1
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨154, by norm_num⟩) (Zcodes ⟨154, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans diag_154
    change formOfTerms (psiTerms ⟨154, by norm_num⟩) (fun s => matOfVec (Zcodes ⟨154, by norm_num⟩ s)) = 1
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨155, by norm_num⟩) (Zcodes ⟨155, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans diag_155
    change formOfTerms (psiTerms ⟨155, by norm_num⟩) (fun s => matOfVec (Zcodes ⟨155, by norm_num⟩ s)) = 1
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨156, by norm_num⟩) (Zcodes ⟨156, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans diag_156
    change formOfTerms (psiTerms ⟨156, by norm_num⟩) (fun s => matOfVec (Zcodes ⟨156, by norm_num⟩ s)) = 1
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨157, by norm_num⟩) (Zcodes ⟨157, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans diag_157
    change formOfTerms (psiTerms ⟨157, by norm_num⟩) (fun s => matOfVec (Zcodes ⟨157, by norm_num⟩ s)) = 1
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨158, by norm_num⟩) (Zcodes ⟨158, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans diag_158
    change formOfTerms (psiTerms ⟨158, by norm_num⟩) (fun s => matOfVec (Zcodes ⟨158, by norm_num⟩ s)) = 1
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨159, by norm_num⟩) (Zcodes ⟨159, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans diag_159
    change formOfTerms (psiTerms ⟨159, by norm_num⟩) (fun s => matOfVec (Zcodes ⟨159, by norm_num⟩ s)) = 1
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨160, by norm_num⟩) (Zcodes ⟨160, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans diag_160
    change formOfTerms (psiTerms ⟨160, by norm_num⟩) (fun s => matOfVec (Zcodes ⟨160, by norm_num⟩ s)) = 1
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨161, by norm_num⟩) (Zcodes ⟨161, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans diag_161
    change formOfTerms (psiTerms ⟨161, by norm_num⟩) (fun s => matOfVec (Zcodes ⟨161, by norm_num⟩ s)) = 1
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨162, by norm_num⟩) (Zcodes ⟨162, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans diag_162
    change formOfTerms (psiTerms ⟨162, by norm_num⟩) (fun s => matOfVec (Zcodes ⟨162, by norm_num⟩ s)) = 1
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨163, by norm_num⟩) (Zcodes ⟨163, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans diag_163
    change formOfTerms (psiTerms ⟨163, by norm_num⟩) (fun s => matOfVec (Zcodes ⟨163, by norm_num⟩ s)) = 1
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨164, by norm_num⟩) (Zcodes ⟨164, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans diag_164
    change formOfTerms (psiTerms ⟨164, by norm_num⟩) (fun s => matOfVec (Zcodes ⟨164, by norm_num⟩ s)) = 1
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨165, by norm_num⟩) (Zcodes ⟨165, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans diag_165
    change formOfTerms (psiTerms ⟨165, by norm_num⟩) (fun s => matOfVec (Zcodes ⟨165, by norm_num⟩ s)) = 1
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨166, by norm_num⟩) (Zcodes ⟨166, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans diag_166
    change formOfTerms (psiTerms ⟨166, by norm_num⟩) (fun s => matOfVec (Zcodes ⟨166, by norm_num⟩ s)) = 1
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨167, by norm_num⟩) (Zcodes ⟨167, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans diag_167
    change formOfTerms (psiTerms ⟨167, by norm_num⟩) (fun s => matOfVec (Zcodes ⟨167, by norm_num⟩ s)) = 1
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨168, by norm_num⟩) (Zcodes ⟨168, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans diag_168
    change formOfTerms (psiTerms ⟨168, by norm_num⟩) (fun s => matOfVec (Zcodes ⟨168, by norm_num⟩ s)) = 1
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨169, by norm_num⟩) (Zcodes ⟨169, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans diag_169
    change formOfTerms (psiTerms ⟨169, by norm_num⟩) (fun s => matOfVec (Zcodes ⟨169, by norm_num⟩ s)) = 1
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨170, by norm_num⟩) (Zcodes ⟨170, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans diag_170
    change formOfTerms (psiTerms ⟨170, by norm_num⟩) (fun s => matOfVec (Zcodes ⟨170, by norm_num⟩ s)) = 1
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨171, by norm_num⟩) (Zcodes ⟨171, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans diag_171
    change formOfTerms (psiTerms ⟨171, by norm_num⟩) (fun s => matOfVec (Zcodes ⟨171, by norm_num⟩ s)) = 1
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨172, by norm_num⟩) (Zcodes ⟨172, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans diag_172
    change formOfTerms (psiTerms ⟨172, by norm_num⟩) (fun s => matOfVec (Zcodes ⟨172, by norm_num⟩ s)) = 1
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨173, by norm_num⟩) (Zcodes ⟨173, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans diag_173
    change formOfTerms (psiTerms ⟨173, by norm_num⟩) (fun s => matOfVec (Zcodes ⟨173, by norm_num⟩ s)) = 1
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨174, by norm_num⟩) (Zcodes ⟨174, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans diag_174
    change formOfTerms (psiTerms ⟨174, by norm_num⟩) (fun s => matOfVec (Zcodes ⟨174, by norm_num⟩ s)) = 1
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨175, by norm_num⟩) (Zcodes ⟨175, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans diag_175
    change formOfTerms (psiTerms ⟨175, by norm_num⟩) (fun s => matOfVec (Zcodes ⟨175, by norm_num⟩ s)) = 1
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨176, by norm_num⟩) (Zcodes ⟨176, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans diag_176
    change formOfTerms (psiTerms ⟨176, by norm_num⟩) (fun s => matOfVec (Zcodes ⟨176, by norm_num⟩ s)) = 1
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨177, by norm_num⟩) (Zcodes ⟨177, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans diag_177
    change formOfTerms (psiTerms ⟨177, by norm_num⟩) (fun s => matOfVec (Zcodes ⟨177, by norm_num⟩ s)) = 1
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨178, by norm_num⟩) (Zcodes ⟨178, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans diag_178
    change formOfTerms (psiTerms ⟨178, by norm_num⟩) (fun s => matOfVec (Zcodes ⟨178, by norm_num⟩ s)) = 1
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨179, by norm_num⟩) (Zcodes ⟨179, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans diag_179
    change formOfTerms (psiTerms ⟨179, by norm_num⟩) (fun s => matOfVec (Zcodes ⟨179, by norm_num⟩ s)) = 1
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨180, by norm_num⟩) (Zcodes ⟨180, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans diag_180
    change formOfTerms (psiTerms ⟨180, by norm_num⟩) (fun s => matOfVec (Zcodes ⟨180, by norm_num⟩ s)) = 1
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨181, by norm_num⟩) (Zcodes ⟨181, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans diag_181
    change formOfTerms (psiTerms ⟨181, by norm_num⟩) (fun s => matOfVec (Zcodes ⟨181, by norm_num⟩ s)) = 1
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨182, by norm_num⟩) (Zcodes ⟨182, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans diag_182
    change formOfTerms (psiTerms ⟨182, by norm_num⟩) (fun s => matOfVec (Zcodes ⟨182, by norm_num⟩ s)) = 1
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨183, by norm_num⟩) (Zcodes ⟨183, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans diag_183
    change formOfTerms (psiTerms ⟨183, by norm_num⟩) (fun s => matOfVec (Zcodes ⟨183, by norm_num⟩ s)) = 1
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨184, by norm_num⟩) (Zcodes ⟨184, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans diag_184
    change formOfTerms (psiTerms ⟨184, by norm_num⟩) (fun s => matOfVec (Zcodes ⟨184, by norm_num⟩ s)) = 1
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨185, by norm_num⟩) (Zcodes ⟨185, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans diag_185
    change formOfTerms (psiTerms ⟨185, by norm_num⟩) (fun s => matOfVec (Zcodes ⟨185, by norm_num⟩ s)) = 1
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨186, by norm_num⟩) (Zcodes ⟨186, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans diag_186
    change formOfTerms (psiTerms ⟨186, by norm_num⟩) (fun s => matOfVec (Zcodes ⟨186, by norm_num⟩ s)) = 1
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨187, by norm_num⟩) (Zcodes ⟨187, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans diag_187
    change formOfTerms (psiTerms ⟨187, by norm_num⟩) (fun s => matOfVec (Zcodes ⟨187, by norm_num⟩ s)) = 1
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨188, by norm_num⟩) (Zcodes ⟨188, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans diag_188
    change formOfTerms (psiTerms ⟨188, by norm_num⟩) (fun s => matOfVec (Zcodes ⟨188, by norm_num⟩ s)) = 1
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨189, by norm_num⟩) (Zcodes ⟨189, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans diag_189
    change formOfTerms (psiTerms ⟨189, by norm_num⟩) (fun s => matOfVec (Zcodes ⟨189, by norm_num⟩ s)) = 1
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨190, by norm_num⟩) (Zcodes ⟨190, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans diag_190
    change formOfTerms (psiTerms ⟨190, by norm_num⟩) (fun s => matOfVec (Zcodes ⟨190, by norm_num⟩ s)) = 1
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨191, by norm_num⟩) (Zcodes ⟨191, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans diag_191
    change formOfTerms (psiTerms ⟨191, by norm_num⟩) (fun s => matOfVec (Zcodes ⟨191, by norm_num⟩ s)) = 1
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨192, by norm_num⟩) (Zcodes ⟨192, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans diag_192
    change formOfTerms (psiTerms ⟨192, by norm_num⟩) (fun s => matOfVec (Zcodes ⟨192, by norm_num⟩ s)) = 1
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨193, by norm_num⟩) (Zcodes ⟨193, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans diag_193
    change formOfTerms (psiTerms ⟨193, by norm_num⟩) (fun s => matOfVec (Zcodes ⟨193, by norm_num⟩ s)) = 1
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨194, by norm_num⟩) (Zcodes ⟨194, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans diag_194
    change formOfTerms (psiTerms ⟨194, by norm_num⟩) (fun s => matOfVec (Zcodes ⟨194, by norm_num⟩ s)) = 1
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨195, by norm_num⟩) (Zcodes ⟨195, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans diag_195
    change formOfTerms (psiTerms ⟨195, by norm_num⟩) (fun s => matOfVec (Zcodes ⟨195, by norm_num⟩ s)) = 1
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨196, by norm_num⟩) (Zcodes ⟨196, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans diag_196
    change formOfTerms (psiTerms ⟨196, by norm_num⟩) (fun s => matOfVec (Zcodes ⟨196, by norm_num⟩ s)) = 1
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨197, by norm_num⟩) (Zcodes ⟨197, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans diag_197
    change formOfTerms (psiTerms ⟨197, by norm_num⟩) (fun s => matOfVec (Zcodes ⟨197, by norm_num⟩ s)) = 1
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨198, by norm_num⟩) (Zcodes ⟨198, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans diag_198
    change formOfTerms (psiTerms ⟨198, by norm_num⟩) (fun s => matOfVec (Zcodes ⟨198, by norm_num⟩ s)) = 1
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨199, by norm_num⟩) (Zcodes ⟨199, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans diag_199
    change formOfTerms (psiTerms ⟨199, by norm_num⟩) (fun s => matOfVec (Zcodes ⟨199, by norm_num⟩ s)) = 1
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨200, by norm_num⟩) (Zcodes ⟨200, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans diag_200
    change formOfTerms (psiTerms ⟨200, by norm_num⟩) (fun s => matOfVec (Zcodes ⟨200, by norm_num⟩ s)) = 1
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨201, by norm_num⟩) (Zcodes ⟨201, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans diag_201
    change formOfTerms (psiTerms ⟨201, by norm_num⟩) (fun s => matOfVec (Zcodes ⟨201, by norm_num⟩ s)) = 1
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨202, by norm_num⟩) (Zcodes ⟨202, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans diag_202
    change formOfTerms (psiTerms ⟨202, by norm_num⟩) (fun s => matOfVec (Zcodes ⟨202, by norm_num⟩ s)) = 1
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨203, by norm_num⟩) (Zcodes ⟨203, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans diag_203
    change formOfTerms (psiTerms ⟨203, by norm_num⟩) (fun s => matOfVec (Zcodes ⟨203, by norm_num⟩ s)) = 1
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨204, by norm_num⟩) (Zcodes ⟨204, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans diag_204
    change formOfTerms (psiTerms ⟨204, by norm_num⟩) (fun s => matOfVec (Zcodes ⟨204, by norm_num⟩ s)) = 1
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨205, by norm_num⟩) (Zcodes ⟨205, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans diag_205
    change formOfTerms (psiTerms ⟨205, by norm_num⟩) (fun s => matOfVec (Zcodes ⟨205, by norm_num⟩ s)) = 1
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨206, by norm_num⟩) (Zcodes ⟨206, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans diag_206
    change formOfTerms (psiTerms ⟨206, by norm_num⟩) (fun s => matOfVec (Zcodes ⟨206, by norm_num⟩ s)) = 1
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨207, by norm_num⟩) (Zcodes ⟨207, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans diag_207
    change formOfTerms (psiTerms ⟨207, by norm_num⟩) (fun s => matOfVec (Zcodes ⟨207, by norm_num⟩ s)) = 1
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨208, by norm_num⟩) (Zcodes ⟨208, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans diag_208
    change formOfTerms (psiTerms ⟨208, by norm_num⟩) (fun s => matOfVec (Zcodes ⟨208, by norm_num⟩ s)) = 1
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨209, by norm_num⟩) (Zcodes ⟨209, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans diag_209
    change formOfTerms (psiTerms ⟨209, by norm_num⟩) (fun s => matOfVec (Zcodes ⟨209, by norm_num⟩ s)) = 1
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨210, by norm_num⟩) (Zcodes ⟨210, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans diag_210
    change formOfTerms (psiTerms ⟨210, by norm_num⟩) (fun s => matOfVec (Zcodes ⟨210, by norm_num⟩ s)) = 1
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨211, by norm_num⟩) (Zcodes ⟨211, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans diag_211
    change formOfTerms (psiTerms ⟨211, by norm_num⟩) (fun s => matOfVec (Zcodes ⟨211, by norm_num⟩ s)) = 1
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨212, by norm_num⟩) (Zcodes ⟨212, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans diag_212
    change formOfTerms (psiTerms ⟨212, by norm_num⟩) (fun s => matOfVec (Zcodes ⟨212, by norm_num⟩ s)) = 1
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨213, by norm_num⟩) (Zcodes ⟨213, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans diag_213
    change formOfTerms (psiTerms ⟨213, by norm_num⟩) (fun s => matOfVec (Zcodes ⟨213, by norm_num⟩ s)) = 1
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨214, by norm_num⟩) (Zcodes ⟨214, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans diag_214
    change formOfTerms (psiTerms ⟨214, by norm_num⟩) (fun s => matOfVec (Zcodes ⟨214, by norm_num⟩ s)) = 1
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨215, by norm_num⟩) (Zcodes ⟨215, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans diag_215
    change formOfTerms (psiTerms ⟨215, by norm_num⟩) (fun s => matOfVec (Zcodes ⟨215, by norm_num⟩ s)) = 1
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨216, by norm_num⟩) (Zcodes ⟨216, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans diag_216
    change formOfTerms (psiTerms ⟨216, by norm_num⟩) (fun s => matOfVec (Zcodes ⟨216, by norm_num⟩ s)) = 1
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨217, by norm_num⟩) (Zcodes ⟨217, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans diag_217
    change formOfTerms (psiTerms ⟨217, by norm_num⟩) (fun s => matOfVec (Zcodes ⟨217, by norm_num⟩ s)) = 1
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨218, by norm_num⟩) (Zcodes ⟨218, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans diag_218
    change formOfTerms (psiTerms ⟨218, by norm_num⟩) (fun s => matOfVec (Zcodes ⟨218, by norm_num⟩ s)) = 1
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨219, by norm_num⟩) (Zcodes ⟨219, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans diag_219
    change formOfTerms (psiTerms ⟨219, by norm_num⟩) (fun s => matOfVec (Zcodes ⟨219, by norm_num⟩ s)) = 1
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨220, by norm_num⟩) (Zcodes ⟨220, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans diag_220
    change formOfTerms (psiTerms ⟨220, by norm_num⟩) (fun s => matOfVec (Zcodes ⟨220, by norm_num⟩ s)) = 1
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨221, by norm_num⟩) (Zcodes ⟨221, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans diag_221
    change formOfTerms (psiTerms ⟨221, by norm_num⟩) (fun s => matOfVec (Zcodes ⟨221, by norm_num⟩ s)) = 1
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨222, by norm_num⟩) (Zcodes ⟨222, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans diag_222
    change formOfTerms (psiTerms ⟨222, by norm_num⟩) (fun s => matOfVec (Zcodes ⟨222, by norm_num⟩ s)) = 1
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨223, by norm_num⟩) (Zcodes ⟨223, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans diag_223
    change formOfTerms (psiTerms ⟨223, by norm_num⟩) (fun s => matOfVec (Zcodes ⟨223, by norm_num⟩ s)) = 1
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨224, by norm_num⟩) (Zcodes ⟨224, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans diag_224
    change formOfTerms (psiTerms ⟨224, by norm_num⟩) (fun s => matOfVec (Zcodes ⟨224, by norm_num⟩ s)) = 1
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨225, by norm_num⟩) (Zcodes ⟨225, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans diag_225
    change formOfTerms (psiTerms ⟨225, by norm_num⟩) (fun s => matOfVec (Zcodes ⟨225, by norm_num⟩ s)) = 1
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨226, by norm_num⟩) (Zcodes ⟨226, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans diag_226
    change formOfTerms (psiTerms ⟨226, by norm_num⟩) (fun s => matOfVec (Zcodes ⟨226, by norm_num⟩ s)) = 1
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨227, by norm_num⟩) (Zcodes ⟨227, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans diag_227
    change formOfTerms (psiTerms ⟨227, by norm_num⟩) (fun s => matOfVec (Zcodes ⟨227, by norm_num⟩ s)) = 1
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨228, by norm_num⟩) (Zcodes ⟨228, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans diag_228
    change formOfTerms (psiTerms ⟨228, by norm_num⟩) (fun s => matOfVec (Zcodes ⟨228, by norm_num⟩ s)) = 1
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨229, by norm_num⟩) (Zcodes ⟨229, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans diag_229
    change formOfTerms (psiTerms ⟨229, by norm_num⟩) (fun s => matOfVec (Zcodes ⟨229, by norm_num⟩ s)) = 1
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨230, by norm_num⟩) (Zcodes ⟨230, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans diag_230
    change formOfTerms (psiTerms ⟨230, by norm_num⟩) (fun s => matOfVec (Zcodes ⟨230, by norm_num⟩ s)) = 1
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨231, by norm_num⟩) (Zcodes ⟨231, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans diag_231
    change formOfTerms (psiTerms ⟨231, by norm_num⟩) (fun s => matOfVec (Zcodes ⟨231, by norm_num⟩ s)) = 1
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨232, by norm_num⟩) (Zcodes ⟨232, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans diag_232
    change formOfTerms (psiTerms ⟨232, by norm_num⟩) (fun s => matOfVec (Zcodes ⟨232, by norm_num⟩ s)) = 1
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨233, by norm_num⟩) (Zcodes ⟨233, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans diag_233
    change formOfTerms (psiTerms ⟨233, by norm_num⟩) (fun s => matOfVec (Zcodes ⟨233, by norm_num⟩ s)) = 1
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨234, by norm_num⟩) (Zcodes ⟨234, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans diag_234
    change formOfTerms (psiTerms ⟨234, by norm_num⟩) (fun s => matOfVec (Zcodes ⟨234, by norm_num⟩ s)) = 1
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨235, by norm_num⟩) (Zcodes ⟨235, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans diag_235
    change formOfTerms (psiTerms ⟨235, by norm_num⟩) (fun s => matOfVec (Zcodes ⟨235, by norm_num⟩ s)) = 1
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨236, by norm_num⟩) (Zcodes ⟨236, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans diag_236
    change formOfTerms (psiTerms ⟨236, by norm_num⟩) (fun s => matOfVec (Zcodes ⟨236, by norm_num⟩ s)) = 1
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨237, by norm_num⟩) (Zcodes ⟨237, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans diag_237
    change formOfTerms (psiTerms ⟨237, by norm_num⟩) (fun s => matOfVec (Zcodes ⟨237, by norm_num⟩ s)) = 1
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨238, by norm_num⟩) (Zcodes ⟨238, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans diag_238
    change formOfTerms (psiTerms ⟨238, by norm_num⟩) (fun s => matOfVec (Zcodes ⟨238, by norm_num⟩ s)) = 1
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨239, by norm_num⟩) (Zcodes ⟨239, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans diag_239
    change formOfTerms (psiTerms ⟨239, by norm_num⟩) (fun s => matOfVec (Zcodes ⟨239, by norm_num⟩ s)) = 1
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨240, by norm_num⟩) (Zcodes ⟨240, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans diag_240
    change formOfTerms (psiTerms ⟨240, by norm_num⟩) (fun s => matOfVec (Zcodes ⟨240, by norm_num⟩ s)) = 1
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨241, by norm_num⟩) (Zcodes ⟨241, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans diag_241
    change formOfTerms (psiTerms ⟨241, by norm_num⟩) (fun s => matOfVec (Zcodes ⟨241, by norm_num⟩ s)) = 1
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨242, by norm_num⟩) (Zcodes ⟨242, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans diag_242
    change formOfTerms (psiTerms ⟨242, by norm_num⟩) (fun s => matOfVec (Zcodes ⟨242, by norm_num⟩ s)) = 1
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨243, by norm_num⟩) (Zcodes ⟨243, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans diag_243
    change formOfTerms (psiTerms ⟨243, by norm_num⟩) (fun s => matOfVec (Zcodes ⟨243, by norm_num⟩ s)) = 1
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨244, by norm_num⟩) (Zcodes ⟨244, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans diag_244
    change formOfTerms (psiTerms ⟨244, by norm_num⟩) (fun s => matOfVec (Zcodes ⟨244, by norm_num⟩ s)) = 1
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨245, by norm_num⟩) (Zcodes ⟨245, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans diag_245
    change formOfTerms (psiTerms ⟨245, by norm_num⟩) (fun s => matOfVec (Zcodes ⟨245, by norm_num⟩ s)) = 1
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨246, by norm_num⟩) (Zcodes ⟨246, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans diag_246
    change formOfTerms (psiTerms ⟨246, by norm_num⟩) (fun s => matOfVec (Zcodes ⟨246, by norm_num⟩ s)) = 1
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨247, by norm_num⟩) (Zcodes ⟨247, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans diag_247
    change formOfTerms (psiTerms ⟨247, by norm_num⟩) (fun s => matOfVec (Zcodes ⟨247, by norm_num⟩ s)) = 1
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨248, by norm_num⟩) (Zcodes ⟨248, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans diag_248
    change formOfTerms (psiTerms ⟨248, by norm_num⟩) (fun s => matOfVec (Zcodes ⟨248, by norm_num⟩ s)) = 1
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨249, by norm_num⟩) (Zcodes ⟨249, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans diag_249
    change formOfTerms (psiTerms ⟨249, by norm_num⟩) (fun s => matOfVec (Zcodes ⟨249, by norm_num⟩ s)) = 1
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨250, by norm_num⟩) (Zcodes ⟨250, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans diag_250
    change formOfTerms (psiTerms ⟨250, by norm_num⟩) (fun s => matOfVec (Zcodes ⟨250, by norm_num⟩ s)) = 1
    rw [formOfTerms_apply_coded, hval]
    rfl
end Zpd.FzpdM2.ExamplesF3.FDense
