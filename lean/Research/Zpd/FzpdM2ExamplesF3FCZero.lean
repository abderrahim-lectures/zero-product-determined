import Research.Zpd.FzpdM2ExamplesF3FCData

/-!
# Zero certificates for fC

This module verifies the zero-tuple certificate identities.
-/

open scoped BigOperators
open Matrix
open Zpd Zpd.FzpdM2
open Zpd.FzpdM2.Squarefree4
open Zpd.FZPDM2.Bits4
open Module
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000
namespace Zpd.FzpdM2.ExamplesF3.FC
open Zpd.FzpdM2.ExamplesF3
local notation "F3" => ZMod 3
local notation "α" => fCcoeff (ZMod 3)

lemma zero_0 : evalVec αcode (Zcodes ⟨0, by norm_num⟩) = zeroVec := by rfl
lemma zero_1 : evalVec αcode (Zcodes ⟨1, by norm_num⟩) = zeroVec := by rfl
lemma zero_2 : evalVec αcode (Zcodes ⟨2, by norm_num⟩) = zeroVec := by rfl
lemma zero_3 : evalVec αcode (Zcodes ⟨3, by norm_num⟩) = zeroVec := by rfl
lemma zero_4 : evalVec αcode (Zcodes ⟨4, by norm_num⟩) = zeroVec := by rfl
lemma zero_5 : evalVec αcode (Zcodes ⟨5, by norm_num⟩) = zeroVec := by rfl
lemma zero_6 : evalVec αcode (Zcodes ⟨6, by norm_num⟩) = zeroVec := by rfl
lemma zero_7 : evalVec αcode (Zcodes ⟨7, by norm_num⟩) = zeroVec := by rfl
lemma zero_8 : evalVec αcode (Zcodes ⟨8, by norm_num⟩) = zeroVec := by rfl
lemma zero_9 : evalVec αcode (Zcodes ⟨9, by norm_num⟩) = zeroVec := by rfl
lemma zero_10 : evalVec αcode (Zcodes ⟨10, by norm_num⟩) = zeroVec := by rfl
lemma zero_11 : evalVec αcode (Zcodes ⟨11, by norm_num⟩) = zeroVec := by rfl
lemma zero_12 : evalVec αcode (Zcodes ⟨12, by norm_num⟩) = zeroVec := by rfl
lemma zero_13 : evalVec αcode (Zcodes ⟨13, by norm_num⟩) = zeroVec := by rfl
lemma zero_14 : evalVec αcode (Zcodes ⟨14, by norm_num⟩) = zeroVec := by rfl
lemma zero_15 : evalVec αcode (Zcodes ⟨15, by norm_num⟩) = zeroVec := by rfl
lemma zero_16 : evalVec αcode (Zcodes ⟨16, by norm_num⟩) = zeroVec := by rfl
lemma zero_17 : evalVec αcode (Zcodes ⟨17, by norm_num⟩) = zeroVec := by rfl
lemma zero_18 : evalVec αcode (Zcodes ⟨18, by norm_num⟩) = zeroVec := by rfl
lemma zero_19 : evalVec αcode (Zcodes ⟨19, by norm_num⟩) = zeroVec := by rfl
lemma zero_20 : evalVec αcode (Zcodes ⟨20, by norm_num⟩) = zeroVec := by rfl
lemma zero_21 : evalVec αcode (Zcodes ⟨21, by norm_num⟩) = zeroVec := by rfl
lemma zero_22 : evalVec αcode (Zcodes ⟨22, by norm_num⟩) = zeroVec := by rfl
lemma zero_23 : evalVec αcode (Zcodes ⟨23, by norm_num⟩) = zeroVec := by rfl
lemma zero_24 : evalVec αcode (Zcodes ⟨24, by norm_num⟩) = zeroVec := by rfl
lemma zero_25 : evalVec αcode (Zcodes ⟨25, by norm_num⟩) = zeroVec := by rfl
lemma zero_26 : evalVec αcode (Zcodes ⟨26, by norm_num⟩) = zeroVec := by rfl
lemma zero_27 : evalVec αcode (Zcodes ⟨27, by norm_num⟩) = zeroVec := by rfl
lemma zero_28 : evalVec αcode (Zcodes ⟨28, by norm_num⟩) = zeroVec := by rfl
lemma zero_29 : evalVec αcode (Zcodes ⟨29, by norm_num⟩) = zeroVec := by rfl
lemma zero_30 : evalVec αcode (Zcodes ⟨30, by norm_num⟩) = zeroVec := by rfl
lemma zero_31 : evalVec αcode (Zcodes ⟨31, by norm_num⟩) = zeroVec := by rfl
lemma zero_32 : evalVec αcode (Zcodes ⟨32, by norm_num⟩) = zeroVec := by rfl
lemma zero_33 : evalVec αcode (Zcodes ⟨33, by norm_num⟩) = zeroVec := by rfl
lemma zero_34 : evalVec αcode (Zcodes ⟨34, by norm_num⟩) = zeroVec := by rfl
lemma zero_35 : evalVec αcode (Zcodes ⟨35, by norm_num⟩) = zeroVec := by rfl
lemma zero_36 : evalVec αcode (Zcodes ⟨36, by norm_num⟩) = zeroVec := by rfl
lemma zero_37 : evalVec αcode (Zcodes ⟨37, by norm_num⟩) = zeroVec := by rfl
lemma zero_38 : evalVec αcode (Zcodes ⟨38, by norm_num⟩) = zeroVec := by rfl
lemma zero_39 : evalVec αcode (Zcodes ⟨39, by norm_num⟩) = zeroVec := by rfl
lemma zero_40 : evalVec αcode (Zcodes ⟨40, by norm_num⟩) = zeroVec := by rfl
lemma zero_41 : evalVec αcode (Zcodes ⟨41, by norm_num⟩) = zeroVec := by rfl
lemma zero_42 : evalVec αcode (Zcodes ⟨42, by norm_num⟩) = zeroVec := by rfl
lemma zero_43 : evalVec αcode (Zcodes ⟨43, by norm_num⟩) = zeroVec := by rfl
lemma zero_44 : evalVec αcode (Zcodes ⟨44, by norm_num⟩) = zeroVec := by rfl
lemma zero_45 : evalVec αcode (Zcodes ⟨45, by norm_num⟩) = zeroVec := by rfl
lemma zero_46 : evalVec αcode (Zcodes ⟨46, by norm_num⟩) = zeroVec := by rfl
lemma zero_47 : evalVec αcode (Zcodes ⟨47, by norm_num⟩) = zeroVec := by rfl
lemma zero_48 : evalVec αcode (Zcodes ⟨48, by norm_num⟩) = zeroVec := by rfl
lemma zero_49 : evalVec αcode (Zcodes ⟨49, by norm_num⟩) = zeroVec := by rfl
lemma zero_50 : evalVec αcode (Zcodes ⟨50, by norm_num⟩) = zeroVec := by rfl
lemma zero_51 : evalVec αcode (Zcodes ⟨51, by norm_num⟩) = zeroVec := by rfl
lemma zero_52 : evalVec αcode (Zcodes ⟨52, by norm_num⟩) = zeroVec := by rfl
lemma zero_53 : evalVec αcode (Zcodes ⟨53, by norm_num⟩) = zeroVec := by rfl
lemma zero_54 : evalVec αcode (Zcodes ⟨54, by norm_num⟩) = zeroVec := by rfl
lemma zero_55 : evalVec αcode (Zcodes ⟨55, by norm_num⟩) = zeroVec := by rfl
lemma zero_56 : evalVec αcode (Zcodes ⟨56, by norm_num⟩) = zeroVec := by rfl
lemma zero_57 : evalVec αcode (Zcodes ⟨57, by norm_num⟩) = zeroVec := by rfl
lemma zero_58 : evalVec αcode (Zcodes ⟨58, by norm_num⟩) = zeroVec := by rfl
lemma zero_59 : evalVec αcode (Zcodes ⟨59, by norm_num⟩) = zeroVec := by rfl
lemma zero_60 : evalVec αcode (Zcodes ⟨60, by norm_num⟩) = zeroVec := by rfl
lemma zero_61 : evalVec αcode (Zcodes ⟨61, by norm_num⟩) = zeroVec := by rfl
lemma zero_62 : evalVec αcode (Zcodes ⟨62, by norm_num⟩) = zeroVec := by rfl
lemma zero_63 : evalVec αcode (Zcodes ⟨63, by norm_num⟩) = zeroVec := by rfl
lemma zero_64 : evalVec αcode (Zcodes ⟨64, by norm_num⟩) = zeroVec := by rfl
lemma zero_65 : evalVec αcode (Zcodes ⟨65, by norm_num⟩) = zeroVec := by rfl
lemma zero_66 : evalVec αcode (Zcodes ⟨66, by norm_num⟩) = zeroVec := by rfl
lemma zero_67 : evalVec αcode (Zcodes ⟨67, by norm_num⟩) = zeroVec := by rfl
lemma zero_68 : evalVec αcode (Zcodes ⟨68, by norm_num⟩) = zeroVec := by rfl
lemma zero_69 : evalVec αcode (Zcodes ⟨69, by norm_num⟩) = zeroVec := by rfl
lemma zero_70 : evalVec αcode (Zcodes ⟨70, by norm_num⟩) = zeroVec := by rfl
lemma zero_71 : evalVec αcode (Zcodes ⟨71, by norm_num⟩) = zeroVec := by rfl
lemma zero_72 : evalVec αcode (Zcodes ⟨72, by norm_num⟩) = zeroVec := by rfl
lemma zero_73 : evalVec αcode (Zcodes ⟨73, by norm_num⟩) = zeroVec := by rfl
lemma zero_74 : evalVec αcode (Zcodes ⟨74, by norm_num⟩) = zeroVec := by rfl
lemma zero_75 : evalVec αcode (Zcodes ⟨75, by norm_num⟩) = zeroVec := by rfl
lemma zero_76 : evalVec αcode (Zcodes ⟨76, by norm_num⟩) = zeroVec := by rfl
lemma zero_77 : evalVec αcode (Zcodes ⟨77, by norm_num⟩) = zeroVec := by rfl
lemma zero_78 : evalVec αcode (Zcodes ⟨78, by norm_num⟩) = zeroVec := by rfl
lemma zero_79 : evalVec αcode (Zcodes ⟨79, by norm_num⟩) = zeroVec := by rfl
lemma zero_80 : evalVec αcode (Zcodes ⟨80, by norm_num⟩) = zeroVec := by rfl
lemma zero_81 : evalVec αcode (Zcodes ⟨81, by norm_num⟩) = zeroVec := by rfl
lemma zero_82 : evalVec αcode (Zcodes ⟨82, by norm_num⟩) = zeroVec := by rfl
lemma zero_83 : evalVec αcode (Zcodes ⟨83, by norm_num⟩) = zeroVec := by rfl
lemma zero_84 : evalVec αcode (Zcodes ⟨84, by norm_num⟩) = zeroVec := by rfl
lemma zero_85 : evalVec αcode (Zcodes ⟨85, by norm_num⟩) = zeroVec := by rfl
lemma zero_86 : evalVec αcode (Zcodes ⟨86, by norm_num⟩) = zeroVec := by rfl
lemma zero_87 : evalVec αcode (Zcodes ⟨87, by norm_num⟩) = zeroVec := by rfl
lemma zero_88 : evalVec αcode (Zcodes ⟨88, by norm_num⟩) = zeroVec := by rfl
lemma zero_89 : evalVec αcode (Zcodes ⟨89, by norm_num⟩) = zeroVec := by rfl
lemma zero_90 : evalVec αcode (Zcodes ⟨90, by norm_num⟩) = zeroVec := by rfl
lemma zero_91 : evalVec αcode (Zcodes ⟨91, by norm_num⟩) = zeroVec := by rfl
lemma zero_92 : evalVec αcode (Zcodes ⟨92, by norm_num⟩) = zeroVec := by rfl
lemma zero_93 : evalVec αcode (Zcodes ⟨93, by norm_num⟩) = zeroVec := by rfl
lemma zero_94 : evalVec αcode (Zcodes ⟨94, by norm_num⟩) = zeroVec := by rfl
lemma zero_95 : evalVec αcode (Zcodes ⟨95, by norm_num⟩) = zeroVec := by rfl
lemma zero_96 : evalVec αcode (Zcodes ⟨96, by norm_num⟩) = zeroVec := by rfl
lemma zero_97 : evalVec αcode (Zcodes ⟨97, by norm_num⟩) = zeroVec := by rfl
lemma zero_98 : evalVec αcode (Zcodes ⟨98, by norm_num⟩) = zeroVec := by rfl
lemma zero_99 : evalVec αcode (Zcodes ⟨99, by norm_num⟩) = zeroVec := by rfl
lemma zero_100 : evalVec αcode (Zcodes ⟨100, by norm_num⟩) = zeroVec := by rfl
lemma zero_101 : evalVec αcode (Zcodes ⟨101, by norm_num⟩) = zeroVec := by rfl
lemma zero_102 : evalVec αcode (Zcodes ⟨102, by norm_num⟩) = zeroVec := by rfl
lemma zero_103 : evalVec αcode (Zcodes ⟨103, by norm_num⟩) = zeroVec := by rfl
lemma zero_104 : evalVec αcode (Zcodes ⟨104, by norm_num⟩) = zeroVec := by rfl
lemma zero_105 : evalVec αcode (Zcodes ⟨105, by norm_num⟩) = zeroVec := by rfl
lemma zero_106 : evalVec αcode (Zcodes ⟨106, by norm_num⟩) = zeroVec := by rfl
lemma zero_107 : evalVec αcode (Zcodes ⟨107, by norm_num⟩) = zeroVec := by rfl
lemma zero_108 : evalVec αcode (Zcodes ⟨108, by norm_num⟩) = zeroVec := by rfl
lemma zero_109 : evalVec αcode (Zcodes ⟨109, by norm_num⟩) = zeroVec := by rfl
lemma zero_110 : evalVec αcode (Zcodes ⟨110, by norm_num⟩) = zeroVec := by rfl
lemma zero_111 : evalVec αcode (Zcodes ⟨111, by norm_num⟩) = zeroVec := by rfl
lemma zero_112 : evalVec αcode (Zcodes ⟨112, by norm_num⟩) = zeroVec := by rfl
lemma zero_113 : evalVec αcode (Zcodes ⟨113, by norm_num⟩) = zeroVec := by rfl
lemma zero_114 : evalVec αcode (Zcodes ⟨114, by norm_num⟩) = zeroVec := by rfl
lemma zero_115 : evalVec αcode (Zcodes ⟨115, by norm_num⟩) = zeroVec := by rfl
lemma zero_116 : evalVec αcode (Zcodes ⟨116, by norm_num⟩) = zeroVec := by rfl
lemma zero_117 : evalVec αcode (Zcodes ⟨117, by norm_num⟩) = zeroVec := by rfl
lemma zero_118 : evalVec αcode (Zcodes ⟨118, by norm_num⟩) = zeroVec := by rfl
lemma zero_119 : evalVec αcode (Zcodes ⟨119, by norm_num⟩) = zeroVec := by rfl
lemma zero_120 : evalVec αcode (Zcodes ⟨120, by norm_num⟩) = zeroVec := by rfl
lemma zero_121 : evalVec αcode (Zcodes ⟨121, by norm_num⟩) = zeroVec := by rfl
lemma zero_122 : evalVec αcode (Zcodes ⟨122, by norm_num⟩) = zeroVec := by rfl
lemma zero_123 : evalVec αcode (Zcodes ⟨123, by norm_num⟩) = zeroVec := by rfl
lemma zero_124 : evalVec αcode (Zcodes ⟨124, by norm_num⟩) = zeroVec := by rfl
lemma zero_125 : evalVec αcode (Zcodes ⟨125, by norm_num⟩) = zeroVec := by rfl
lemma zero_126 : evalVec αcode (Zcodes ⟨126, by norm_num⟩) = zeroVec := by rfl
lemma zero_127 : evalVec αcode (Zcodes ⟨127, by norm_num⟩) = zeroVec := by rfl
lemma zero_128 : evalVec αcode (Zcodes ⟨128, by norm_num⟩) = zeroVec := by rfl
lemma zero_129 : evalVec αcode (Zcodes ⟨129, by norm_num⟩) = zeroVec := by rfl
lemma zero_130 : evalVec αcode (Zcodes ⟨130, by norm_num⟩) = zeroVec := by rfl
lemma zero_131 : evalVec αcode (Zcodes ⟨131, by norm_num⟩) = zeroVec := by rfl
lemma zero_132 : evalVec αcode (Zcodes ⟨132, by norm_num⟩) = zeroVec := by rfl
lemma zero_133 : evalVec αcode (Zcodes ⟨133, by norm_num⟩) = zeroVec := by rfl
lemma zero_134 : evalVec αcode (Zcodes ⟨134, by norm_num⟩) = zeroVec := by rfl
lemma zero_135 : evalVec αcode (Zcodes ⟨135, by norm_num⟩) = zeroVec := by rfl
lemma zero_136 : evalVec αcode (Zcodes ⟨136, by norm_num⟩) = zeroVec := by rfl
lemma zero_137 : evalVec αcode (Zcodes ⟨137, by norm_num⟩) = zeroVec := by rfl
lemma zero_138 : evalVec αcode (Zcodes ⟨138, by norm_num⟩) = zeroVec := by rfl
lemma zero_139 : evalVec αcode (Zcodes ⟨139, by norm_num⟩) = zeroVec := by rfl
lemma zero_140 : evalVec αcode (Zcodes ⟨140, by norm_num⟩) = zeroVec := by rfl
lemma zero_141 : evalVec αcode (Zcodes ⟨141, by norm_num⟩) = zeroVec := by rfl
lemma zero_142 : evalVec αcode (Zcodes ⟨142, by norm_num⟩) = zeroVec := by rfl
lemma zero_143 : evalVec αcode (Zcodes ⟨143, by norm_num⟩) = zeroVec := by rfl
lemma zero_144 : evalVec αcode (Zcodes ⟨144, by norm_num⟩) = zeroVec := by rfl
lemma zero_145 : evalVec αcode (Zcodes ⟨145, by norm_num⟩) = zeroVec := by rfl
lemma zero_146 : evalVec αcode (Zcodes ⟨146, by norm_num⟩) = zeroVec := by rfl
lemma zero_147 : evalVec αcode (Zcodes ⟨147, by norm_num⟩) = zeroVec := by rfl
lemma zero_148 : evalVec αcode (Zcodes ⟨148, by norm_num⟩) = zeroVec := by rfl
lemma zero_149 : evalVec αcode (Zcodes ⟨149, by norm_num⟩) = zeroVec := by rfl
lemma zero_150 : evalVec αcode (Zcodes ⟨150, by norm_num⟩) = zeroVec := by rfl
lemma zero_151 : evalVec αcode (Zcodes ⟨151, by norm_num⟩) = zeroVec := by rfl
lemma zero_152 : evalVec αcode (Zcodes ⟨152, by norm_num⟩) = zeroVec := by rfl
lemma zero_153 : evalVec αcode (Zcodes ⟨153, by norm_num⟩) = zeroVec := by rfl
lemma zero_154 : evalVec αcode (Zcodes ⟨154, by norm_num⟩) = zeroVec := by rfl
lemma zero_155 : evalVec αcode (Zcodes ⟨155, by norm_num⟩) = zeroVec := by rfl
lemma zero_156 : evalVec αcode (Zcodes ⟨156, by norm_num⟩) = zeroVec := by rfl
lemma zero_157 : evalVec αcode (Zcodes ⟨157, by norm_num⟩) = zeroVec := by rfl
lemma zero_158 : evalVec αcode (Zcodes ⟨158, by norm_num⟩) = zeroVec := by rfl
lemma zero_159 : evalVec αcode (Zcodes ⟨159, by norm_num⟩) = zeroVec := by rfl
lemma zero_160 : evalVec αcode (Zcodes ⟨160, by norm_num⟩) = zeroVec := by rfl
lemma zero_161 : evalVec αcode (Zcodes ⟨161, by norm_num⟩) = zeroVec := by rfl
lemma zero_162 : evalVec αcode (Zcodes ⟨162, by norm_num⟩) = zeroVec := by rfl
lemma zero_163 : evalVec αcode (Zcodes ⟨163, by norm_num⟩) = zeroVec := by rfl
lemma zero_164 : evalVec αcode (Zcodes ⟨164, by norm_num⟩) = zeroVec := by rfl
lemma zero_165 : evalVec αcode (Zcodes ⟨165, by norm_num⟩) = zeroVec := by rfl
lemma zero_166 : evalVec αcode (Zcodes ⟨166, by norm_num⟩) = zeroVec := by rfl
lemma zero_167 : evalVec αcode (Zcodes ⟨167, by norm_num⟩) = zeroVec := by rfl
lemma zero_168 : evalVec αcode (Zcodes ⟨168, by norm_num⟩) = zeroVec := by rfl
lemma zero_169 : evalVec αcode (Zcodes ⟨169, by norm_num⟩) = zeroVec := by rfl
lemma zero_170 : evalVec αcode (Zcodes ⟨170, by norm_num⟩) = zeroVec := by rfl
lemma zero_171 : evalVec αcode (Zcodes ⟨171, by norm_num⟩) = zeroVec := by rfl
lemma zero_172 : evalVec αcode (Zcodes ⟨172, by norm_num⟩) = zeroVec := by rfl
lemma zero_173 : evalVec αcode (Zcodes ⟨173, by norm_num⟩) = zeroVec := by rfl
lemma zero_174 : evalVec αcode (Zcodes ⟨174, by norm_num⟩) = zeroVec := by rfl
lemma zero_175 : evalVec αcode (Zcodes ⟨175, by norm_num⟩) = zeroVec := by rfl
lemma zero_176 : evalVec αcode (Zcodes ⟨176, by norm_num⟩) = zeroVec := by rfl
lemma zero_177 : evalVec αcode (Zcodes ⟨177, by norm_num⟩) = zeroVec := by rfl
lemma zero_178 : evalVec αcode (Zcodes ⟨178, by norm_num⟩) = zeroVec := by rfl
lemma zero_179 : evalVec αcode (Zcodes ⟨179, by norm_num⟩) = zeroVec := by rfl
lemma zero_180 : evalVec αcode (Zcodes ⟨180, by norm_num⟩) = zeroVec := by rfl
lemma zero_181 : evalVec αcode (Zcodes ⟨181, by norm_num⟩) = zeroVec := by rfl
lemma zero_182 : evalVec αcode (Zcodes ⟨182, by norm_num⟩) = zeroVec := by rfl
lemma zero_183 : evalVec αcode (Zcodes ⟨183, by norm_num⟩) = zeroVec := by rfl
lemma zero_184 : evalVec αcode (Zcodes ⟨184, by norm_num⟩) = zeroVec := by rfl
lemma zero_185 : evalVec αcode (Zcodes ⟨185, by norm_num⟩) = zeroVec := by rfl
lemma zero_186 : evalVec αcode (Zcodes ⟨186, by norm_num⟩) = zeroVec := by rfl
lemma zero_187 : evalVec αcode (Zcodes ⟨187, by norm_num⟩) = zeroVec := by rfl
lemma zero_188 : evalVec αcode (Zcodes ⟨188, by norm_num⟩) = zeroVec := by rfl
lemma zero_189 : evalVec αcode (Zcodes ⟨189, by norm_num⟩) = zeroVec := by rfl
lemma zero_190 : evalVec αcode (Zcodes ⟨190, by norm_num⟩) = zeroVec := by rfl
lemma zero_191 : evalVec αcode (Zcodes ⟨191, by norm_num⟩) = zeroVec := by rfl
lemma zero_192 : evalVec αcode (Zcodes ⟨192, by norm_num⟩) = zeroVec := by rfl
lemma zero_193 : evalVec αcode (Zcodes ⟨193, by norm_num⟩) = zeroVec := by rfl
lemma zero_194 : evalVec αcode (Zcodes ⟨194, by norm_num⟩) = zeroVec := by rfl
lemma zero_195 : evalVec αcode (Zcodes ⟨195, by norm_num⟩) = zeroVec := by rfl
lemma zero_196 : evalVec αcode (Zcodes ⟨196, by norm_num⟩) = zeroVec := by rfl
lemma zero_197 : evalVec αcode (Zcodes ⟨197, by norm_num⟩) = zeroVec := by rfl
lemma zero_198 : evalVec αcode (Zcodes ⟨198, by norm_num⟩) = zeroVec := by rfl
lemma zero_199 : evalVec αcode (Zcodes ⟨199, by norm_num⟩) = zeroVec := by rfl
lemma zero_200 : evalVec αcode (Zcodes ⟨200, by norm_num⟩) = zeroVec := by rfl
lemma zero_201 : evalVec αcode (Zcodes ⟨201, by norm_num⟩) = zeroVec := by rfl
lemma zero_202 : evalVec αcode (Zcodes ⟨202, by norm_num⟩) = zeroVec := by rfl
lemma zero_203 : evalVec αcode (Zcodes ⟨203, by norm_num⟩) = zeroVec := by rfl
lemma zero_204 : evalVec αcode (Zcodes ⟨204, by norm_num⟩) = zeroVec := by rfl
lemma zero_205 : evalVec αcode (Zcodes ⟨205, by norm_num⟩) = zeroVec := by rfl
lemma zero_206 : evalVec αcode (Zcodes ⟨206, by norm_num⟩) = zeroVec := by rfl
lemma zero_207 : evalVec αcode (Zcodes ⟨207, by norm_num⟩) = zeroVec := by rfl
lemma zero_208 : evalVec αcode (Zcodes ⟨208, by norm_num⟩) = zeroVec := by rfl
lemma zero_209 : evalVec αcode (Zcodes ⟨209, by norm_num⟩) = zeroVec := by rfl
lemma zero_210 : evalVec αcode (Zcodes ⟨210, by norm_num⟩) = zeroVec := by rfl
lemma zero_211 : evalVec αcode (Zcodes ⟨211, by norm_num⟩) = zeroVec := by rfl
lemma zero_212 : evalVec αcode (Zcodes ⟨212, by norm_num⟩) = zeroVec := by rfl
lemma zero_213 : evalVec αcode (Zcodes ⟨213, by norm_num⟩) = zeroVec := by rfl
lemma zero_214 : evalVec αcode (Zcodes ⟨214, by norm_num⟩) = zeroVec := by rfl
lemma zero_215 : evalVec αcode (Zcodes ⟨215, by norm_num⟩) = zeroVec := by rfl
lemma zero_216 : evalVec αcode (Zcodes ⟨216, by norm_num⟩) = zeroVec := by rfl
lemma zero_217 : evalVec αcode (Zcodes ⟨217, by norm_num⟩) = zeroVec := by rfl
lemma zero_218 : evalVec αcode (Zcodes ⟨218, by norm_num⟩) = zeroVec := by rfl
lemma zero_219 : evalVec αcode (Zcodes ⟨219, by norm_num⟩) = zeroVec := by rfl
lemma zero_220 : evalVec αcode (Zcodes ⟨220, by norm_num⟩) = zeroVec := by rfl
lemma zero_221 : evalVec αcode (Zcodes ⟨221, by norm_num⟩) = zeroVec := by rfl
lemma zero_222 : evalVec αcode (Zcodes ⟨222, by norm_num⟩) = zeroVec := by rfl
lemma zero_223 : evalVec αcode (Zcodes ⟨223, by norm_num⟩) = zeroVec := by rfl
lemma zero_224 : evalVec αcode (Zcodes ⟨224, by norm_num⟩) = zeroVec := by rfl
lemma zero_225 : evalVec αcode (Zcodes ⟨225, by norm_num⟩) = zeroVec := by rfl
lemma zero_226 : evalVec αcode (Zcodes ⟨226, by norm_num⟩) = zeroVec := by rfl
lemma zero_227 : evalVec αcode (Zcodes ⟨227, by norm_num⟩) = zeroVec := by rfl
lemma zero_228 : evalVec αcode (Zcodes ⟨228, by norm_num⟩) = zeroVec := by rfl
lemma zero_229 : evalVec αcode (Zcodes ⟨229, by norm_num⟩) = zeroVec := by rfl
lemma zero_230 : evalVec αcode (Zcodes ⟨230, by norm_num⟩) = zeroVec := by rfl
lemma zero_231 : evalVec αcode (Zcodes ⟨231, by norm_num⟩) = zeroVec := by rfl
lemma zero_232 : evalVec αcode (Zcodes ⟨232, by norm_num⟩) = zeroVec := by rfl
lemma zero_233 : evalVec αcode (Zcodes ⟨233, by norm_num⟩) = zeroVec := by rfl
lemma zero_234 : evalVec αcode (Zcodes ⟨234, by norm_num⟩) = zeroVec := by rfl
lemma zero_235 : evalVec αcode (Zcodes ⟨235, by norm_num⟩) = zeroVec := by rfl
lemma zero_236 : evalVec αcode (Zcodes ⟨236, by norm_num⟩) = zeroVec := by rfl
lemma zero_237 : evalVec αcode (Zcodes ⟨237, by norm_num⟩) = zeroVec := by rfl
lemma zero_238 : evalVec αcode (Zcodes ⟨238, by norm_num⟩) = zeroVec := by rfl
lemma zero_239 : evalVec αcode (Zcodes ⟨239, by norm_num⟩) = zeroVec := by rfl
lemma zero_240 : evalVec αcode (Zcodes ⟨240, by norm_num⟩) = zeroVec := by rfl
lemma zero_241 : evalVec αcode (Zcodes ⟨241, by norm_num⟩) = zeroVec := by rfl
lemma zero_242 : evalVec αcode (Zcodes ⟨242, by norm_num⟩) = zeroVec := by rfl
lemma zero_243 : evalVec αcode (Zcodes ⟨243, by norm_num⟩) = zeroVec := by rfl
lemma zero_244 : evalVec αcode (Zcodes ⟨244, by norm_num⟩) = zeroVec := by rfl
lemma zero_245 : evalVec αcode (Zcodes ⟨245, by norm_num⟩) = zeroVec := by rfl
lemma zero_246 : evalVec αcode (Zcodes ⟨246, by norm_num⟩) = zeroVec := by rfl
lemma zero_247 : evalVec αcode (Zcodes ⟨247, by norm_num⟩) = zeroVec := by rfl
lemma zero_248 : evalVec αcode (Zcodes ⟨248, by norm_num⟩) = zeroVec := by rfl
lemma zero_249 : evalVec αcode (Zcodes ⟨249, by norm_num⟩) = zeroVec := by rfl
lemma zero_250 : evalVec αcode (Zcodes ⟨250, by norm_num⟩) = zeroVec := by rfl
lemma evalVec_Z_zero (i : Fin N) : evalVec αcode (Zcodes i) = zeroVec := by
  change Fin 251 at i
  fin_cases i
  · exact zero_0
  · exact zero_1
  · exact zero_2
  · exact zero_3
  · exact zero_4
  · exact zero_5
  · exact zero_6
  · exact zero_7
  · exact zero_8
  · exact zero_9
  · exact zero_10
  · exact zero_11
  · exact zero_12
  · exact zero_13
  · exact zero_14
  · exact zero_15
  · exact zero_16
  · exact zero_17
  · exact zero_18
  · exact zero_19
  · exact zero_20
  · exact zero_21
  · exact zero_22
  · exact zero_23
  · exact zero_24
  · exact zero_25
  · exact zero_26
  · exact zero_27
  · exact zero_28
  · exact zero_29
  · exact zero_30
  · exact zero_31
  · exact zero_32
  · exact zero_33
  · exact zero_34
  · exact zero_35
  · exact zero_36
  · exact zero_37
  · exact zero_38
  · exact zero_39
  · exact zero_40
  · exact zero_41
  · exact zero_42
  · exact zero_43
  · exact zero_44
  · exact zero_45
  · exact zero_46
  · exact zero_47
  · exact zero_48
  · exact zero_49
  · exact zero_50
  · exact zero_51
  · exact zero_52
  · exact zero_53
  · exact zero_54
  · exact zero_55
  · exact zero_56
  · exact zero_57
  · exact zero_58
  · exact zero_59
  · exact zero_60
  · exact zero_61
  · exact zero_62
  · exact zero_63
  · exact zero_64
  · exact zero_65
  · exact zero_66
  · exact zero_67
  · exact zero_68
  · exact zero_69
  · exact zero_70
  · exact zero_71
  · exact zero_72
  · exact zero_73
  · exact zero_74
  · exact zero_75
  · exact zero_76
  · exact zero_77
  · exact zero_78
  · exact zero_79
  · exact zero_80
  · exact zero_81
  · exact zero_82
  · exact zero_83
  · exact zero_84
  · exact zero_85
  · exact zero_86
  · exact zero_87
  · exact zero_88
  · exact zero_89
  · exact zero_90
  · exact zero_91
  · exact zero_92
  · exact zero_93
  · exact zero_94
  · exact zero_95
  · exact zero_96
  · exact zero_97
  · exact zero_98
  · exact zero_99
  · exact zero_100
  · exact zero_101
  · exact zero_102
  · exact zero_103
  · exact zero_104
  · exact zero_105
  · exact zero_106
  · exact zero_107
  · exact zero_108
  · exact zero_109
  · exact zero_110
  · exact zero_111
  · exact zero_112
  · exact zero_113
  · exact zero_114
  · exact zero_115
  · exact zero_116
  · exact zero_117
  · exact zero_118
  · exact zero_119
  · exact zero_120
  · exact zero_121
  · exact zero_122
  · exact zero_123
  · exact zero_124
  · exact zero_125
  · exact zero_126
  · exact zero_127
  · exact zero_128
  · exact zero_129
  · exact zero_130
  · exact zero_131
  · exact zero_132
  · exact zero_133
  · exact zero_134
  · exact zero_135
  · exact zero_136
  · exact zero_137
  · exact zero_138
  · exact zero_139
  · exact zero_140
  · exact zero_141
  · exact zero_142
  · exact zero_143
  · exact zero_144
  · exact zero_145
  · exact zero_146
  · exact zero_147
  · exact zero_148
  · exact zero_149
  · exact zero_150
  · exact zero_151
  · exact zero_152
  · exact zero_153
  · exact zero_154
  · exact zero_155
  · exact zero_156
  · exact zero_157
  · exact zero_158
  · exact zero_159
  · exact zero_160
  · exact zero_161
  · exact zero_162
  · exact zero_163
  · exact zero_164
  · exact zero_165
  · exact zero_166
  · exact zero_167
  · exact zero_168
  · exact zero_169
  · exact zero_170
  · exact zero_171
  · exact zero_172
  · exact zero_173
  · exact zero_174
  · exact zero_175
  · exact zero_176
  · exact zero_177
  · exact zero_178
  · exact zero_179
  · exact zero_180
  · exact zero_181
  · exact zero_182
  · exact zero_183
  · exact zero_184
  · exact zero_185
  · exact zero_186
  · exact zero_187
  · exact zero_188
  · exact zero_189
  · exact zero_190
  · exact zero_191
  · exact zero_192
  · exact zero_193
  · exact zero_194
  · exact zero_195
  · exact zero_196
  · exact zero_197
  · exact zero_198
  · exact zero_199
  · exact zero_200
  · exact zero_201
  · exact zero_202
  · exact zero_203
  · exact zero_204
  · exact zero_205
  · exact zero_206
  · exact zero_207
  · exact zero_208
  · exact zero_209
  · exact zero_210
  · exact zero_211
  · exact zero_212
  · exact zero_213
  · exact zero_214
  · exact zero_215
  · exact zero_216
  · exact zero_217
  · exact zero_218
  · exact zero_219
  · exact zero_220
  · exact zero_221
  · exact zero_222
  · exact zero_223
  · exact zero_224
  · exact zero_225
  · exact zero_226
  · exact zero_227
  · exact zero_228
  · exact zero_229
  · exact zero_230
  · exact zero_231
  · exact zero_232
  · exact zero_233
  · exact zero_234
  · exact zero_235
  · exact zero_236
  · exact zero_237
  · exact zero_238
  · exact zero_239
  · exact zero_240
  · exact zero_241
  · exact zero_242
  · exact zero_243
  · exact zero_244
  · exact zero_245
  · exact zero_246
  · exact zero_247
  · exact zero_248
  · exact zero_249
  · exact zero_250
lemma evalMap_Z_zero (i : Fin N) : evalMap (coeffP4 α) (Ztuple i) = 0 := by
  rw [evalMap_coeffP4_apply]
  have h := matOfVec_evalVec αcode αcode_spec (Zcodes i)
  rw [evalVec_Z_zero, matOfVec_zero] at h
  exact h.symm

end Zpd.FzpdM2.ExamplesF3.FC
