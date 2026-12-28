import M11FS3LowerBlock00
import M11FS3LowerBlock01
import M11FS3LowerBlock02
import M11FS3LowerBlock03
import M11FS3LowerBlock04
import M11FS3LowerBlock05
import M11FS3LowerBlock06
import M11FS3LowerBlock07
import M11FS3LowerBlock08
import M11FS3LowerBlock09
import M11FS3LowerBlock10
import M11FS3LowerBlock11
import M11FS3LowerBlock12
import M11FS3LowerBlock13
import M11FS3LowerBlock14
import M11FS3LowerBlock15
import M11FS3LowerBlock16
import M11FS3LowerBlock17
import M11FS3LowerBlock18
import M11FS3LowerBlock19
import M11FS3LowerBlock20
import M11FS3LowerBlock21
import M11FS3LowerBlock22
import M11FS3LowerBlock23
import M11FS3LowerBlock24
import M11FS3LowerBlock25
import M11FS3LowerBlock26
import M11FS3LowerBlock27
import M11FS3LowerBlock28
import M11FS3LowerBlock29
import M11FS3LowerBlock30
import M11FS3LowerBlock31

import M11FS3Data
import M11FS3FastData

open scoped BigOperators
open Matrix
open Zpd Zpd.FzpdM2
open Zpd.FzpdM2.Squarefree4
open Zpd.FZPDM2.Bits4
open Module
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
namespace Zpd.FzpdM2.ExamplesF3.FS3.Lower
open Zpd.FzpdM2.ExamplesF3
open Zpd.FzpdM2.ExamplesF3.FS3
local notation "F3" => ZMod 3
local notation "α" => fs3coeff (ZMod 3)

/-- The selected coded tuples are zeros, extracted from the block certificates. -/
lemma evalVec_Z_zero (i : Fin 251) : evalVec αcode (Zcodes i) = zeroVec := by
  fin_cases i
  · exact zeroRow_0
  · exact zeroRow_1
  · exact zeroRow_2
  · exact zeroRow_3
  · exact zeroRow_4
  · exact zeroRow_5
  · exact zeroRow_6
  · exact zeroRow_7
  · exact zeroRow_8
  · exact zeroRow_9
  · exact zeroRow_10
  · exact zeroRow_11
  · exact zeroRow_12
  · exact zeroRow_13
  · exact zeroRow_14
  · exact zeroRow_15
  · exact zeroRow_16
  · exact zeroRow_17
  · exact zeroRow_18
  · exact zeroRow_19
  · exact zeroRow_20
  · exact zeroRow_21
  · exact zeroRow_22
  · exact zeroRow_23
  · exact zeroRow_24
  · exact zeroRow_25
  · exact zeroRow_26
  · exact zeroRow_27
  · exact zeroRow_28
  · exact zeroRow_29
  · exact zeroRow_30
  · exact zeroRow_31
  · exact zeroRow_32
  · exact zeroRow_33
  · exact zeroRow_34
  · exact zeroRow_35
  · exact zeroRow_36
  · exact zeroRow_37
  · exact zeroRow_38
  · exact zeroRow_39
  · exact zeroRow_40
  · exact zeroRow_41
  · exact zeroRow_42
  · exact zeroRow_43
  · exact zeroRow_44
  · exact zeroRow_45
  · exact zeroRow_46
  · exact zeroRow_47
  · exact zeroRow_48
  · exact zeroRow_49
  · exact zeroRow_50
  · exact zeroRow_51
  · exact zeroRow_52
  · exact zeroRow_53
  · exact zeroRow_54
  · exact zeroRow_55
  · exact zeroRow_56
  · exact zeroRow_57
  · exact zeroRow_58
  · exact zeroRow_59
  · exact zeroRow_60
  · exact zeroRow_61
  · exact zeroRow_62
  · exact zeroRow_63
  · exact zeroRow_64
  · exact zeroRow_65
  · exact zeroRow_66
  · exact zeroRow_67
  · exact zeroRow_68
  · exact zeroRow_69
  · exact zeroRow_70
  · exact zeroRow_71
  · exact zeroRow_72
  · exact zeroRow_73
  · exact zeroRow_74
  · exact zeroRow_75
  · exact zeroRow_76
  · exact zeroRow_77
  · exact zeroRow_78
  · exact zeroRow_79
  · exact zeroRow_80
  · exact zeroRow_81
  · exact zeroRow_82
  · exact zeroRow_83
  · exact zeroRow_84
  · exact zeroRow_85
  · exact zeroRow_86
  · exact zeroRow_87
  · exact zeroRow_88
  · exact zeroRow_89
  · exact zeroRow_90
  · exact zeroRow_91
  · exact zeroRow_92
  · exact zeroRow_93
  · exact zeroRow_94
  · exact zeroRow_95
  · exact zeroRow_96
  · exact zeroRow_97
  · exact zeroRow_98
  · exact zeroRow_99
  · exact zeroRow_100
  · exact zeroRow_101
  · exact zeroRow_102
  · exact zeroRow_103
  · exact zeroRow_104
  · exact zeroRow_105
  · exact zeroRow_106
  · exact zeroRow_107
  · exact zeroRow_108
  · exact zeroRow_109
  · exact zeroRow_110
  · exact zeroRow_111
  · exact zeroRow_112
  · exact zeroRow_113
  · exact zeroRow_114
  · exact zeroRow_115
  · exact zeroRow_116
  · exact zeroRow_117
  · exact zeroRow_118
  · exact zeroRow_119
  · exact zeroRow_120
  · exact zeroRow_121
  · exact zeroRow_122
  · exact zeroRow_123
  · exact zeroRow_124
  · exact zeroRow_125
  · exact zeroRow_126
  · exact zeroRow_127
  · exact zeroRow_128
  · exact zeroRow_129
  · exact zeroRow_130
  · exact zeroRow_131
  · exact zeroRow_132
  · exact zeroRow_133
  · exact zeroRow_134
  · exact zeroRow_135
  · exact zeroRow_136
  · exact zeroRow_137
  · exact zeroRow_138
  · exact zeroRow_139
  · exact zeroRow_140
  · exact zeroRow_141
  · exact zeroRow_142
  · exact zeroRow_143
  · exact zeroRow_144
  · exact zeroRow_145
  · exact zeroRow_146
  · exact zeroRow_147
  · exact zeroRow_148
  · exact zeroRow_149
  · exact zeroRow_150
  · exact zeroRow_151
  · exact zeroRow_152
  · exact zeroRow_153
  · exact zeroRow_154
  · exact zeroRow_155
  · exact zeroRow_156
  · exact zeroRow_157
  · exact zeroRow_158
  · exact zeroRow_159
  · exact zeroRow_160
  · exact zeroRow_161
  · exact zeroRow_162
  · exact zeroRow_163
  · exact zeroRow_164
  · exact zeroRow_165
  · exact zeroRow_166
  · exact zeroRow_167
  · exact zeroRow_168
  · exact zeroRow_169
  · exact zeroRow_170
  · exact zeroRow_171
  · exact zeroRow_172
  · exact zeroRow_173
  · exact zeroRow_174
  · exact zeroRow_175
  · exact zeroRow_176
  · exact zeroRow_177
  · exact zeroRow_178
  · exact zeroRow_179
  · exact zeroRow_180
  · exact zeroRow_181
  · exact zeroRow_182
  · exact zeroRow_183
  · exact zeroRow_184
  · exact zeroRow_185
  · exact zeroRow_186
  · exact zeroRow_187
  · exact zeroRow_188
  · exact zeroRow_189
  · exact zeroRow_190
  · exact zeroRow_191
  · exact zeroRow_192
  · exact zeroRow_193
  · exact zeroRow_194
  · exact zeroRow_195
  · exact zeroRow_196
  · exact zeroRow_197
  · exact zeroRow_198
  · exact zeroRow_199
  · exact zeroRow_200
  · exact zeroRow_201
  · exact zeroRow_202
  · exact zeroRow_203
  · exact zeroRow_204
  · exact zeroRow_205
  · exact zeroRow_206
  · exact zeroRow_207
  · exact zeroRow_208
  · exact zeroRow_209
  · exact zeroRow_210
  · exact zeroRow_211
  · exact zeroRow_212
  · exact zeroRow_213
  · exact zeroRow_214
  · exact zeroRow_215
  · exact zeroRow_216
  · exact zeroRow_217
  · exact zeroRow_218
  · exact zeroRow_219
  · exact zeroRow_220
  · exact zeroRow_221
  · exact zeroRow_222
  · exact zeroRow_223
  · exact zeroRow_224
  · exact zeroRow_225
  · exact zeroRow_226
  · exact zeroRow_227
  · exact zeroRow_228
  · exact zeroRow_229
  · exact zeroRow_230
  · exact zeroRow_231
  · exact zeroRow_232
  · exact zeroRow_233
  · exact zeroRow_234
  · exact zeroRow_235
  · exact zeroRow_236
  · exact zeroRow_237
  · exact zeroRow_238
  · exact zeroRow_239
  · exact zeroRow_240
  · exact zeroRow_241
  · exact zeroRow_242
  · exact zeroRow_243
  · exact zeroRow_244
  · exact zeroRow_245
  · exact zeroRow_246
  · exact zeroRow_247
  · exact zeroRow_248
  · exact zeroRow_249
  · exact zeroRow_250

lemma evalMap_Z_zero (i : Fin 251) : evalMap (coeffP4 α) (Ztuple i) = 0 := by
  rw [evalMap_coeffP4_apply]
  have h := matOfVec_evalVec αcode αcode_spec (Zcodes i)
  rw [evalVec_Z_zero, matOfVec_zero] at h
  exact h.symm

/-- Diagonal and strictly lower-triangular pairings. -/
lemma psi_diag (i : Fin 251) : psi i (Ztuple i) = 1 := by
  fin_cases i
  · have hval : evalTerms (psiTerms ⟨0, by norm_num⟩) (Zcodes ⟨0, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans triDiag_0
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨1, by norm_num⟩) (Zcodes ⟨1, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans triDiag_1
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨2, by norm_num⟩) (Zcodes ⟨2, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans triDiag_2
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨3, by norm_num⟩) (Zcodes ⟨3, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans triDiag_3
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨4, by norm_num⟩) (Zcodes ⟨4, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans triDiag_4
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨5, by norm_num⟩) (Zcodes ⟨5, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans triDiag_5
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨6, by norm_num⟩) (Zcodes ⟨6, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans triDiag_6
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨7, by norm_num⟩) (Zcodes ⟨7, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans triDiag_7
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨8, by norm_num⟩) (Zcodes ⟨8, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans triDiag_8
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨9, by norm_num⟩) (Zcodes ⟨9, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans triDiag_9
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨10, by norm_num⟩) (Zcodes ⟨10, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans triDiag_10
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨11, by norm_num⟩) (Zcodes ⟨11, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans triDiag_11
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨12, by norm_num⟩) (Zcodes ⟨12, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans triDiag_12
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨13, by norm_num⟩) (Zcodes ⟨13, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans triDiag_13
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨14, by norm_num⟩) (Zcodes ⟨14, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans triDiag_14
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨15, by norm_num⟩) (Zcodes ⟨15, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans triDiag_15
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨16, by norm_num⟩) (Zcodes ⟨16, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans triDiag_16
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨17, by norm_num⟩) (Zcodes ⟨17, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans triDiag_17
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨18, by norm_num⟩) (Zcodes ⟨18, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans triDiag_18
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨19, by norm_num⟩) (Zcodes ⟨19, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans triDiag_19
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨20, by norm_num⟩) (Zcodes ⟨20, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans triDiag_20
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨21, by norm_num⟩) (Zcodes ⟨21, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans triDiag_21
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨22, by norm_num⟩) (Zcodes ⟨22, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans triDiag_22
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨23, by norm_num⟩) (Zcodes ⟨23, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans triDiag_23
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨24, by norm_num⟩) (Zcodes ⟨24, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans triDiag_24
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨25, by norm_num⟩) (Zcodes ⟨25, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans triDiag_25
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨26, by norm_num⟩) (Zcodes ⟨26, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans triDiag_26
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨27, by norm_num⟩) (Zcodes ⟨27, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans triDiag_27
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨28, by norm_num⟩) (Zcodes ⟨28, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans triDiag_28
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨29, by norm_num⟩) (Zcodes ⟨29, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans triDiag_29
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨30, by norm_num⟩) (Zcodes ⟨30, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans triDiag_30
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨31, by norm_num⟩) (Zcodes ⟨31, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans triDiag_31
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨32, by norm_num⟩) (Zcodes ⟨32, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans triDiag_32
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨33, by norm_num⟩) (Zcodes ⟨33, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans triDiag_33
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨34, by norm_num⟩) (Zcodes ⟨34, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans triDiag_34
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨35, by norm_num⟩) (Zcodes ⟨35, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans triDiag_35
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨36, by norm_num⟩) (Zcodes ⟨36, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans triDiag_36
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨37, by norm_num⟩) (Zcodes ⟨37, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans triDiag_37
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨38, by norm_num⟩) (Zcodes ⟨38, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans triDiag_38
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨39, by norm_num⟩) (Zcodes ⟨39, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans triDiag_39
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨40, by norm_num⟩) (Zcodes ⟨40, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans triDiag_40
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨41, by norm_num⟩) (Zcodes ⟨41, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans triDiag_41
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨42, by norm_num⟩) (Zcodes ⟨42, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans triDiag_42
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨43, by norm_num⟩) (Zcodes ⟨43, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans triDiag_43
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨44, by norm_num⟩) (Zcodes ⟨44, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans triDiag_44
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨45, by norm_num⟩) (Zcodes ⟨45, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans triDiag_45
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨46, by norm_num⟩) (Zcodes ⟨46, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans triDiag_46
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨47, by norm_num⟩) (Zcodes ⟨47, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans triDiag_47
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨48, by norm_num⟩) (Zcodes ⟨48, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans triDiag_48
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨49, by norm_num⟩) (Zcodes ⟨49, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans triDiag_49
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨50, by norm_num⟩) (Zcodes ⟨50, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans triDiag_50
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨51, by norm_num⟩) (Zcodes ⟨51, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans triDiag_51
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨52, by norm_num⟩) (Zcodes ⟨52, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans triDiag_52
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨53, by norm_num⟩) (Zcodes ⟨53, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans triDiag_53
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨54, by norm_num⟩) (Zcodes ⟨54, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans triDiag_54
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨55, by norm_num⟩) (Zcodes ⟨55, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans triDiag_55
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨56, by norm_num⟩) (Zcodes ⟨56, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans triDiag_56
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨57, by norm_num⟩) (Zcodes ⟨57, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans triDiag_57
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨58, by norm_num⟩) (Zcodes ⟨58, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans triDiag_58
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨59, by norm_num⟩) (Zcodes ⟨59, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans triDiag_59
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨60, by norm_num⟩) (Zcodes ⟨60, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans triDiag_60
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨61, by norm_num⟩) (Zcodes ⟨61, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans triDiag_61
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨62, by norm_num⟩) (Zcodes ⟨62, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans triDiag_62
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨63, by norm_num⟩) (Zcodes ⟨63, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans triDiag_63
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨64, by norm_num⟩) (Zcodes ⟨64, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans triDiag_64
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨65, by norm_num⟩) (Zcodes ⟨65, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans triDiag_65
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨66, by norm_num⟩) (Zcodes ⟨66, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans triDiag_66
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨67, by norm_num⟩) (Zcodes ⟨67, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans triDiag_67
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨68, by norm_num⟩) (Zcodes ⟨68, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans triDiag_68
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨69, by norm_num⟩) (Zcodes ⟨69, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans triDiag_69
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨70, by norm_num⟩) (Zcodes ⟨70, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans triDiag_70
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨71, by norm_num⟩) (Zcodes ⟨71, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans triDiag_71
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨72, by norm_num⟩) (Zcodes ⟨72, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans triDiag_72
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨73, by norm_num⟩) (Zcodes ⟨73, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans triDiag_73
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨74, by norm_num⟩) (Zcodes ⟨74, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans triDiag_74
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨75, by norm_num⟩) (Zcodes ⟨75, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans triDiag_75
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨76, by norm_num⟩) (Zcodes ⟨76, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans triDiag_76
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨77, by norm_num⟩) (Zcodes ⟨77, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans triDiag_77
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨78, by norm_num⟩) (Zcodes ⟨78, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans triDiag_78
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨79, by norm_num⟩) (Zcodes ⟨79, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans triDiag_79
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨80, by norm_num⟩) (Zcodes ⟨80, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans triDiag_80
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨81, by norm_num⟩) (Zcodes ⟨81, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans triDiag_81
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨82, by norm_num⟩) (Zcodes ⟨82, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans triDiag_82
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨83, by norm_num⟩) (Zcodes ⟨83, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans triDiag_83
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨84, by norm_num⟩) (Zcodes ⟨84, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans triDiag_84
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨85, by norm_num⟩) (Zcodes ⟨85, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans triDiag_85
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨86, by norm_num⟩) (Zcodes ⟨86, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans triDiag_86
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨87, by norm_num⟩) (Zcodes ⟨87, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans triDiag_87
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨88, by norm_num⟩) (Zcodes ⟨88, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans triDiag_88
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨89, by norm_num⟩) (Zcodes ⟨89, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans triDiag_89
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨90, by norm_num⟩) (Zcodes ⟨90, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans triDiag_90
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨91, by norm_num⟩) (Zcodes ⟨91, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans triDiag_91
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨92, by norm_num⟩) (Zcodes ⟨92, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans triDiag_92
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨93, by norm_num⟩) (Zcodes ⟨93, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans triDiag_93
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨94, by norm_num⟩) (Zcodes ⟨94, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans triDiag_94
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨95, by norm_num⟩) (Zcodes ⟨95, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans triDiag_95
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨96, by norm_num⟩) (Zcodes ⟨96, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans triDiag_96
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨97, by norm_num⟩) (Zcodes ⟨97, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans triDiag_97
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨98, by norm_num⟩) (Zcodes ⟨98, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans triDiag_98
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨99, by norm_num⟩) (Zcodes ⟨99, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans triDiag_99
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨100, by norm_num⟩) (Zcodes ⟨100, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans triDiag_100
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨101, by norm_num⟩) (Zcodes ⟨101, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans triDiag_101
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨102, by norm_num⟩) (Zcodes ⟨102, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans triDiag_102
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨103, by norm_num⟩) (Zcodes ⟨103, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans triDiag_103
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨104, by norm_num⟩) (Zcodes ⟨104, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans triDiag_104
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨105, by norm_num⟩) (Zcodes ⟨105, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans triDiag_105
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨106, by norm_num⟩) (Zcodes ⟨106, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans triDiag_106
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨107, by norm_num⟩) (Zcodes ⟨107, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans triDiag_107
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨108, by norm_num⟩) (Zcodes ⟨108, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans triDiag_108
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨109, by norm_num⟩) (Zcodes ⟨109, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans triDiag_109
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨110, by norm_num⟩) (Zcodes ⟨110, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans triDiag_110
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨111, by norm_num⟩) (Zcodes ⟨111, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans triDiag_111
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨112, by norm_num⟩) (Zcodes ⟨112, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans triDiag_112
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨113, by norm_num⟩) (Zcodes ⟨113, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans triDiag_113
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨114, by norm_num⟩) (Zcodes ⟨114, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans triDiag_114
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨115, by norm_num⟩) (Zcodes ⟨115, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans triDiag_115
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨116, by norm_num⟩) (Zcodes ⟨116, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans triDiag_116
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨117, by norm_num⟩) (Zcodes ⟨117, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans triDiag_117
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨118, by norm_num⟩) (Zcodes ⟨118, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans triDiag_118
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨119, by norm_num⟩) (Zcodes ⟨119, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans triDiag_119
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨120, by norm_num⟩) (Zcodes ⟨120, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans triDiag_120
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨121, by norm_num⟩) (Zcodes ⟨121, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans triDiag_121
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨122, by norm_num⟩) (Zcodes ⟨122, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans triDiag_122
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨123, by norm_num⟩) (Zcodes ⟨123, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans triDiag_123
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨124, by norm_num⟩) (Zcodes ⟨124, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans triDiag_124
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨125, by norm_num⟩) (Zcodes ⟨125, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans triDiag_125
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨126, by norm_num⟩) (Zcodes ⟨126, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans triDiag_126
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨127, by norm_num⟩) (Zcodes ⟨127, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans triDiag_127
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨128, by norm_num⟩) (Zcodes ⟨128, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans triDiag_128
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨129, by norm_num⟩) (Zcodes ⟨129, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans triDiag_129
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨130, by norm_num⟩) (Zcodes ⟨130, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans triDiag_130
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨131, by norm_num⟩) (Zcodes ⟨131, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans triDiag_131
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨132, by norm_num⟩) (Zcodes ⟨132, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans triDiag_132
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨133, by norm_num⟩) (Zcodes ⟨133, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans triDiag_133
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨134, by norm_num⟩) (Zcodes ⟨134, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans triDiag_134
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨135, by norm_num⟩) (Zcodes ⟨135, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans triDiag_135
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨136, by norm_num⟩) (Zcodes ⟨136, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans triDiag_136
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨137, by norm_num⟩) (Zcodes ⟨137, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans triDiag_137
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨138, by norm_num⟩) (Zcodes ⟨138, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans triDiag_138
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨139, by norm_num⟩) (Zcodes ⟨139, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans triDiag_139
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨140, by norm_num⟩) (Zcodes ⟨140, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans triDiag_140
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨141, by norm_num⟩) (Zcodes ⟨141, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans triDiag_141
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨142, by norm_num⟩) (Zcodes ⟨142, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans triDiag_142
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨143, by norm_num⟩) (Zcodes ⟨143, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans triDiag_143
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨144, by norm_num⟩) (Zcodes ⟨144, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans triDiag_144
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨145, by norm_num⟩) (Zcodes ⟨145, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans triDiag_145
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨146, by norm_num⟩) (Zcodes ⟨146, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans triDiag_146
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨147, by norm_num⟩) (Zcodes ⟨147, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans triDiag_147
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨148, by norm_num⟩) (Zcodes ⟨148, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans triDiag_148
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨149, by norm_num⟩) (Zcodes ⟨149, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans triDiag_149
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨150, by norm_num⟩) (Zcodes ⟨150, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans triDiag_150
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨151, by norm_num⟩) (Zcodes ⟨151, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans triDiag_151
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨152, by norm_num⟩) (Zcodes ⟨152, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans triDiag_152
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨153, by norm_num⟩) (Zcodes ⟨153, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans triDiag_153
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨154, by norm_num⟩) (Zcodes ⟨154, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans triDiag_154
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨155, by norm_num⟩) (Zcodes ⟨155, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans triDiag_155
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨156, by norm_num⟩) (Zcodes ⟨156, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans triDiag_156
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨157, by norm_num⟩) (Zcodes ⟨157, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans triDiag_157
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨158, by norm_num⟩) (Zcodes ⟨158, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans triDiag_158
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨159, by norm_num⟩) (Zcodes ⟨159, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans triDiag_159
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨160, by norm_num⟩) (Zcodes ⟨160, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans triDiag_160
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨161, by norm_num⟩) (Zcodes ⟨161, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans triDiag_161
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨162, by norm_num⟩) (Zcodes ⟨162, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans triDiag_162
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨163, by norm_num⟩) (Zcodes ⟨163, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans triDiag_163
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨164, by norm_num⟩) (Zcodes ⟨164, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans triDiag_164
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨165, by norm_num⟩) (Zcodes ⟨165, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans triDiag_165
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨166, by norm_num⟩) (Zcodes ⟨166, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans triDiag_166
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨167, by norm_num⟩) (Zcodes ⟨167, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans triDiag_167
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨168, by norm_num⟩) (Zcodes ⟨168, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans triDiag_168
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨169, by norm_num⟩) (Zcodes ⟨169, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans triDiag_169
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨170, by norm_num⟩) (Zcodes ⟨170, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans triDiag_170
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨171, by norm_num⟩) (Zcodes ⟨171, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans triDiag_171
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨172, by norm_num⟩) (Zcodes ⟨172, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans triDiag_172
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨173, by norm_num⟩) (Zcodes ⟨173, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans triDiag_173
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨174, by norm_num⟩) (Zcodes ⟨174, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans triDiag_174
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨175, by norm_num⟩) (Zcodes ⟨175, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans triDiag_175
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨176, by norm_num⟩) (Zcodes ⟨176, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans triDiag_176
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨177, by norm_num⟩) (Zcodes ⟨177, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans triDiag_177
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨178, by norm_num⟩) (Zcodes ⟨178, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans triDiag_178
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨179, by norm_num⟩) (Zcodes ⟨179, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans triDiag_179
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨180, by norm_num⟩) (Zcodes ⟨180, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans triDiag_180
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨181, by norm_num⟩) (Zcodes ⟨181, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans triDiag_181
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨182, by norm_num⟩) (Zcodes ⟨182, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans triDiag_182
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨183, by norm_num⟩) (Zcodes ⟨183, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans triDiag_183
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨184, by norm_num⟩) (Zcodes ⟨184, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans triDiag_184
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨185, by norm_num⟩) (Zcodes ⟨185, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans triDiag_185
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨186, by norm_num⟩) (Zcodes ⟨186, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans triDiag_186
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨187, by norm_num⟩) (Zcodes ⟨187, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans triDiag_187
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨188, by norm_num⟩) (Zcodes ⟨188, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans triDiag_188
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨189, by norm_num⟩) (Zcodes ⟨189, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans triDiag_189
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨190, by norm_num⟩) (Zcodes ⟨190, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans triDiag_190
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨191, by norm_num⟩) (Zcodes ⟨191, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans triDiag_191
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨192, by norm_num⟩) (Zcodes ⟨192, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans triDiag_192
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨193, by norm_num⟩) (Zcodes ⟨193, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans triDiag_193
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨194, by norm_num⟩) (Zcodes ⟨194, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans triDiag_194
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨195, by norm_num⟩) (Zcodes ⟨195, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans triDiag_195
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨196, by norm_num⟩) (Zcodes ⟨196, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans triDiag_196
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨197, by norm_num⟩) (Zcodes ⟨197, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans triDiag_197
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨198, by norm_num⟩) (Zcodes ⟨198, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans triDiag_198
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨199, by norm_num⟩) (Zcodes ⟨199, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans triDiag_199
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨200, by norm_num⟩) (Zcodes ⟨200, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans triDiag_200
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨201, by norm_num⟩) (Zcodes ⟨201, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans triDiag_201
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨202, by norm_num⟩) (Zcodes ⟨202, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans triDiag_202
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨203, by norm_num⟩) (Zcodes ⟨203, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans triDiag_203
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨204, by norm_num⟩) (Zcodes ⟨204, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans triDiag_204
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨205, by norm_num⟩) (Zcodes ⟨205, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans triDiag_205
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨206, by norm_num⟩) (Zcodes ⟨206, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans triDiag_206
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨207, by norm_num⟩) (Zcodes ⟨207, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans triDiag_207
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨208, by norm_num⟩) (Zcodes ⟨208, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans triDiag_208
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨209, by norm_num⟩) (Zcodes ⟨209, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans triDiag_209
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨210, by norm_num⟩) (Zcodes ⟨210, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans triDiag_210
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨211, by norm_num⟩) (Zcodes ⟨211, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans triDiag_211
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨212, by norm_num⟩) (Zcodes ⟨212, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans triDiag_212
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨213, by norm_num⟩) (Zcodes ⟨213, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans triDiag_213
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨214, by norm_num⟩) (Zcodes ⟨214, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans triDiag_214
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨215, by norm_num⟩) (Zcodes ⟨215, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans triDiag_215
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨216, by norm_num⟩) (Zcodes ⟨216, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans triDiag_216
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨217, by norm_num⟩) (Zcodes ⟨217, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans triDiag_217
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨218, by norm_num⟩) (Zcodes ⟨218, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans triDiag_218
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨219, by norm_num⟩) (Zcodes ⟨219, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans triDiag_219
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨220, by norm_num⟩) (Zcodes ⟨220, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans triDiag_220
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨221, by norm_num⟩) (Zcodes ⟨221, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans triDiag_221
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨222, by norm_num⟩) (Zcodes ⟨222, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans triDiag_222
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨223, by norm_num⟩) (Zcodes ⟨223, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans triDiag_223
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨224, by norm_num⟩) (Zcodes ⟨224, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans triDiag_224
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨225, by norm_num⟩) (Zcodes ⟨225, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans triDiag_225
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨226, by norm_num⟩) (Zcodes ⟨226, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans triDiag_226
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨227, by norm_num⟩) (Zcodes ⟨227, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans triDiag_227
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨228, by norm_num⟩) (Zcodes ⟨228, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans triDiag_228
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨229, by norm_num⟩) (Zcodes ⟨229, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans triDiag_229
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨230, by norm_num⟩) (Zcodes ⟨230, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans triDiag_230
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨231, by norm_num⟩) (Zcodes ⟨231, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans triDiag_231
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨232, by norm_num⟩) (Zcodes ⟨232, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans triDiag_232
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨233, by norm_num⟩) (Zcodes ⟨233, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans triDiag_233
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨234, by norm_num⟩) (Zcodes ⟨234, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans triDiag_234
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨235, by norm_num⟩) (Zcodes ⟨235, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans triDiag_235
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨236, by norm_num⟩) (Zcodes ⟨236, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans triDiag_236
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨237, by norm_num⟩) (Zcodes ⟨237, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans triDiag_237
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨238, by norm_num⟩) (Zcodes ⟨238, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans triDiag_238
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨239, by norm_num⟩) (Zcodes ⟨239, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans triDiag_239
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨240, by norm_num⟩) (Zcodes ⟨240, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans triDiag_240
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨241, by norm_num⟩) (Zcodes ⟨241, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans triDiag_241
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨242, by norm_num⟩) (Zcodes ⟨242, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans triDiag_242
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨243, by norm_num⟩) (Zcodes ⟨243, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans triDiag_243
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨244, by norm_num⟩) (Zcodes ⟨244, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans triDiag_244
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨245, by norm_num⟩) (Zcodes ⟨245, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans triDiag_245
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨246, by norm_num⟩) (Zcodes ⟨246, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans triDiag_246
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨247, by norm_num⟩) (Zcodes ⟨247, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans triDiag_247
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨248, by norm_num⟩) (Zcodes ⟨248, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans triDiag_248
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨249, by norm_num⟩) (Zcodes ⟨249, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans triDiag_249
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms ⟨250, by norm_num⟩) (Zcodes ⟨250, by norm_num⟩) = 1 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans triDiag_250
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl

lemma psi_off (j i : Fin 251) (hji : j < i) : psi j (Ztuple i) = 0 := by
  fin_cases i
  · have hval : evalTerms (psiTerms j) (Zcodes ⟨0, by norm_num⟩) = 0 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans (triOff_0 j hji)
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms j) (Zcodes ⟨1, by norm_num⟩) = 0 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans (triOff_1 j hji)
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms j) (Zcodes ⟨2, by norm_num⟩) = 0 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans (triOff_2 j hji)
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms j) (Zcodes ⟨3, by norm_num⟩) = 0 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans (triOff_3 j hji)
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms j) (Zcodes ⟨4, by norm_num⟩) = 0 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans (triOff_4 j hji)
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms j) (Zcodes ⟨5, by norm_num⟩) = 0 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans (triOff_5 j hji)
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms j) (Zcodes ⟨6, by norm_num⟩) = 0 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans (triOff_6 j hji)
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms j) (Zcodes ⟨7, by norm_num⟩) = 0 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans (triOff_7 j hji)
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms j) (Zcodes ⟨8, by norm_num⟩) = 0 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans (triOff_8 j hji)
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms j) (Zcodes ⟨9, by norm_num⟩) = 0 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans (triOff_9 j hji)
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms j) (Zcodes ⟨10, by norm_num⟩) = 0 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans (triOff_10 j hji)
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms j) (Zcodes ⟨11, by norm_num⟩) = 0 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans (triOff_11 j hji)
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms j) (Zcodes ⟨12, by norm_num⟩) = 0 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans (triOff_12 j hji)
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms j) (Zcodes ⟨13, by norm_num⟩) = 0 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans (triOff_13 j hji)
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms j) (Zcodes ⟨14, by norm_num⟩) = 0 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans (triOff_14 j hji)
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms j) (Zcodes ⟨15, by norm_num⟩) = 0 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans (triOff_15 j hji)
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms j) (Zcodes ⟨16, by norm_num⟩) = 0 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans (triOff_16 j hji)
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms j) (Zcodes ⟨17, by norm_num⟩) = 0 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans (triOff_17 j hji)
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms j) (Zcodes ⟨18, by norm_num⟩) = 0 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans (triOff_18 j hji)
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms j) (Zcodes ⟨19, by norm_num⟩) = 0 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans (triOff_19 j hji)
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms j) (Zcodes ⟨20, by norm_num⟩) = 0 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans (triOff_20 j hji)
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms j) (Zcodes ⟨21, by norm_num⟩) = 0 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans (triOff_21 j hji)
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms j) (Zcodes ⟨22, by norm_num⟩) = 0 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans (triOff_22 j hji)
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms j) (Zcodes ⟨23, by norm_num⟩) = 0 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans (triOff_23 j hji)
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms j) (Zcodes ⟨24, by norm_num⟩) = 0 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans (triOff_24 j hji)
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms j) (Zcodes ⟨25, by norm_num⟩) = 0 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans (triOff_25 j hji)
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms j) (Zcodes ⟨26, by norm_num⟩) = 0 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans (triOff_26 j hji)
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms j) (Zcodes ⟨27, by norm_num⟩) = 0 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans (triOff_27 j hji)
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms j) (Zcodes ⟨28, by norm_num⟩) = 0 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans (triOff_28 j hji)
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms j) (Zcodes ⟨29, by norm_num⟩) = 0 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans (triOff_29 j hji)
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms j) (Zcodes ⟨30, by norm_num⟩) = 0 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans (triOff_30 j hji)
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms j) (Zcodes ⟨31, by norm_num⟩) = 0 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans (triOff_31 j hji)
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms j) (Zcodes ⟨32, by norm_num⟩) = 0 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans (triOff_32 j hji)
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms j) (Zcodes ⟨33, by norm_num⟩) = 0 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans (triOff_33 j hji)
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms j) (Zcodes ⟨34, by norm_num⟩) = 0 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans (triOff_34 j hji)
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms j) (Zcodes ⟨35, by norm_num⟩) = 0 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans (triOff_35 j hji)
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms j) (Zcodes ⟨36, by norm_num⟩) = 0 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans (triOff_36 j hji)
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms j) (Zcodes ⟨37, by norm_num⟩) = 0 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans (triOff_37 j hji)
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms j) (Zcodes ⟨38, by norm_num⟩) = 0 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans (triOff_38 j hji)
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms j) (Zcodes ⟨39, by norm_num⟩) = 0 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans (triOff_39 j hji)
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms j) (Zcodes ⟨40, by norm_num⟩) = 0 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans (triOff_40 j hji)
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms j) (Zcodes ⟨41, by norm_num⟩) = 0 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans (triOff_41 j hji)
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms j) (Zcodes ⟨42, by norm_num⟩) = 0 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans (triOff_42 j hji)
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms j) (Zcodes ⟨43, by norm_num⟩) = 0 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans (triOff_43 j hji)
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms j) (Zcodes ⟨44, by norm_num⟩) = 0 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans (triOff_44 j hji)
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms j) (Zcodes ⟨45, by norm_num⟩) = 0 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans (triOff_45 j hji)
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms j) (Zcodes ⟨46, by norm_num⟩) = 0 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans (triOff_46 j hji)
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms j) (Zcodes ⟨47, by norm_num⟩) = 0 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans (triOff_47 j hji)
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms j) (Zcodes ⟨48, by norm_num⟩) = 0 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans (triOff_48 j hji)
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms j) (Zcodes ⟨49, by norm_num⟩) = 0 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans (triOff_49 j hji)
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms j) (Zcodes ⟨50, by norm_num⟩) = 0 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans (triOff_50 j hji)
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms j) (Zcodes ⟨51, by norm_num⟩) = 0 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans (triOff_51 j hji)
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms j) (Zcodes ⟨52, by norm_num⟩) = 0 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans (triOff_52 j hji)
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms j) (Zcodes ⟨53, by norm_num⟩) = 0 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans (triOff_53 j hji)
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms j) (Zcodes ⟨54, by norm_num⟩) = 0 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans (triOff_54 j hji)
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms j) (Zcodes ⟨55, by norm_num⟩) = 0 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans (triOff_55 j hji)
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms j) (Zcodes ⟨56, by norm_num⟩) = 0 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans (triOff_56 j hji)
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms j) (Zcodes ⟨57, by norm_num⟩) = 0 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans (triOff_57 j hji)
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms j) (Zcodes ⟨58, by norm_num⟩) = 0 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans (triOff_58 j hji)
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms j) (Zcodes ⟨59, by norm_num⟩) = 0 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans (triOff_59 j hji)
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms j) (Zcodes ⟨60, by norm_num⟩) = 0 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans (triOff_60 j hji)
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms j) (Zcodes ⟨61, by norm_num⟩) = 0 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans (triOff_61 j hji)
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms j) (Zcodes ⟨62, by norm_num⟩) = 0 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans (triOff_62 j hji)
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms j) (Zcodes ⟨63, by norm_num⟩) = 0 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans (triOff_63 j hji)
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms j) (Zcodes ⟨64, by norm_num⟩) = 0 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans (triOff_64 j hji)
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms j) (Zcodes ⟨65, by norm_num⟩) = 0 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans (triOff_65 j hji)
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms j) (Zcodes ⟨66, by norm_num⟩) = 0 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans (triOff_66 j hji)
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms j) (Zcodes ⟨67, by norm_num⟩) = 0 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans (triOff_67 j hji)
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms j) (Zcodes ⟨68, by norm_num⟩) = 0 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans (triOff_68 j hji)
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms j) (Zcodes ⟨69, by norm_num⟩) = 0 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans (triOff_69 j hji)
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms j) (Zcodes ⟨70, by norm_num⟩) = 0 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans (triOff_70 j hji)
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms j) (Zcodes ⟨71, by norm_num⟩) = 0 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans (triOff_71 j hji)
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms j) (Zcodes ⟨72, by norm_num⟩) = 0 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans (triOff_72 j hji)
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms j) (Zcodes ⟨73, by norm_num⟩) = 0 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans (triOff_73 j hji)
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms j) (Zcodes ⟨74, by norm_num⟩) = 0 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans (triOff_74 j hji)
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms j) (Zcodes ⟨75, by norm_num⟩) = 0 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans (triOff_75 j hji)
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms j) (Zcodes ⟨76, by norm_num⟩) = 0 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans (triOff_76 j hji)
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms j) (Zcodes ⟨77, by norm_num⟩) = 0 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans (triOff_77 j hji)
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms j) (Zcodes ⟨78, by norm_num⟩) = 0 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans (triOff_78 j hji)
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms j) (Zcodes ⟨79, by norm_num⟩) = 0 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans (triOff_79 j hji)
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms j) (Zcodes ⟨80, by norm_num⟩) = 0 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans (triOff_80 j hji)
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms j) (Zcodes ⟨81, by norm_num⟩) = 0 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans (triOff_81 j hji)
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms j) (Zcodes ⟨82, by norm_num⟩) = 0 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans (triOff_82 j hji)
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms j) (Zcodes ⟨83, by norm_num⟩) = 0 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans (triOff_83 j hji)
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms j) (Zcodes ⟨84, by norm_num⟩) = 0 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans (triOff_84 j hji)
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms j) (Zcodes ⟨85, by norm_num⟩) = 0 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans (triOff_85 j hji)
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms j) (Zcodes ⟨86, by norm_num⟩) = 0 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans (triOff_86 j hji)
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms j) (Zcodes ⟨87, by norm_num⟩) = 0 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans (triOff_87 j hji)
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms j) (Zcodes ⟨88, by norm_num⟩) = 0 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans (triOff_88 j hji)
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms j) (Zcodes ⟨89, by norm_num⟩) = 0 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans (triOff_89 j hji)
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms j) (Zcodes ⟨90, by norm_num⟩) = 0 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans (triOff_90 j hji)
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms j) (Zcodes ⟨91, by norm_num⟩) = 0 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans (triOff_91 j hji)
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms j) (Zcodes ⟨92, by norm_num⟩) = 0 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans (triOff_92 j hji)
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms j) (Zcodes ⟨93, by norm_num⟩) = 0 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans (triOff_93 j hji)
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms j) (Zcodes ⟨94, by norm_num⟩) = 0 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans (triOff_94 j hji)
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms j) (Zcodes ⟨95, by norm_num⟩) = 0 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans (triOff_95 j hji)
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms j) (Zcodes ⟨96, by norm_num⟩) = 0 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans (triOff_96 j hji)
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms j) (Zcodes ⟨97, by norm_num⟩) = 0 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans (triOff_97 j hji)
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms j) (Zcodes ⟨98, by norm_num⟩) = 0 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans (triOff_98 j hji)
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms j) (Zcodes ⟨99, by norm_num⟩) = 0 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans (triOff_99 j hji)
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms j) (Zcodes ⟨100, by norm_num⟩) = 0 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans (triOff_100 j hji)
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms j) (Zcodes ⟨101, by norm_num⟩) = 0 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans (triOff_101 j hji)
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms j) (Zcodes ⟨102, by norm_num⟩) = 0 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans (triOff_102 j hji)
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms j) (Zcodes ⟨103, by norm_num⟩) = 0 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans (triOff_103 j hji)
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms j) (Zcodes ⟨104, by norm_num⟩) = 0 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans (triOff_104 j hji)
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms j) (Zcodes ⟨105, by norm_num⟩) = 0 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans (triOff_105 j hji)
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms j) (Zcodes ⟨106, by norm_num⟩) = 0 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans (triOff_106 j hji)
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms j) (Zcodes ⟨107, by norm_num⟩) = 0 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans (triOff_107 j hji)
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms j) (Zcodes ⟨108, by norm_num⟩) = 0 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans (triOff_108 j hji)
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms j) (Zcodes ⟨109, by norm_num⟩) = 0 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans (triOff_109 j hji)
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms j) (Zcodes ⟨110, by norm_num⟩) = 0 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans (triOff_110 j hji)
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms j) (Zcodes ⟨111, by norm_num⟩) = 0 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans (triOff_111 j hji)
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms j) (Zcodes ⟨112, by norm_num⟩) = 0 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans (triOff_112 j hji)
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms j) (Zcodes ⟨113, by norm_num⟩) = 0 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans (triOff_113 j hji)
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms j) (Zcodes ⟨114, by norm_num⟩) = 0 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans (triOff_114 j hji)
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms j) (Zcodes ⟨115, by norm_num⟩) = 0 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans (triOff_115 j hji)
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms j) (Zcodes ⟨116, by norm_num⟩) = 0 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans (triOff_116 j hji)
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms j) (Zcodes ⟨117, by norm_num⟩) = 0 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans (triOff_117 j hji)
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms j) (Zcodes ⟨118, by norm_num⟩) = 0 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans (triOff_118 j hji)
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms j) (Zcodes ⟨119, by norm_num⟩) = 0 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans (triOff_119 j hji)
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms j) (Zcodes ⟨120, by norm_num⟩) = 0 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans (triOff_120 j hji)
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms j) (Zcodes ⟨121, by norm_num⟩) = 0 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans (triOff_121 j hji)
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms j) (Zcodes ⟨122, by norm_num⟩) = 0 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans (triOff_122 j hji)
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms j) (Zcodes ⟨123, by norm_num⟩) = 0 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans (triOff_123 j hji)
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms j) (Zcodes ⟨124, by norm_num⟩) = 0 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans (triOff_124 j hji)
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms j) (Zcodes ⟨125, by norm_num⟩) = 0 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans (triOff_125 j hji)
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms j) (Zcodes ⟨126, by norm_num⟩) = 0 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans (triOff_126 j hji)
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms j) (Zcodes ⟨127, by norm_num⟩) = 0 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans (triOff_127 j hji)
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms j) (Zcodes ⟨128, by norm_num⟩) = 0 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans (triOff_128 j hji)
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms j) (Zcodes ⟨129, by norm_num⟩) = 0 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans (triOff_129 j hji)
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms j) (Zcodes ⟨130, by norm_num⟩) = 0 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans (triOff_130 j hji)
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms j) (Zcodes ⟨131, by norm_num⟩) = 0 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans (triOff_131 j hji)
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms j) (Zcodes ⟨132, by norm_num⟩) = 0 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans (triOff_132 j hji)
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms j) (Zcodes ⟨133, by norm_num⟩) = 0 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans (triOff_133 j hji)
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms j) (Zcodes ⟨134, by norm_num⟩) = 0 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans (triOff_134 j hji)
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms j) (Zcodes ⟨135, by norm_num⟩) = 0 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans (triOff_135 j hji)
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms j) (Zcodes ⟨136, by norm_num⟩) = 0 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans (triOff_136 j hji)
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms j) (Zcodes ⟨137, by norm_num⟩) = 0 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans (triOff_137 j hji)
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms j) (Zcodes ⟨138, by norm_num⟩) = 0 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans (triOff_138 j hji)
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms j) (Zcodes ⟨139, by norm_num⟩) = 0 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans (triOff_139 j hji)
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms j) (Zcodes ⟨140, by norm_num⟩) = 0 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans (triOff_140 j hji)
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms j) (Zcodes ⟨141, by norm_num⟩) = 0 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans (triOff_141 j hji)
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms j) (Zcodes ⟨142, by norm_num⟩) = 0 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans (triOff_142 j hji)
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms j) (Zcodes ⟨143, by norm_num⟩) = 0 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans (triOff_143 j hji)
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms j) (Zcodes ⟨144, by norm_num⟩) = 0 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans (triOff_144 j hji)
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms j) (Zcodes ⟨145, by norm_num⟩) = 0 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans (triOff_145 j hji)
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms j) (Zcodes ⟨146, by norm_num⟩) = 0 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans (triOff_146 j hji)
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms j) (Zcodes ⟨147, by norm_num⟩) = 0 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans (triOff_147 j hji)
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms j) (Zcodes ⟨148, by norm_num⟩) = 0 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans (triOff_148 j hji)
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms j) (Zcodes ⟨149, by norm_num⟩) = 0 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans (triOff_149 j hji)
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms j) (Zcodes ⟨150, by norm_num⟩) = 0 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans (triOff_150 j hji)
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms j) (Zcodes ⟨151, by norm_num⟩) = 0 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans (triOff_151 j hji)
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms j) (Zcodes ⟨152, by norm_num⟩) = 0 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans (triOff_152 j hji)
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms j) (Zcodes ⟨153, by norm_num⟩) = 0 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans (triOff_153 j hji)
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms j) (Zcodes ⟨154, by norm_num⟩) = 0 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans (triOff_154 j hji)
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms j) (Zcodes ⟨155, by norm_num⟩) = 0 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans (triOff_155 j hji)
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms j) (Zcodes ⟨156, by norm_num⟩) = 0 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans (triOff_156 j hji)
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms j) (Zcodes ⟨157, by norm_num⟩) = 0 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans (triOff_157 j hji)
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms j) (Zcodes ⟨158, by norm_num⟩) = 0 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans (triOff_158 j hji)
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms j) (Zcodes ⟨159, by norm_num⟩) = 0 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans (triOff_159 j hji)
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms j) (Zcodes ⟨160, by norm_num⟩) = 0 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans (triOff_160 j hji)
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms j) (Zcodes ⟨161, by norm_num⟩) = 0 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans (triOff_161 j hji)
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms j) (Zcodes ⟨162, by norm_num⟩) = 0 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans (triOff_162 j hji)
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms j) (Zcodes ⟨163, by norm_num⟩) = 0 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans (triOff_163 j hji)
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms j) (Zcodes ⟨164, by norm_num⟩) = 0 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans (triOff_164 j hji)
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms j) (Zcodes ⟨165, by norm_num⟩) = 0 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans (triOff_165 j hji)
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms j) (Zcodes ⟨166, by norm_num⟩) = 0 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans (triOff_166 j hji)
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms j) (Zcodes ⟨167, by norm_num⟩) = 0 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans (triOff_167 j hji)
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms j) (Zcodes ⟨168, by norm_num⟩) = 0 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans (triOff_168 j hji)
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms j) (Zcodes ⟨169, by norm_num⟩) = 0 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans (triOff_169 j hji)
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms j) (Zcodes ⟨170, by norm_num⟩) = 0 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans (triOff_170 j hji)
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms j) (Zcodes ⟨171, by norm_num⟩) = 0 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans (triOff_171 j hji)
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms j) (Zcodes ⟨172, by norm_num⟩) = 0 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans (triOff_172 j hji)
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms j) (Zcodes ⟨173, by norm_num⟩) = 0 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans (triOff_173 j hji)
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms j) (Zcodes ⟨174, by norm_num⟩) = 0 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans (triOff_174 j hji)
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms j) (Zcodes ⟨175, by norm_num⟩) = 0 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans (triOff_175 j hji)
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms j) (Zcodes ⟨176, by norm_num⟩) = 0 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans (triOff_176 j hji)
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms j) (Zcodes ⟨177, by norm_num⟩) = 0 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans (triOff_177 j hji)
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms j) (Zcodes ⟨178, by norm_num⟩) = 0 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans (triOff_178 j hji)
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms j) (Zcodes ⟨179, by norm_num⟩) = 0 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans (triOff_179 j hji)
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms j) (Zcodes ⟨180, by norm_num⟩) = 0 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans (triOff_180 j hji)
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms j) (Zcodes ⟨181, by norm_num⟩) = 0 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans (triOff_181 j hji)
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms j) (Zcodes ⟨182, by norm_num⟩) = 0 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans (triOff_182 j hji)
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms j) (Zcodes ⟨183, by norm_num⟩) = 0 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans (triOff_183 j hji)
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms j) (Zcodes ⟨184, by norm_num⟩) = 0 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans (triOff_184 j hji)
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms j) (Zcodes ⟨185, by norm_num⟩) = 0 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans (triOff_185 j hji)
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms j) (Zcodes ⟨186, by norm_num⟩) = 0 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans (triOff_186 j hji)
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms j) (Zcodes ⟨187, by norm_num⟩) = 0 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans (triOff_187 j hji)
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms j) (Zcodes ⟨188, by norm_num⟩) = 0 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans (triOff_188 j hji)
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms j) (Zcodes ⟨189, by norm_num⟩) = 0 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans (triOff_189 j hji)
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms j) (Zcodes ⟨190, by norm_num⟩) = 0 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans (triOff_190 j hji)
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms j) (Zcodes ⟨191, by norm_num⟩) = 0 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans (triOff_191 j hji)
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms j) (Zcodes ⟨192, by norm_num⟩) = 0 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans (triOff_192 j hji)
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms j) (Zcodes ⟨193, by norm_num⟩) = 0 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans (triOff_193 j hji)
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms j) (Zcodes ⟨194, by norm_num⟩) = 0 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans (triOff_194 j hji)
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms j) (Zcodes ⟨195, by norm_num⟩) = 0 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans (triOff_195 j hji)
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms j) (Zcodes ⟨196, by norm_num⟩) = 0 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans (triOff_196 j hji)
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms j) (Zcodes ⟨197, by norm_num⟩) = 0 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans (triOff_197 j hji)
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms j) (Zcodes ⟨198, by norm_num⟩) = 0 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans (triOff_198 j hji)
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms j) (Zcodes ⟨199, by norm_num⟩) = 0 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans (triOff_199 j hji)
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms j) (Zcodes ⟨200, by norm_num⟩) = 0 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans (triOff_200 j hji)
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms j) (Zcodes ⟨201, by norm_num⟩) = 0 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans (triOff_201 j hji)
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms j) (Zcodes ⟨202, by norm_num⟩) = 0 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans (triOff_202 j hji)
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms j) (Zcodes ⟨203, by norm_num⟩) = 0 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans (triOff_203 j hji)
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms j) (Zcodes ⟨204, by norm_num⟩) = 0 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans (triOff_204 j hji)
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms j) (Zcodes ⟨205, by norm_num⟩) = 0 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans (triOff_205 j hji)
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms j) (Zcodes ⟨206, by norm_num⟩) = 0 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans (triOff_206 j hji)
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms j) (Zcodes ⟨207, by norm_num⟩) = 0 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans (triOff_207 j hji)
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms j) (Zcodes ⟨208, by norm_num⟩) = 0 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans (triOff_208 j hji)
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms j) (Zcodes ⟨209, by norm_num⟩) = 0 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans (triOff_209 j hji)
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms j) (Zcodes ⟨210, by norm_num⟩) = 0 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans (triOff_210 j hji)
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms j) (Zcodes ⟨211, by norm_num⟩) = 0 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans (triOff_211 j hji)
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms j) (Zcodes ⟨212, by norm_num⟩) = 0 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans (triOff_212 j hji)
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms j) (Zcodes ⟨213, by norm_num⟩) = 0 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans (triOff_213 j hji)
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms j) (Zcodes ⟨214, by norm_num⟩) = 0 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans (triOff_214 j hji)
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms j) (Zcodes ⟨215, by norm_num⟩) = 0 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans (triOff_215 j hji)
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms j) (Zcodes ⟨216, by norm_num⟩) = 0 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans (triOff_216 j hji)
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms j) (Zcodes ⟨217, by norm_num⟩) = 0 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans (triOff_217 j hji)
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms j) (Zcodes ⟨218, by norm_num⟩) = 0 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans (triOff_218 j hji)
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms j) (Zcodes ⟨219, by norm_num⟩) = 0 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans (triOff_219 j hji)
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms j) (Zcodes ⟨220, by norm_num⟩) = 0 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans (triOff_220 j hji)
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms j) (Zcodes ⟨221, by norm_num⟩) = 0 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans (triOff_221 j hji)
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms j) (Zcodes ⟨222, by norm_num⟩) = 0 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans (triOff_222 j hji)
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms j) (Zcodes ⟨223, by norm_num⟩) = 0 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans (triOff_223 j hji)
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms j) (Zcodes ⟨224, by norm_num⟩) = 0 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans (triOff_224 j hji)
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms j) (Zcodes ⟨225, by norm_num⟩) = 0 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans (triOff_225 j hji)
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms j) (Zcodes ⟨226, by norm_num⟩) = 0 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans (triOff_226 j hji)
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms j) (Zcodes ⟨227, by norm_num⟩) = 0 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans (triOff_227 j hji)
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms j) (Zcodes ⟨228, by norm_num⟩) = 0 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans (triOff_228 j hji)
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms j) (Zcodes ⟨229, by norm_num⟩) = 0 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans (triOff_229 j hji)
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms j) (Zcodes ⟨230, by norm_num⟩) = 0 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans (triOff_230 j hji)
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms j) (Zcodes ⟨231, by norm_num⟩) = 0 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans (triOff_231 j hji)
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms j) (Zcodes ⟨232, by norm_num⟩) = 0 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans (triOff_232 j hji)
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms j) (Zcodes ⟨233, by norm_num⟩) = 0 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans (triOff_233 j hji)
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms j) (Zcodes ⟨234, by norm_num⟩) = 0 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans (triOff_234 j hji)
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms j) (Zcodes ⟨235, by norm_num⟩) = 0 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans (triOff_235 j hji)
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms j) (Zcodes ⟨236, by norm_num⟩) = 0 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans (triOff_236 j hji)
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms j) (Zcodes ⟨237, by norm_num⟩) = 0 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans (triOff_237 j hji)
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms j) (Zcodes ⟨238, by norm_num⟩) = 0 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans (triOff_238 j hji)
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms j) (Zcodes ⟨239, by norm_num⟩) = 0 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans (triOff_239 j hji)
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms j) (Zcodes ⟨240, by norm_num⟩) = 0 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans (triOff_240 j hji)
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms j) (Zcodes ⟨241, by norm_num⟩) = 0 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans (triOff_241 j hji)
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms j) (Zcodes ⟨242, by norm_num⟩) = 0 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans (triOff_242 j hji)
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms j) (Zcodes ⟨243, by norm_num⟩) = 0 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans (triOff_243 j hji)
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms j) (Zcodes ⟨244, by norm_num⟩) = 0 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans (triOff_244 j hji)
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms j) (Zcodes ⟨245, by norm_num⟩) = 0 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans (triOff_245 j hji)
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms j) (Zcodes ⟨246, by norm_num⟩) = 0 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans (triOff_246 j hji)
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms j) (Zcodes ⟨247, by norm_num⟩) = 0 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans (triOff_247 j hji)
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms j) (Zcodes ⟨248, by norm_num⟩) = 0 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans (triOff_248 j hji)
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms j) (Zcodes ⟨249, by norm_num⟩) = 0 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans (triOff_249 j hji)
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl
  · have hval : evalTerms (psiTerms j) (Zcodes ⟨250, by norm_num⟩) = 0 := by
      exact (evalDTerms_fastPsiTerms _ _).symm.trans (triOff_250 j hji)
    unfold psi Ztuple
    rw [formOfTerms_apply_coded, hval]
    rfl

lemma linearIndependent_evAt_Z : LinearIndependent F3 (fun i => evAt (Ztuple i)) :=
  linearIndependent_evAt_of_triangular Ztuple psi psi_diag (fun i j h => psi_off j i h)

lemma evAt_Z_mem_Ef (i : Fin 251) : evAt (Ztuple i) ∈ Ef (coeffP4 α) :=
  Submodule.subset_span ⟨⟨Ztuple i, evalMap_Z_zero i⟩, rfl⟩

/-- The independent zero evaluations give the required lower rank bound. -/
theorem lower_finrank_Ef : 251 ≤ finrank F3 (Ef (coeffP4 α)) := by
  have hspan : finrank F3 (Submodule.span F3 (Set.range (fun i : Fin 251 => evAt (Ztuple i)))) = 251 := by
    rw [finrank_span_eq_card linearIndependent_evAt_Z]
    exact Fintype.card_fin 251
  have hmono : Submodule.span F3 (Set.range (fun i : Fin 251 => evAt (Ztuple i))) ≤ Ef (coeffP4 α) := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact evAt_Z_mem_Ef i
  rw [← hspan]
  exact Submodule.finrank_mono hmono

end Zpd.FzpdM2.ExamplesF3.FS3.Lower
