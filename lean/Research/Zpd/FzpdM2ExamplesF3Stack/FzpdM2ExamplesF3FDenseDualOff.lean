import FzpdM2ExamplesF3FDenseDualRows0
import FzpdM2ExamplesF3FDenseDualRows1
import FzpdM2ExamplesF3FDenseDualRows2
import FzpdM2ExamplesF3FDenseDualRows3
import FzpdM2ExamplesF3FDenseDualRows4
import FzpdM2ExamplesF3FDenseDualRows5
import FzpdM2ExamplesF3FDenseDualRows6
import FzpdM2ExamplesF3FDenseDualRows7
import FzpdM2ExamplesF3FDenseDualDef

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

/-- Every zero tuple passes the dense-prefix check. -/
lemma dualRow_true (i : Fin N) : dualCheckRow i = true := by
  change Fin 251 at i
  fin_cases i
  · exact dualRow_0
  · exact dualRow_1
  · exact dualRow_2
  · exact dualRow_3
  · exact dualRow_4
  · exact dualRow_5
  · exact dualRow_6
  · exact dualRow_7
  · exact dualRow_8
  · exact dualRow_9
  · exact dualRow_10
  · exact dualRow_11
  · exact dualRow_12
  · exact dualRow_13
  · exact dualRow_14
  · exact dualRow_15
  · exact dualRow_16
  · exact dualRow_17
  · exact dualRow_18
  · exact dualRow_19
  · exact dualRow_20
  · exact dualRow_21
  · exact dualRow_22
  · exact dualRow_23
  · exact dualRow_24
  · exact dualRow_25
  · exact dualRow_26
  · exact dualRow_27
  · exact dualRow_28
  · exact dualRow_29
  · exact dualRow_30
  · exact dualRow_31
  · exact dualRow_32
  · exact dualRow_33
  · exact dualRow_34
  · exact dualRow_35
  · exact dualRow_36
  · exact dualRow_37
  · exact dualRow_38
  · exact dualRow_39
  · exact dualRow_40
  · exact dualRow_41
  · exact dualRow_42
  · exact dualRow_43
  · exact dualRow_44
  · exact dualRow_45
  · exact dualRow_46
  · exact dualRow_47
  · exact dualRow_48
  · exact dualRow_49
  · exact dualRow_50
  · exact dualRow_51
  · exact dualRow_52
  · exact dualRow_53
  · exact dualRow_54
  · exact dualRow_55
  · exact dualRow_56
  · exact dualRow_57
  · exact dualRow_58
  · exact dualRow_59
  · exact dualRow_60
  · exact dualRow_61
  · exact dualRow_62
  · exact dualRow_63
  · exact dualRow_64
  · exact dualRow_65
  · exact dualRow_66
  · exact dualRow_67
  · exact dualRow_68
  · exact dualRow_69
  · exact dualRow_70
  · exact dualRow_71
  · exact dualRow_72
  · exact dualRow_73
  · exact dualRow_74
  · exact dualRow_75
  · exact dualRow_76
  · exact dualRow_77
  · exact dualRow_78
  · exact dualRow_79
  · exact dualRow_80
  · exact dualRow_81
  · exact dualRow_82
  · exact dualRow_83
  · exact dualRow_84
  · exact dualRow_85
  · exact dualRow_86
  · exact dualRow_87
  · exact dualRow_88
  · exact dualRow_89
  · exact dualRow_90
  · exact dualRow_91
  · exact dualRow_92
  · exact dualRow_93
  · exact dualRow_94
  · exact dualRow_95
  · exact dualRow_96
  · exact dualRow_97
  · exact dualRow_98
  · exact dualRow_99
  · exact dualRow_100
  · exact dualRow_101
  · exact dualRow_102
  · exact dualRow_103
  · exact dualRow_104
  · exact dualRow_105
  · exact dualRow_106
  · exact dualRow_107
  · exact dualRow_108
  · exact dualRow_109
  · exact dualRow_110
  · exact dualRow_111
  · exact dualRow_112
  · exact dualRow_113
  · exact dualRow_114
  · exact dualRow_115
  · exact dualRow_116
  · exact dualRow_117
  · exact dualRow_118
  · exact dualRow_119
  · exact dualRow_120
  · exact dualRow_121
  · exact dualRow_122
  · exact dualRow_123
  · exact dualRow_124
  · exact dualRow_125
  · exact dualRow_126
  · exact dualRow_127
  · exact dualRow_128
  · exact dualRow_129
  · exact dualRow_130
  · exact dualRow_131
  · exact dualRow_132
  · exact dualRow_133
  · exact dualRow_134
  · exact dualRow_135
  · exact dualRow_136
  · exact dualRow_137
  · exact dualRow_138
  · exact dualRow_139
  · exact dualRow_140
  · exact dualRow_141
  · exact dualRow_142
  · exact dualRow_143
  · exact dualRow_144
  · exact dualRow_145
  · exact dualRow_146
  · exact dualRow_147
  · exact dualRow_148
  · exact dualRow_149
  · exact dualRow_150
  · exact dualRow_151
  · exact dualRow_152
  · exact dualRow_153
  · exact dualRow_154
  · exact dualRow_155
  · exact dualRow_156
  · exact dualRow_157
  · exact dualRow_158
  · exact dualRow_159
  · exact dualRow_160
  · exact dualRow_161
  · exact dualRow_162
  · exact dualRow_163
  · exact dualRow_164
  · exact dualRow_165
  · exact dualRow_166
  · exact dualRow_167
  · exact dualRow_168
  · exact dualRow_169
  · exact dualRow_170
  · exact dualRow_171
  · exact dualRow_172
  · exact dualRow_173
  · exact dualRow_174
  · exact dualRow_175
  · exact dualRow_176
  · exact dualRow_177
  · exact dualRow_178
  · exact dualRow_179
  · exact dualRow_180
  · exact dualRow_181
  · exact dualRow_182
  · exact dualRow_183
  · exact dualRow_184
  · exact dualRow_185
  · exact dualRow_186
  · exact dualRow_187
  · exact dualRow_188
  · exact dualRow_189
  · exact dualRow_190
  · exact dualRow_191
  · exact dualRow_192
  · exact dualRow_193
  · exact dualRow_194
  · exact dualRow_195
  · exact dualRow_196
  · exact dualRow_197
  · exact dualRow_198
  · exact dualRow_199
  · exact dualRow_200
  · exact dualRow_201
  · exact dualRow_202
  · exact dualRow_203
  · exact dualRow_204
  · exact dualRow_205
  · exact dualRow_206
  · exact dualRow_207
  · exact dualRow_208
  · exact dualRow_209
  · exact dualRow_210
  · exact dualRow_211
  · exact dualRow_212
  · exact dualRow_213
  · exact dualRow_214
  · exact dualRow_215
  · exact dualRow_216
  · exact dualRow_217
  · exact dualRow_218
  · exact dualRow_219
  · exact dualRow_220
  · exact dualRow_221
  · exact dualRow_222
  · exact dualRow_223
  · exact dualRow_224
  · exact dualRow_225
  · exact dualRow_226
  · exact dualRow_227
  · exact dualRow_228
  · exact dualRow_229
  · exact dualRow_230
  · exact dualRow_231
  · exact dualRow_232
  · exact dualRow_233
  · exact dualRow_234
  · exact dualRow_235
  · exact dualRow_236
  · exact dualRow_237
  · exact dualRow_238
  · exact dualRow_239
  · exact dualRow_240
  · exact dualRow_241
  · exact dualRow_242
  · exact dualRow_243
  · exact dualRow_244
  · exact dualRow_245
  · exact dualRow_246
  · exact dualRow_247
  · exact dualRow_248
  · exact dualRow_249
  · exact dualRow_250
/-- Dense triangular form 0 vanishes on every later zero tuple. -/
lemma off_0 (i : Fin N) (hji : ⟨0, by norm_num [N]⟩ < i) :
    psi ⟨0, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hD := evalDTerms_eq_zero_of_dualRow hji (by norm_num) (dualRow_true i)
  have hval : evalTerms (psiTerms ⟨0, by norm_num [N]⟩) (Zcodes i) = 0 := by
    exact (evalDTerms_fastPsiTerms _ _).symm.trans hD
  change formOfTerms (psiTerms ⟨0, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

/-- Dense triangular form 1 vanishes on every later zero tuple. -/
lemma off_1 (i : Fin N) (hji : ⟨1, by norm_num [N]⟩ < i) :
    psi ⟨1, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hD := evalDTerms_eq_zero_of_dualRow hji (by norm_num) (dualRow_true i)
  have hval : evalTerms (psiTerms ⟨1, by norm_num [N]⟩) (Zcodes i) = 0 := by
    exact (evalDTerms_fastPsiTerms _ _).symm.trans hD
  change formOfTerms (psiTerms ⟨1, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

/-- Dense triangular form 2 vanishes on every later zero tuple. -/
lemma off_2 (i : Fin N) (hji : ⟨2, by norm_num [N]⟩ < i) :
    psi ⟨2, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hD := evalDTerms_eq_zero_of_dualRow hji (by norm_num) (dualRow_true i)
  have hval : evalTerms (psiTerms ⟨2, by norm_num [N]⟩) (Zcodes i) = 0 := by
    exact (evalDTerms_fastPsiTerms _ _).symm.trans hD
  change formOfTerms (psiTerms ⟨2, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

/-- Dense triangular form 3 vanishes on every later zero tuple. -/
lemma off_3 (i : Fin N) (hji : ⟨3, by norm_num [N]⟩ < i) :
    psi ⟨3, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hD := evalDTerms_eq_zero_of_dualRow hji (by norm_num) (dualRow_true i)
  have hval : evalTerms (psiTerms ⟨3, by norm_num [N]⟩) (Zcodes i) = 0 := by
    exact (evalDTerms_fastPsiTerms _ _).symm.trans hD
  change formOfTerms (psiTerms ⟨3, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

/-- Dense triangular form 4 vanishes on every later zero tuple. -/
lemma off_4 (i : Fin N) (hji : ⟨4, by norm_num [N]⟩ < i) :
    psi ⟨4, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hD := evalDTerms_eq_zero_of_dualRow hji (by norm_num) (dualRow_true i)
  have hval : evalTerms (psiTerms ⟨4, by norm_num [N]⟩) (Zcodes i) = 0 := by
    exact (evalDTerms_fastPsiTerms _ _).symm.trans hD
  change formOfTerms (psiTerms ⟨4, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

/-- Dense triangular form 5 vanishes on every later zero tuple. -/
lemma off_5 (i : Fin N) (hji : ⟨5, by norm_num [N]⟩ < i) :
    psi ⟨5, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hD := evalDTerms_eq_zero_of_dualRow hji (by norm_num) (dualRow_true i)
  have hval : evalTerms (psiTerms ⟨5, by norm_num [N]⟩) (Zcodes i) = 0 := by
    exact (evalDTerms_fastPsiTerms _ _).symm.trans hD
  change formOfTerms (psiTerms ⟨5, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

/-- Dense triangular form 6 vanishes on every later zero tuple. -/
lemma off_6 (i : Fin N) (hji : ⟨6, by norm_num [N]⟩ < i) :
    psi ⟨6, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hD := evalDTerms_eq_zero_of_dualRow hji (by norm_num) (dualRow_true i)
  have hval : evalTerms (psiTerms ⟨6, by norm_num [N]⟩) (Zcodes i) = 0 := by
    exact (evalDTerms_fastPsiTerms _ _).symm.trans hD
  change formOfTerms (psiTerms ⟨6, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

/-- Dense triangular form 7 vanishes on every later zero tuple. -/
lemma off_7 (i : Fin N) (hji : ⟨7, by norm_num [N]⟩ < i) :
    psi ⟨7, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hD := evalDTerms_eq_zero_of_dualRow hji (by norm_num) (dualRow_true i)
  have hval : evalTerms (psiTerms ⟨7, by norm_num [N]⟩) (Zcodes i) = 0 := by
    exact (evalDTerms_fastPsiTerms _ _).symm.trans hD
  change formOfTerms (psiTerms ⟨7, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

/-- Dense triangular form 8 vanishes on every later zero tuple. -/
lemma off_8 (i : Fin N) (hji : ⟨8, by norm_num [N]⟩ < i) :
    psi ⟨8, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hD := evalDTerms_eq_zero_of_dualRow hji (by norm_num) (dualRow_true i)
  have hval : evalTerms (psiTerms ⟨8, by norm_num [N]⟩) (Zcodes i) = 0 := by
    exact (evalDTerms_fastPsiTerms _ _).symm.trans hD
  change formOfTerms (psiTerms ⟨8, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

/-- Dense triangular form 9 vanishes on every later zero tuple. -/
lemma off_9 (i : Fin N) (hji : ⟨9, by norm_num [N]⟩ < i) :
    psi ⟨9, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hD := evalDTerms_eq_zero_of_dualRow hji (by norm_num) (dualRow_true i)
  have hval : evalTerms (psiTerms ⟨9, by norm_num [N]⟩) (Zcodes i) = 0 := by
    exact (evalDTerms_fastPsiTerms _ _).symm.trans hD
  change formOfTerms (psiTerms ⟨9, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

/-- Dense triangular form 10 vanishes on every later zero tuple. -/
lemma off_10 (i : Fin N) (hji : ⟨10, by norm_num [N]⟩ < i) :
    psi ⟨10, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hD := evalDTerms_eq_zero_of_dualRow hji (by norm_num) (dualRow_true i)
  have hval : evalTerms (psiTerms ⟨10, by norm_num [N]⟩) (Zcodes i) = 0 := by
    exact (evalDTerms_fastPsiTerms _ _).symm.trans hD
  change formOfTerms (psiTerms ⟨10, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

/-- Dense triangular form 11 vanishes on every later zero tuple. -/
lemma off_11 (i : Fin N) (hji : ⟨11, by norm_num [N]⟩ < i) :
    psi ⟨11, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hD := evalDTerms_eq_zero_of_dualRow hji (by norm_num) (dualRow_true i)
  have hval : evalTerms (psiTerms ⟨11, by norm_num [N]⟩) (Zcodes i) = 0 := by
    exact (evalDTerms_fastPsiTerms _ _).symm.trans hD
  change formOfTerms (psiTerms ⟨11, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

/-- Dense triangular form 12 vanishes on every later zero tuple. -/
lemma off_12 (i : Fin N) (hji : ⟨12, by norm_num [N]⟩ < i) :
    psi ⟨12, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hD := evalDTerms_eq_zero_of_dualRow hji (by norm_num) (dualRow_true i)
  have hval : evalTerms (psiTerms ⟨12, by norm_num [N]⟩) (Zcodes i) = 0 := by
    exact (evalDTerms_fastPsiTerms _ _).symm.trans hD
  change formOfTerms (psiTerms ⟨12, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

/-- Dense triangular form 13 vanishes on every later zero tuple. -/
lemma off_13 (i : Fin N) (hji : ⟨13, by norm_num [N]⟩ < i) :
    psi ⟨13, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hD := evalDTerms_eq_zero_of_dualRow hji (by norm_num) (dualRow_true i)
  have hval : evalTerms (psiTerms ⟨13, by norm_num [N]⟩) (Zcodes i) = 0 := by
    exact (evalDTerms_fastPsiTerms _ _).symm.trans hD
  change formOfTerms (psiTerms ⟨13, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

/-- Dense triangular form 14 vanishes on every later zero tuple. -/
lemma off_14 (i : Fin N) (hji : ⟨14, by norm_num [N]⟩ < i) :
    psi ⟨14, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hD := evalDTerms_eq_zero_of_dualRow hji (by norm_num) (dualRow_true i)
  have hval : evalTerms (psiTerms ⟨14, by norm_num [N]⟩) (Zcodes i) = 0 := by
    exact (evalDTerms_fastPsiTerms _ _).symm.trans hD
  change formOfTerms (psiTerms ⟨14, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

/-- Dense triangular form 15 vanishes on every later zero tuple. -/
lemma off_15 (i : Fin N) (hji : ⟨15, by norm_num [N]⟩ < i) :
    psi ⟨15, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hD := evalDTerms_eq_zero_of_dualRow hji (by norm_num) (dualRow_true i)
  have hval : evalTerms (psiTerms ⟨15, by norm_num [N]⟩) (Zcodes i) = 0 := by
    exact (evalDTerms_fastPsiTerms _ _).symm.trans hD
  change formOfTerms (psiTerms ⟨15, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

/-- Dense triangular form 16 vanishes on every later zero tuple. -/
lemma off_16 (i : Fin N) (hji : ⟨16, by norm_num [N]⟩ < i) :
    psi ⟨16, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hD := evalDTerms_eq_zero_of_dualRow hji (by norm_num) (dualRow_true i)
  have hval : evalTerms (psiTerms ⟨16, by norm_num [N]⟩) (Zcodes i) = 0 := by
    exact (evalDTerms_fastPsiTerms _ _).symm.trans hD
  change formOfTerms (psiTerms ⟨16, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

/-- Dense triangular form 17 vanishes on every later zero tuple. -/
lemma off_17 (i : Fin N) (hji : ⟨17, by norm_num [N]⟩ < i) :
    psi ⟨17, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hD := evalDTerms_eq_zero_of_dualRow hji (by norm_num) (dualRow_true i)
  have hval : evalTerms (psiTerms ⟨17, by norm_num [N]⟩) (Zcodes i) = 0 := by
    exact (evalDTerms_fastPsiTerms _ _).symm.trans hD
  change formOfTerms (psiTerms ⟨17, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

/-- Dense triangular form 18 vanishes on every later zero tuple. -/
lemma off_18 (i : Fin N) (hji : ⟨18, by norm_num [N]⟩ < i) :
    psi ⟨18, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hD := evalDTerms_eq_zero_of_dualRow hji (by norm_num) (dualRow_true i)
  have hval : evalTerms (psiTerms ⟨18, by norm_num [N]⟩) (Zcodes i) = 0 := by
    exact (evalDTerms_fastPsiTerms _ _).symm.trans hD
  change formOfTerms (psiTerms ⟨18, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

/-- Dense triangular form 19 vanishes on every later zero tuple. -/
lemma off_19 (i : Fin N) (hji : ⟨19, by norm_num [N]⟩ < i) :
    psi ⟨19, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hD := evalDTerms_eq_zero_of_dualRow hji (by norm_num) (dualRow_true i)
  have hval : evalTerms (psiTerms ⟨19, by norm_num [N]⟩) (Zcodes i) = 0 := by
    exact (evalDTerms_fastPsiTerms _ _).symm.trans hD
  change formOfTerms (psiTerms ⟨19, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

/-- Dense triangular form 20 vanishes on every later zero tuple. -/
lemma off_20 (i : Fin N) (hji : ⟨20, by norm_num [N]⟩ < i) :
    psi ⟨20, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hD := evalDTerms_eq_zero_of_dualRow hji (by norm_num) (dualRow_true i)
  have hval : evalTerms (psiTerms ⟨20, by norm_num [N]⟩) (Zcodes i) = 0 := by
    exact (evalDTerms_fastPsiTerms _ _).symm.trans hD
  change formOfTerms (psiTerms ⟨20, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

/-- Dense triangular form 21 vanishes on every later zero tuple. -/
lemma off_21 (i : Fin N) (hji : ⟨21, by norm_num [N]⟩ < i) :
    psi ⟨21, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hD := evalDTerms_eq_zero_of_dualRow hji (by norm_num) (dualRow_true i)
  have hval : evalTerms (psiTerms ⟨21, by norm_num [N]⟩) (Zcodes i) = 0 := by
    exact (evalDTerms_fastPsiTerms _ _).symm.trans hD
  change formOfTerms (psiTerms ⟨21, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

/-- Dense triangular form 22 vanishes on every later zero tuple. -/
lemma off_22 (i : Fin N) (hji : ⟨22, by norm_num [N]⟩ < i) :
    psi ⟨22, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hD := evalDTerms_eq_zero_of_dualRow hji (by norm_num) (dualRow_true i)
  have hval : evalTerms (psiTerms ⟨22, by norm_num [N]⟩) (Zcodes i) = 0 := by
    exact (evalDTerms_fastPsiTerms _ _).symm.trans hD
  change formOfTerms (psiTerms ⟨22, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

/-- Dense triangular form 23 vanishes on every later zero tuple. -/
lemma off_23 (i : Fin N) (hji : ⟨23, by norm_num [N]⟩ < i) :
    psi ⟨23, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hD := evalDTerms_eq_zero_of_dualRow hji (by norm_num) (dualRow_true i)
  have hval : evalTerms (psiTerms ⟨23, by norm_num [N]⟩) (Zcodes i) = 0 := by
    exact (evalDTerms_fastPsiTerms _ _).symm.trans hD
  change formOfTerms (psiTerms ⟨23, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

/-- Dense triangular form 24 vanishes on every later zero tuple. -/
lemma off_24 (i : Fin N) (hji : ⟨24, by norm_num [N]⟩ < i) :
    psi ⟨24, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hD := evalDTerms_eq_zero_of_dualRow hji (by norm_num) (dualRow_true i)
  have hval : evalTerms (psiTerms ⟨24, by norm_num [N]⟩) (Zcodes i) = 0 := by
    exact (evalDTerms_fastPsiTerms _ _).symm.trans hD
  change formOfTerms (psiTerms ⟨24, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

/-- Dense triangular form 25 vanishes on every later zero tuple. -/
lemma off_25 (i : Fin N) (hji : ⟨25, by norm_num [N]⟩ < i) :
    psi ⟨25, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hD := evalDTerms_eq_zero_of_dualRow hji (by norm_num) (dualRow_true i)
  have hval : evalTerms (psiTerms ⟨25, by norm_num [N]⟩) (Zcodes i) = 0 := by
    exact (evalDTerms_fastPsiTerms _ _).symm.trans hD
  change formOfTerms (psiTerms ⟨25, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

/-- Dense triangular form 26 vanishes on every later zero tuple. -/
lemma off_26 (i : Fin N) (hji : ⟨26, by norm_num [N]⟩ < i) :
    psi ⟨26, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hD := evalDTerms_eq_zero_of_dualRow hji (by norm_num) (dualRow_true i)
  have hval : evalTerms (psiTerms ⟨26, by norm_num [N]⟩) (Zcodes i) = 0 := by
    exact (evalDTerms_fastPsiTerms _ _).symm.trans hD
  change formOfTerms (psiTerms ⟨26, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

/-- Dense triangular form 27 vanishes on every later zero tuple. -/
lemma off_27 (i : Fin N) (hji : ⟨27, by norm_num [N]⟩ < i) :
    psi ⟨27, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hD := evalDTerms_eq_zero_of_dualRow hji (by norm_num) (dualRow_true i)
  have hval : evalTerms (psiTerms ⟨27, by norm_num [N]⟩) (Zcodes i) = 0 := by
    exact (evalDTerms_fastPsiTerms _ _).symm.trans hD
  change formOfTerms (psiTerms ⟨27, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

/-- Dense triangular form 28 vanishes on every later zero tuple. -/
lemma off_28 (i : Fin N) (hji : ⟨28, by norm_num [N]⟩ < i) :
    psi ⟨28, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hD := evalDTerms_eq_zero_of_dualRow hji (by norm_num) (dualRow_true i)
  have hval : evalTerms (psiTerms ⟨28, by norm_num [N]⟩) (Zcodes i) = 0 := by
    exact (evalDTerms_fastPsiTerms _ _).symm.trans hD
  change formOfTerms (psiTerms ⟨28, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

/-- Dense triangular form 29 vanishes on every later zero tuple. -/
lemma off_29 (i : Fin N) (hji : ⟨29, by norm_num [N]⟩ < i) :
    psi ⟨29, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hD := evalDTerms_eq_zero_of_dualRow hji (by norm_num) (dualRow_true i)
  have hval : evalTerms (psiTerms ⟨29, by norm_num [N]⟩) (Zcodes i) = 0 := by
    exact (evalDTerms_fastPsiTerms _ _).symm.trans hD
  change formOfTerms (psiTerms ⟨29, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

/-- Dense triangular form 30 vanishes on every later zero tuple. -/
lemma off_30 (i : Fin N) (hji : ⟨30, by norm_num [N]⟩ < i) :
    psi ⟨30, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hD := evalDTerms_eq_zero_of_dualRow hji (by norm_num) (dualRow_true i)
  have hval : evalTerms (psiTerms ⟨30, by norm_num [N]⟩) (Zcodes i) = 0 := by
    exact (evalDTerms_fastPsiTerms _ _).symm.trans hD
  change formOfTerms (psiTerms ⟨30, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

/-- Dense triangular form 31 vanishes on every later zero tuple. -/
lemma off_31 (i : Fin N) (hji : ⟨31, by norm_num [N]⟩ < i) :
    psi ⟨31, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hD := evalDTerms_eq_zero_of_dualRow hji (by norm_num) (dualRow_true i)
  have hval : evalTerms (psiTerms ⟨31, by norm_num [N]⟩) (Zcodes i) = 0 := by
    exact (evalDTerms_fastPsiTerms _ _).symm.trans hD
  change formOfTerms (psiTerms ⟨31, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

end Zpd.FzpdM2.ExamplesF3.FDense
