import Research.Zpd.FzpdM2ExamplesF3FCDualRows0
import Research.Zpd.FzpdM2ExamplesF3FCDualRows1
import Research.Zpd.FzpdM2ExamplesF3FCDualRows2
import Research.Zpd.FzpdM2ExamplesF3FCDualRows3
import Research.Zpd.FzpdM2ExamplesF3FCDualRows4
import Research.Zpd.FzpdM2ExamplesF3FCDualRows5
import Research.Zpd.FzpdM2ExamplesF3FCDualRows6
import Research.Zpd.FzpdM2ExamplesF3FCDualRows7
import Research.Zpd.FzpdM2ExamplesF3FCDualRows8
import Research.Zpd.FzpdM2ExamplesF3FCDualRows9
import Research.Zpd.FzpdM2ExamplesF3FCDualRows10
import Research.Zpd.FzpdM2ExamplesF3FCDualRows11
import Research.Zpd.FzpdM2ExamplesF3FCDualRows12
import Research.Zpd.FzpdM2ExamplesF3FCDualRows13
import Research.Zpd.FzpdM2ExamplesF3FCDualRows14
import Research.Zpd.FzpdM2ExamplesF3FCDualRows15
import Research.Zpd.FzpdM2ExamplesF3FCDualOff
import Research.Zpd.FzpdM2ExamplesF3FCPure0
import Research.Zpd.FzpdM2ExamplesF3FCPure1
import Research.Zpd.FzpdM2ExamplesF3FCPure2
import Research.Zpd.FzpdM2ExamplesF3FCPure3
import Research.Zpd.FzpdM2ExamplesF3FCPure4
import Research.Zpd.FzpdM2ExamplesF3FCPure5
import Research.Zpd.FzpdM2ExamplesF3FCPure6
import Research.Zpd.FzpdM2ExamplesF3FCDiags
import Research.Zpd.FzpdM2ExamplesF3FCZero

/-!
# Triangular independence for fC

This module proves independence of the 251 evaluation functionals.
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

lemma psi_off (j i : Fin N) (hji : j < i) : psi j (Ztuple i) = 0 := by
  change Fin 251 at j
  fin_cases j
  · exact off_0 i hji
  · exact off_1 i hji
  · exact off_2 i hji
  · exact off_3 i hji
  · exact off_4 i hji
  · exact off_5 i hji
  · exact off_6 i hji
  · exact off_7 i hji
  · exact off_8 i hji
  · exact off_9 i hji
  · exact off_10 i hji
  · exact off_11 i hji
  · exact off_12 i hji
  · exact off_13 i hji
  · exact off_14 i hji
  · exact off_15 i hji
  · exact off_16 i hji
  · exact off_17 i hji
  · exact off_18 i hji
  · exact off_19 i hji
  · exact off_20 i hji
  · exact off_21 i hji
  · exact off_22 i hji
  · exact off_23 i hji
  · exact off_24 i hji
  · exact off_25 i hji
  · exact off_26 i hji
  · exact off_27 i hji
  · exact off_28 i hji
  · exact off_29 i hji
  · exact off_30 i hji
  · exact off_31 i hji
  · exact off_32 i hji
  · exact off_33 i hji
  · exact off_34 i hji
  · exact off_35 i hji
  · exact off_36 i hji
  · exact off_37 i hji
  · exact off_38 i hji
  · exact off_39 i hji
  · exact off_40 i hji
  · exact off_41 i hji
  · exact off_42 i hji
  · exact off_43 i hji
  · exact off_44 i hji
  · exact off_45 i hji
  · exact off_46 i hji
  · exact off_47 i hji
  · exact off_48 i hji
  · exact off_49 i hji
  · exact off_50 i hji
  · exact off_51 i hji
  · exact off_52 i hji
  · exact off_53 i hji
  · exact off_54 i hji
  · exact off_55 i hji
  · exact off_56 i hji
  · exact off_57 i hji
  · exact off_58 i hji
  · exact off_59 i hji
  · exact off_60 i hji
  · exact off_61 i hji
  · exact off_62 i hji
  · exact off_63 i hji
  · exact off_64 i hji
  · exact off_65 i hji
  · exact off_66 i hji
  · exact off_67 i hji
  · exact off_68 i hji
  · exact off_69 i hji
  · exact off_70 i hji
  · exact off_71 i hji
  · exact off_72 i hji
  · exact off_73 i hji
  · exact off_74 i hji
  · exact off_75 i hji
  · exact off_76 i hji
  · exact off_77 i hji
  · exact off_78 i hji
  · exact off_79 i hji
  · exact off_80 i hji
  · exact off_81 i hji
  · exact off_82 i hji
  · exact off_83 i hji
  · exact off_84 i hji
  · exact off_85 i hji
  · exact off_86 i hji
  · exact off_87 i hji
  · exact off_88 i hji
  · exact off_89 i hji
  · exact off_90 i hji
  · exact off_91 i hji
  · exact off_92 i hji
  · exact off_93 i hji
  · exact off_94 i hji
  · exact off_95 i hji
  · exact off_96 i hji
  · exact off_97 i hji
  · exact off_98 i hji
  · exact off_99 i hji
  · exact off_100 i hji
  · exact off_101 i hji
  · exact off_102 i hji
  · exact off_103 i hji
  · exact off_104 i hji
  · exact off_105 i hji
  · exact off_106 i hji
  · exact off_107 i hji
  · exact off_108 i hji
  · exact off_109 i hji
  · exact off_110 i hji
  · exact off_111 i hji
  · exact off_112 i hji
  · exact off_113 i hji
  · exact off_114 i hji
  · exact off_115 i hji
  · exact off_116 i hji
  · exact off_117 i hji
  · exact off_118 i hji
  · exact off_119 i hji
  · exact off_120 i hji
  · exact off_121 i hji
  · exact off_122 i hji
  · exact off_123 i hji
  · exact off_124 i hji
  · exact off_125 i hji
  · exact off_126 i hji
  · exact off_127 i hji
  · exact off_128 i hji
  · exact off_129 i hji
  · exact off_130 i hji
  · exact off_131 i hji
  · exact off_132 i hji
  · exact off_133 i hji
  · exact off_134 i hji
  · exact off_135 i hji
  · exact off_136 i hji
  · exact off_137 i hji
  · exact off_138 i hji
  · exact off_139 i hji
  · exact off_140 i hji
  · exact off_141 i hji
  · exact off_142 i hji
  · exact off_143 i hji
  · exact off_144 i hji
  · exact off_145 i hji
  · exact off_146 i hji
  · exact off_147 i hji
  · exact off_148 i hji
  · exact off_149 i hji
  · exact off_150 i hji
  · exact off_151 i hji
  · exact off_152 i hji
  · exact off_153 i hji
  · exact off_154 i hji
  · exact off_155 i hji
  · exact off_156 i hji
  · exact off_157 i hji
  · exact off_158 i hji
  · exact off_159 i hji
  · exact off_160 i hji
  · exact off_161 i hji
  · exact off_162 i hji
  · exact off_163 i hji
  · exact off_164 i hji
  · exact off_165 i hji
  · exact off_166 i hji
  · exact off_167 i hji
  · exact off_168 i hji
  · exact off_169 i hji
  · exact off_170 i hji
  · exact off_171 i hji
  · exact off_172 i hji
  · exact off_173 i hji
  · exact off_174 i hji
  · exact off_175 i hji
  · exact off_176 i hji
  · exact off_177 i hji
  · exact off_178 i hji
  · exact off_179 i hji
  · exact off_180 i hji
  · exact off_181 i hji
  · exact off_182 i hji
  · exact off_183 i hji
  · exact off_184 i hji
  · exact off_185 i hji
  · exact off_186 i hji
  · exact off_187 i hji
  · exact off_188 i hji
  · exact off_189 i hji
  · exact off_190 i hji
  · exact off_191 i hji
  · exact off_192 i hji
  · exact off_193 i hji
  · exact off_194 i hji
  · exact off_195 i hji
  · exact off_196 i hji
  · exact off_197 i hji
  · exact off_198 i hji
  · exact off_199 i hji
  · exact off_200 i hji
  · exact off_201 i hji
  · exact off_202 i hji
  · exact off_203 i hji
  · exact off_204 i hji
  · exact off_205 i hji
  · exact off_206 i hji
  · exact off_207 i hji
  · exact off_208 i hji
  · exact off_209 i hji
  · exact off_210 i hji
  · exact off_211 i hji
  · exact off_212 i hji
  · exact off_213 i hji
  · exact off_214 i hji
  · exact off_215 i hji
  · exact off_216 i hji
  · exact off_217 i hji
  · exact off_218 i hji
  · exact off_219 i hji
  · exact off_220 i hji
  · exact off_221 i hji
  · exact off_222 i hji
  · exact off_223 i hji
  · exact off_224 i hji
  · exact off_225 i hji
  · exact off_226 i hji
  · exact off_227 i hji
  · exact off_228 i hji
  · exact off_229 i hji
  · exact off_230 i hji
  · exact off_231 i hji
  · exact off_232 i hji
  · exact off_233 i hji
  · exact off_234 i hji
  · exact off_235 i hji
  · exact off_236 i hji
  · exact off_237 i hji
  · exact off_238 i hji
  · exact off_239 i hji
  · exact off_240 i hji
  · exact off_241 i hji
  · exact off_242 i hji
  · exact off_243 i hji
  · exact off_244 i hji
  · exact off_245 i hji
  · exact off_246 i hji
  · exact off_247 i hji
  · exact off_248 i hji
  · exact off_249 i hji
  · exact off_250 i hji

lemma linearIndependent_evAt_Z : LinearIndependent F3 (fun i => evAt (Ztuple i)) :=
  linearIndependent_evAt_of_triangular Ztuple psi psi_diag (fun i j h => psi_off j i h)

lemma evAt_Z_mem_Ef (i : Fin N) : evAt (Ztuple i) ∈ Ef (coeffP4 α) :=
  Submodule.subset_span ⟨⟨Ztuple i, evalMap_Z_zero i⟩, rfl⟩

end Zpd.FzpdM2.ExamplesF3.FC
