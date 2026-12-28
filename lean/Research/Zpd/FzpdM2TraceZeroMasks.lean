import Research.Zpd.FzpdM2ExactCountCertificates
import Research.Zpd.FzpdM2TraceExtension
import Research.Zpd.FzpdM2Cert4

/-!
# Binary quartic trace-zero reduction from the recorded negative masks

The source theorem `thm:f2-trace-zero` says that every negative binary
quartic coefficient vector has coefficient sum zero.  This module separates
the finite mask parity check from the semantic orbit-coverage assertion.
It does not prove that the recorded masks are negative or exhaustive.
-/

open scoped BigOperators

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2000000
set_option maxRecDepth 100000

namespace Zpd.FzpdM2.F2TraceZero

open Zpd.FzpdM2
open Zpd.FzpdM2.ExactCountCertificate

/-- A partition of the recorded census masks. -/
def negativeMasksChunk0 : List Nat := [
    0x3, 0x6, 0xf, 0x17, 0x1e, 0xc3, 0x79e, 0x1806, 0x2190, 0x30cf,
    0x5df7, 0x59ff, 0x5bef, 0x71ff, 0x73ef, 0x73fe, 0x67fe, 0x6dfd, 0x79fd, 0x7bfc,
    0xa28a, 0xa28f, 0xa2cb, 0xa2ce, 0xa38e, 0xa3cf, 0x6ffc, 0x77e7, 0xb2cf, 0xb38f,
    0xb3ce, 0xbe3f, 0xbe77, 0xbe9f, 0xf3fa, 0xbed7, 0xf9f9, 0xfbf8, 0x14530, 0x167be,
    0x159fd, 0x16dbd, 0x15df5, 0x15bed, 0x16fbc, 0x179bd, 0x15fe5
]

/-- A partition of the recorded census masks. -/
def negativeMasksChunk1 : List Nat := [
    0x1889d, 0x17bbc, 0x188d9, 0x1899c, 0x1999d, 0x19d3f, 0x19d77, 0x19d9f, 0x1c735, 0x1bc77,
    0x1bc9f, 0x1c8dd, 0x1d9dd, 0x1e7ba, 0x1dd2f, 0x1dd67, 0x1fc2f, 0x1edb9, 0x30c35, 0x30c71,
    0x30d34, 0x31d35, 0x30efb, 0x1efb8, 0x31ef9, 0x35d75, 0x35e79, 0x41f77, 0x43e77, 0x43e9f,
    0x43ed7, 0x44335, 0x459fe, 0x45f2f, 0x466fe, 0x45bee, 0x472fe, 0x46cfd, 0x478fd, 0x47e2f,
    0x47e67, 0x47e8f, 0x47ec7, 0x46efc, 0x47afc, 0x48330, 0x4a28e
]

/-- A partition of the recorded census masks. -/
def negativeMasksChunk2 : List Nat := [
    0x4a2ca, 0x4a38f, 0x4a3cb, 0x4b28f, 0x4b2cb, 0x4b38e, 0x4b3ca, 0x4c320, 0x4e4fb, 0x4e28a,
    0x4e2ce, 0x4ecf9, 0x4e38b, 0x4e3cf, 0x4e6fa, 0x4f0fb, 0x4eef8, 0x4f28b, 0x4f2cf, 0x4f2fa,
    0x4f38a, 0x4f3ce, 0x4f8f9, 0x4faf8, 0x4f5d6, 0x4f7c6, 0x5179c, 0x51d77, 0x51d9f, 0x52790,
    0x53c77, 0x53c9f, 0x55d2f, 0x559fc, 0x55d8f, 0x55df4, 0x566be, 0x55bec, 0x572be, 0x57c67,
    0x57c8f, 0x57cc7, 0x56ebc, 0x57abc, 0x5889c, 0x5899d, 0x589d9
]

/-- A partition of the recorded census masks. -/
def negativeMasksChunk3 : List Nat := [
    0x5989d, 0x598d9, 0x5999c, 0x599d8, 0x5c898, 0x5c8dc, 0x5c999, 0x5c9dd, 0x5d49c, 0x5d899,
    0x5d8dd, 0x5d998, 0x5d9dc, 0x5e4bb, 0x5ddd4, 0x5e30d, 0x5e30e, 0x5e310, 0x5e6ba, 0x5ecb9,
    0x5f2ba, 0x5f8b9, 0x5fab8, 0x5eeb8, 0x616fd, 0x61ef9, 0x61f3e, 0x61f76, 0x62626, 0x626ef,
    0x62727, 0x62763, 0x62eeb, 0x63627, 0x63663, 0x63e3e, 0x63e76, 0x63e9e, 0x63ed6, 0x63ee9,
    0x636ed, 0x63726, 0x63762, 0x6597e, 0x65b6e, 0x65e79, 0x65f2e
]

/-- A partition of the recorded census masks. -/
def negativeMasksChunk4 : List Nat := [
    0x66622, 0x65f66, 0x66666, 0x6666f, 0x666f6, 0x66723, 0x66cf5, 0x6674f, 0x66767, 0x672f6,
    0x6736e, 0x67576, 0x66e6b, 0x67623, 0x678f5, 0x66ef4, 0x67667, 0x67722, 0x66f4b, 0x67766,
    0x680e9, 0x684a5, 0x684ed, 0x67e2e, 0x67e66, 0x67e69, 0x67af4, 0x67e8e, 0x692fd, 0x69af9,
    0x6a2ef, 0x6a3cf, 0x6aaeb, 0x6b2ed, 0x6b3cd, 0x6bae9, 0x6da79, 0x6ecf1, 0x6e34f, 0x6ea6b,
    0x6eb4b, 0x6eef0, 0x6e6f2, 0x6f0f3, 0x6f8f1, 0x70d35, 0x70d71
]

/-- A partition of the recorded census masks. -/
def negativeMasksChunk5 : List Nat := [
    0x71c35, 0x71c71, 0x71d34, 0x71d70, 0x71d76, 0x71d9e, 0x73c76, 0x73c9e, 0x74c74, 0x74d31,
    0x74d75, 0x75c31, 0x75c75, 0x7597c, 0x75d2e, 0x75d30, 0x75d66, 0x75d74, 0x75d8e, 0x766b6,
    0x76cb5, 0x76eb4, 0x7ecb1, 0xc3a17, 0xc3ac6, 0xc3ac9, 0xc3acf, 0xc3ad7, 0xc3ad8, 0xc3ade,
    0xc3aeb, 0xc3aed, 0xc3afc, 0x7e6b2, 0xc7a8f, 0xc927a, 0xca2ce, 0xca38b, 0xcb2cf, 0xcb2d8,
    0xcb2de, 0xcb2f3, 0xcb2f5, 0xcacf9, 0xcb3da, 0xcc3f3, 0xcb8c3
]

/-- A partition of the recorded census masks. -/
def negativeMasksChunk6 : List Nat := [
    0xcb8c5, 0xcb8ca, 0xcb8cc, 0xcb8d2, 0xcb8d4, 0xcb8db, 0xcb8dd, 0xcb8e1, 0xcb8e7, 0xcb8e8,
    0xcb8ee, 0xcb8f0, 0xcb8f9, 0xce3b0, 0xcd9da, 0xcbacb, 0xcbacd, 0xcbad3, 0xcbad5, 0xcbada,
    0xcbadc, 0xcbae6, 0xcbae9, 0xcbaf1, 0xcbaf8, 0xd88dc, 0xd9899, 0xd98dd, 0xd8999, 0xd89dd,
    0xd9998, 0xd99dc, 0xdc89c, 0xdd89d, 0xdc8d8, 0xdd8d9, 0xdd99c, 0xdd9d8, 0xdc99d, 0xdc9d9,
    0xe1cf9, 0xe1b76, 0xe1b9e, 0xe38c6, 0xe38d1, 0xe38d8, 0xe38de
]

/-- A partition of the recorded census masks. -/
def negativeMasksChunk7 : List Nat := [
    0xe38f5, 0xe3a76, 0xe3a94, 0xe3a9e, 0xe3ace, 0xe3ad6, 0xe3ad9, 0xe3ae3, 0xe3ae5, 0xe3aea,
    0xe3af4, 0xe597a, 0xe4d5b, 0xe5c79, 0xe5b2e, 0xe5b6a, 0xe5b8e, 0xe79f0, 0xe6c6b, 0xe7a66,
    0xe7a8e, 0xe7ac6, 0xe6d4b, 0xebac3, 0xebac5, 0xebaca, 0xebad2, 0xebad4, 0xebaf0, 0xebce1,
    0xedb4a, 0xf2cb5, 0xf1c75, 0xf4d35, 0xf4d71, 0xf1d74, 0x146e6b, 0x147e2b, 0x14ab2c, 0x14bae9,
    0x1588dc, 0x159899, 0x158999, 0x1589dd, 0x159998, 0x1599dc, 0x15c89c
]

/-- A partition of the recorded census masks. -/
def negativeMasksChunk8 : List Nat := [
    0x15c8d8, 0x15d89d, 0x15d8b9, 0x15d8d9, 0x15c99d, 0x15d9d8, 0x15dab8, 0x1758b5, 0x175ab4, 0x17a366,
    0x17a38e, 0x189999, 0x1899f9, 0x18ba9b, 0x18bad3, 0x18db2b, 0x18db8b, 0x19899c, 0x1998d8, 0x198db9,
    0x1998f9, 0x19999b, 0x19999d, 0x1999a1, 0x1999a7, 0x1999ae, 0x1999b6, 0x1999b9, 0x199b8b, 0x199b8d,
    0x199b95, 0x199b9a, 0x199b9c, 0x199ba6, 0x199bb8, 0x19d879, 0x19e862, 0x1a2726, 0x1a3662, 0x1a3727,
    0x1a3763, 0x1a5b2b, 0x1a6623, 0x1a7723, 0x1b1d35, 0x1b199e, 0x1b1d71
]

/-- A partition of the recorded census masks. -/
def negativeMasksChunk9 : List Nat := [
    0x1b19ab, 0x1b19b5, 0x1b4c75, 0x1b1b87, 0x1b1b8e, 0x1b1b96, 0x1b1b99, 0x1b1baa, 0x1b4d74, 0x1b1bac,
    0x1b1bb4, 0x1b5d31, 0x1b9371, 0x1b9387, 0x1b938e, 0x1b9399, 0x1b9972, 0x1b93a3, 0x1b998b, 0x1b93b2,
    0x1b9995, 0x1b999a, 0x1b99a6, 0x1b99b1, 0x1e5b2a, 0x1f598a, 0x29ec71, 0x2b56b1, 0x2b5c71, 0x2cb2ce,
    0x2cb2d9, 0x2cb2e3, 0x2cb2f4, 0x2d98dc, 0x2e32e6, 0x2e3666, 0x2e3723, 0x2d9999, 0x2dc99c, 0x2f498e,
    0x2e6726, 0x566a66, 0x566aa5, 0x666666
]

/-- The 467 masks recorded by the paper's exact binary census, partitioned
only to keep kernel reduction bounded. -/
def negativeMasks : List Nat :=
  negativeMasksChunk0 ++ negativeMasksChunk1 ++ negativeMasksChunk2 ++ negativeMasksChunk3 ++ negativeMasksChunk4 ++ negativeMasksChunk5 ++ negativeMasksChunk6 ++ negativeMasksChunk7 ++ negativeMasksChunk8 ++ negativeMasksChunk9

/-- The recorded census has exactly 467 entries. -/
theorem negativeMasks_length : negativeMasks.length = 467 := by
  rfl

/-- Decode a 24-bit mask as a binary quartic coefficient vector. -/
def maskCoeff (m : Nat) : P4c (ZMod 2) :=
  fun j => if m.testBit j.val then 1 else 0

/-- The mask decoder is exactly the canonical Boolean coefficient decoder on
`Nat.testBit`, fixing the source bit order. -/
theorem maskCoeff_eq_coeffOfBits4 (m : Nat) :
    maskCoeff m = Zpd.FZPDM2.Bits4.coeffOfBits4 (F := ZMod 2)
      (fun j => m.testBit j.val) := by
  funext j
  cases h : m.testBit j.val <;>
    simp only [maskCoeff, Zpd.FZPDM2.Bits4.coeffOfBits4,
      Zpd.FZPDM2.PaperBits.bitF, h, Bool.false_eq_true, ite_false, ite_true]

/-- The number of set bits among the low 24 bits of a mask. -/
def maskWeight (m : Nat) : Nat :=
  ∑ j : Fin 24, if m.testBit j.val then 1 else 0

/-- The coefficient sum of a decoded mask is the cast of its Hamming weight. -/
theorem sum4_maskCoeff (m : Nat) :
    sum4 (maskCoeff m) = (maskWeight m : ZMod 2) := by
  rw [sum4, maskWeight, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro j _hj
  cases h : m.testBit j.val <;>
    simp only [maskCoeff, h, Bool.false_eq_true, ite_false, ite_true,
      Nat.cast_zero, Nat.cast_one]

/-- Even Hamming weight forces the decoded coefficient sum to vanish. -/
theorem sum4_maskCoeff_eq_zero_of_even {m : Nat} (h : Even (maskWeight m)) :
    sum4 (maskCoeff m) = 0 := by
  rw [sum4_maskCoeff]
  exact ZMod.natCast_eq_zero_iff_even.mpr h

/-! Each chunk is checked independently to keep peak reduction small. -/

theorem negativeMasksChunk0_even_check :
    negativeMasksChunk0.all (fun m => decide (Even (maskWeight m))) = true := by
  rfl

theorem negativeMasksChunk1_even_check :
    negativeMasksChunk1.all (fun m => decide (Even (maskWeight m))) = true := by
  rfl

theorem negativeMasksChunk2_even_check :
    negativeMasksChunk2.all (fun m => decide (Even (maskWeight m))) = true := by
  rfl

theorem negativeMasksChunk3_even_check :
    negativeMasksChunk3.all (fun m => decide (Even (maskWeight m))) = true := by
  rfl

theorem negativeMasksChunk4_even_check :
    negativeMasksChunk4.all (fun m => decide (Even (maskWeight m))) = true := by
  rfl

theorem negativeMasksChunk5_even_check :
    negativeMasksChunk5.all (fun m => decide (Even (maskWeight m))) = true := by
  rfl

theorem negativeMasksChunk6_even_check :
    negativeMasksChunk6.all (fun m => decide (Even (maskWeight m))) = true := by
  rfl

theorem negativeMasksChunk7_even_check :
    negativeMasksChunk7.all (fun m => decide (Even (maskWeight m))) = true := by
  rfl

theorem negativeMasksChunk8_even_check :
    negativeMasksChunk8.all (fun m => decide (Even (maskWeight m))) = true := by
  rfl

theorem negativeMasksChunk9_even_check :
    negativeMasksChunk9.all (fun m => decide (Even (maskWeight m))) = true := by
  rfl

/-- Boolean certificate that all 467 recorded masks have even weight. -/
theorem negativeMasks_even_check :
    negativeMasks.all (fun m => decide (Even (maskWeight m))) = true := by
  simp only [negativeMasks, List.all_append,
    negativeMasksChunk0_even_check,
    negativeMasksChunk1_even_check,
    negativeMasksChunk2_even_check,
    negativeMasksChunk3_even_check,
    negativeMasksChunk4_even_check,
    negativeMasksChunk5_even_check,
    negativeMasksChunk6_even_check,
    negativeMasksChunk7_even_check,
    negativeMasksChunk8_even_check,
    negativeMasksChunk9_even_check, Bool.and_true]

/-- Every recorded mask has even Hamming weight. -/
theorem negativeMasks_even {m : Nat} (hm : m ∈ negativeMasks) :
    Even (maskWeight m) := by
  have hdec : decide (Even (maskWeight m)) = true :=
    List.all_eq_true.mp negativeMasks_even_check m hm
  exact of_decide_eq_true hdec

/-- Every recorded representative has coefficient sum zero. -/
theorem negativeMasks_sum4_zero {m : Nat} (hm : m ∈ negativeMasks) :
    sum4 (maskCoeff m) = 0 := by
  exact sum4_maskCoeff_eq_zero_of_even (negativeMasks_even hm)

/-- The precise remaining semantic input: every negative binary quartic is
in the corrected `G₄` orbit of one of the 467 recorded masks. -/
def NegativeMaskCoverage : Prop :=
  ∀ α : P4c (ZMod 2), ¬ IsFZPD4 α → ∃ m ∈ negativeMasks,
    Relation.EqvGen (g4StepPaper (ZMod 2)) α (maskCoeff m)

/-- The source statement follows from orbit coverage and checked parity. -/
theorem statement_f2_trace_zero_of_negativeMaskCoverage
    (hcover : NegativeMaskCoverage) : Statement_f2_trace_zero := by
  intro α hneg
  obtain ⟨m, hm, hrel⟩ := hcover α hneg
  exact (sum4_eq_zero_iff_of_eqvGen hrel).mp (negativeMasks_sum4_zero hm)

/-- The trace-extension corollary follows from the same single coverage
input, through the canonical monotonicity proof. -/
theorem statement_f2_trace_extension_of_negativeMaskCoverage.{u}
    (hcover : NegativeMaskCoverage) : Statement_f2_trace_extension.{u} := by
  exact paper_cor_f2_trace_extension_of_f2_trace_zero
    (statement_f2_trace_zero_of_negativeMaskCoverage hcover)

/-- A quotient-class formulation of coverage, convenient for exact-count
certificates. -/
def NegativeMaskQuotientCoverage : Prop :=
  ∀ α : P4c (ZMod 2), ¬ IsFZPD4 α → ∃ m ∈ negativeMasks,
    Quotient.mk (g4OrbitSetoidPaper (ZMod 2)) α =
      Quotient.mk (g4OrbitSetoidPaper (ZMod 2)) (maskCoeff m)

/-- Quotient-class coverage also proves the exact source statement. -/
theorem statement_f2_trace_zero_of_negativeMaskQuotientCoverage
    (hcover : NegativeMaskQuotientCoverage) : Statement_f2_trace_zero := by
  intro α hneg
  obtain ⟨m, hm, hq⟩ := hcover α hneg
  have hrel : Relation.EqvGen (g4StepPaper (ZMod 2)) α (maskCoeff m) :=
    Quotient.exact hq
  exact (sum4_eq_zero_iff_of_eqvGen hrel).mp (negativeMasks_sum4_zero hm)

/-- The two semantic coverage formulations are equivalent. -/
theorem negativeMaskCoverage_iff_quotientCoverage :
    NegativeMaskCoverage ↔ NegativeMaskQuotientCoverage := by
  constructor
  · intro h α hneg
    obtain ⟨m, hm, hrel⟩ := h α hneg
    exact ⟨m, hm, Quotient.sound hrel⟩
  · intro h α hneg
    obtain ⟨m, hm, hrel⟩ := h α hneg
    exact ⟨m, hm, Quotient.exact hrel⟩

#print axioms Zpd.FzpdM2.F2TraceZero.negativeMasksChunk0
#print axioms Zpd.FzpdM2.F2TraceZero.negativeMasksChunk0_even_check
#print axioms Zpd.FzpdM2.F2TraceZero.negativeMasksChunk1
#print axioms Zpd.FzpdM2.F2TraceZero.negativeMasksChunk1_even_check
#print axioms Zpd.FzpdM2.F2TraceZero.negativeMasksChunk2
#print axioms Zpd.FzpdM2.F2TraceZero.negativeMasksChunk2_even_check
#print axioms Zpd.FzpdM2.F2TraceZero.negativeMasksChunk3
#print axioms Zpd.FzpdM2.F2TraceZero.negativeMasksChunk3_even_check
#print axioms Zpd.FzpdM2.F2TraceZero.negativeMasksChunk4
#print axioms Zpd.FzpdM2.F2TraceZero.negativeMasksChunk4_even_check
#print axioms Zpd.FzpdM2.F2TraceZero.negativeMasksChunk5
#print axioms Zpd.FzpdM2.F2TraceZero.negativeMasksChunk5_even_check
#print axioms Zpd.FzpdM2.F2TraceZero.negativeMasksChunk6
#print axioms Zpd.FzpdM2.F2TraceZero.negativeMasksChunk6_even_check
#print axioms Zpd.FzpdM2.F2TraceZero.negativeMasksChunk7
#print axioms Zpd.FzpdM2.F2TraceZero.negativeMasksChunk7_even_check
#print axioms Zpd.FzpdM2.F2TraceZero.negativeMasksChunk8
#print axioms Zpd.FzpdM2.F2TraceZero.negativeMasksChunk8_even_check
#print axioms Zpd.FzpdM2.F2TraceZero.negativeMasksChunk9
#print axioms Zpd.FzpdM2.F2TraceZero.negativeMasksChunk9_even_check
#print axioms Zpd.FzpdM2.F2TraceZero.negativeMasks
#print axioms Zpd.FzpdM2.F2TraceZero.negativeMasks_length
#print axioms Zpd.FzpdM2.F2TraceZero.maskCoeff
#print axioms Zpd.FzpdM2.F2TraceZero.maskCoeff_eq_coeffOfBits4
#print axioms Zpd.FzpdM2.F2TraceZero.maskWeight
#print axioms Zpd.FzpdM2.F2TraceZero.sum4_maskCoeff
#print axioms Zpd.FzpdM2.F2TraceZero.sum4_maskCoeff_eq_zero_of_even
#print axioms Zpd.FzpdM2.F2TraceZero.negativeMasks_even_check
#print axioms Zpd.FzpdM2.F2TraceZero.negativeMasks_even
#print axioms Zpd.FzpdM2.F2TraceZero.negativeMasks_sum4_zero
#print axioms Zpd.FzpdM2.F2TraceZero.NegativeMaskCoverage
#print axioms Zpd.FzpdM2.F2TraceZero.statement_f2_trace_zero_of_negativeMaskCoverage
#print axioms Zpd.FzpdM2.F2TraceZero.statement_f2_trace_extension_of_negativeMaskCoverage
#print axioms Zpd.FzpdM2.F2TraceZero.NegativeMaskQuotientCoverage
#print axioms Zpd.FzpdM2.F2TraceZero.statement_f2_trace_zero_of_negativeMaskQuotientCoverage
#print axioms Zpd.FzpdM2.F2TraceZero.negativeMaskCoverage_iff_quotientCoverage

end Zpd.FzpdM2.F2TraceZero
