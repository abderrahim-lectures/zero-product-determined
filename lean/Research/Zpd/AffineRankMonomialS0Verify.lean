/- Executable verification of the S0 certificates: each certificate check evaluates by rfl. -/
import Research.Zpd.AffineRankMonomialS0Pair

set_option linter.unusedVariables false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace ZpdAffineRank
namespace Monomial
namespace S0Finite

def certAt (i : Nat) : SCert :=
  certList.getD i ⟨[], [], [], [], []⟩

theorem cert_check_0 : checkCertB (certAt 0) = true := by rfl
theorem cert_valid_0 : ValidCert (certAt 0) := checkCertB_sound cert_check_0
theorem cert_check_1 : checkCertB (certAt 1) = true := by rfl
theorem cert_valid_1 : ValidCert (certAt 1) := checkCertB_sound cert_check_1
theorem cert_check_2 : checkCertB (certAt 2) = true := by rfl
theorem cert_valid_2 : ValidCert (certAt 2) := checkCertB_sound cert_check_2
theorem cert_check_3 : checkCertB (certAt 3) = true := by rfl
theorem cert_valid_3 : ValidCert (certAt 3) := checkCertB_sound cert_check_3
theorem cert_check_4 : checkCertB (certAt 4) = true := by rfl
theorem cert_valid_4 : ValidCert (certAt 4) := checkCertB_sound cert_check_4
theorem cert_check_5 : checkCertB (certAt 5) = true := by rfl
theorem cert_valid_5 : ValidCert (certAt 5) := checkCertB_sound cert_check_5
theorem cert_check_6 : checkCertB (certAt 6) = true := by rfl
theorem cert_valid_6 : ValidCert (certAt 6) := checkCertB_sound cert_check_6
theorem cert_check_7 : checkCertB (certAt 7) = true := by rfl
theorem cert_valid_7 : ValidCert (certAt 7) := checkCertB_sound cert_check_7
theorem cert_check_8 : checkCertB (certAt 8) = true := by rfl
theorem cert_valid_8 : ValidCert (certAt 8) := checkCertB_sound cert_check_8
theorem cert_check_9 : checkCertB (certAt 9) = true := by rfl
theorem cert_valid_9 : ValidCert (certAt 9) := checkCertB_sound cert_check_9
theorem cert_check_10 : checkCertB (certAt 10) = true := by rfl
theorem cert_valid_10 : ValidCert (certAt 10) := checkCertB_sound cert_check_10
theorem cert_check_11 : checkCertB (certAt 11) = true := by rfl
theorem cert_valid_11 : ValidCert (certAt 11) := checkCertB_sound cert_check_11
theorem cert_check_12 : checkCertB (certAt 12) = true := by rfl
theorem cert_valid_12 : ValidCert (certAt 12) := checkCertB_sound cert_check_12
theorem cert_check_13 : checkCertB (certAt 13) = true := by rfl
theorem cert_valid_13 : ValidCert (certAt 13) := checkCertB_sound cert_check_13

lemma certList_valid : ∀ c ∈ certList, ValidCert c := by
  intro c hc
  unfold certList at hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl
  · exact cert_valid_0
  · exact cert_valid_1
  · exact cert_valid_2
  · exact cert_valid_3
  · exact cert_valid_4
  · exact cert_valid_5
  · exact cert_valid_6
  · exact cert_valid_7
  · exact cert_valid_8
  · exact cert_valid_9
  · exact cert_valid_10
  · exact cert_valid_11
  · exact cert_valid_12
  · exact cert_valid_13

theorem block_0 : validBlock 0 = FULL16 := by rfl
theorem block_1 : validBlock 1 = FULL16 := by rfl
theorem block_2 : validBlock 2 = FULL16 := by rfl
theorem block_3 : validBlock 3 = FULL16 := by rfl
theorem block_4 : validBlock 4 = FULL16 := by rfl
theorem block_5 : validBlock 5 = FULL16 := by rfl
theorem block_6 : validBlock 6 = FULL16 := by rfl
theorem block_7 : validBlock 7 = FULL16 := by rfl
theorem block_8 : validBlock 8 = FULL16 := by rfl
theorem block_9 : validBlock 9 = FULL16 := by rfl
theorem block_10 : validBlock 10 = FULL16 := by rfl
theorem block_11 : validBlock 11 = FULL16 := by rfl
theorem block_12 : validBlock 12 = FULL16 := by rfl
theorem block_13 : validBlock 13 = FULL16 := by rfl
theorem block_14 : validBlock 14 = FULL16 := by rfl
theorem block_15 : validBlock 15 = FULL16 := by rfl

lemma validBlock_all (hb : Nat) (hh : hb < 16) : validBlock hb = FULL16 := by
  interval_cases hb
  · exact block_0
  · exact block_1
  · exact block_2
  · exact block_3
  · exact block_4
  · exact block_5
  · exact block_6
  · exact block_7
  · exact block_8
  · exact block_9
  · exact block_10
  · exact block_11
  · exact block_12
  · exact block_13
  · exact block_14
  · exact block_15

lemma testBit_foldl_or_exists (l : List SCert) (f : SCert → Nat) :
    ∀ (a y : Nat),
      (l.foldl (fun acc c => acc ||| f c) a).testBit y = true ↔
        (a.testBit y = true ∨ ∃ c ∈ l, (f c).testBit y = true) := by
  induction l with
  | nil => intro a y; simp
  | cons c cs ih =>
      intro a y
      simp only [List.foldl_cons]
      rw [ih (a ||| f c), Nat.testBit_or, Bool.or_eq_true]
      constructor
      · rintro ((ha | hfc) | hrest)
        · left; exact ha
        · right; exact ⟨c, List.mem_cons_self .., hfc⟩
        · right
          obtain ⟨c', hc', hbit⟩ := hrest
          exact ⟨c', List.mem_cons_of_mem _ hc', hbit⟩
      · rintro (ha | ⟨c', hc', hbit⟩)
        · left; left; exact ha
        · rcases List.mem_cons.mp hc' with rfl | hmem
          · left; right; exact hbit
          · right; exact ⟨c', hmem, hbit⟩

lemma exists_good_cert (s : Nat) (hslt : s < 2^20) :
    ∃ c ∈ certList, GoodNat c s := by
  let hb := s / 2^16
  let y := s % 2^16
  have hb16 : hb < 16 := by
    rw [Nat.div_lt_iff_lt_mul (by norm_num : 0 < 2^16)]
    have hpow : 16 * 2^16 = 2^20 := by norm_num
    rwa [hpow]
  have hy16 : y < 2^16 := Nat.mod_lt s (Nat.two_pow_pos 16)
  have hs_eq : s = hb * 2^16 + y := by
    have := Nat.div_add_mod s (2^16)
    rw [Nat.mul_comm] at this
    exact this.symm
  have hfull := validBlock_all hb hb16
  have hbitfull : (validBlock hb).testBit y = true := by
    rw [hfull]
    exact FULL16_testBit y hy16
  unfold validBlock at hbitfull
  rw [testBit_foldl_or_exists] at hbitfull
  rcases hbitfull with hzero | hex
  · simp at hzero
  · obtain ⟨c, hcmem, hbit⟩ := hex
    refine ⟨c, hcmem, ?_⟩
    have hgood := (validMaskCert_testBit hb hb16 c y hy16).mp hbit
    rw [hs_eq]
    exact hgood

end S0Finite
end Monomial
end ZpdAffineRank
