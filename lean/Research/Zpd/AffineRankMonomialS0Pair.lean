/- Soundness lemmas behind the S0 pair-closure certificate check. -/
import Research.Zpd.AffineRankMonomialS0Sound

set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace ZpdAffineRank
namespace Monomial
namespace S0Finite

open S0Bits

lemma doteq_of_allNot_left (W : List Nat) (x : Nat)
    (h : allNot x W = true) :
    ∀ u ∈ W, dotVec (vecOfNat u) (vecOfNat x) = 0 := by
  intro u hu
  exact dotVec_of_dotBit_false u x ((allNot_eq_true_iff x W).mp h u hu)

lemma doteq_of_allNot_right (W : List Nat) (s x : Nat)
    (h : allNot (s ^^^ x) W = true) :
    ∀ u ∈ W, dotVec (vecOfNat u) (vecOfNat x) =
      dotVec (vecOfNat u) (vecOfNat s) := by
  intro u hu
  have hbit := (allNot_eq_true_iff (s ^^^ x) W).mp h u hu
  have hdv := dotVec_of_dotBit_false u (s ^^^ x) hbit
  rw [vecOfNat_xor, dotVec_add_right] at hdv
  exact (CharTwo.add_eq_zero.mp hdv).symm

lemma testBit_xor_31 (br t : Nat) (ht : t < 5) :
    (br ^^^ 31).testBit t = (!(br.testBit t)) := by
  rw [Nat.testBit_xor]
  have h31 : (31 : Nat) = 2^5 - 1 := by norm_num
  rw [h31, Nat.testBit_two_pow_sub_one]
  simp only [ht]
  change (br.testBit t ^^ true) = !(br.testBit t)
  cases br.testBit t <;> rfl

lemma andBoolBr_map_getD (br : Nat) (f : List Nat → Bool) (ws : List (List Nat))
    (h : andBoolBr br (ws.map f) = true) :
    ∀ t < ws.length, br.testBit t = true → f (ws.getD t []) = true := by
  intro t ht hb
  have h1 := (andBoolBr_eq_true_iff br (ws.map f)).mp h t (by simp [ht]) hb
  have hget : ws.getD t [] = ws[t]'ht := List.getD_eq_getElem ws [] ht
  rw [hget]
  simpa [List.getElem_map] using h1

lemma goodNat_pair_sound (c : SCert) (hvalid : ValidCert c)
    (s x : Nat) (hs : s ≠ 0) (hslt : s < 2^20) (hxlt : x < 2^20)
    (hgood : GoodNat c s)
    (hcover : ∀ t < c.ws.length,
      allNot x (c.ws.getD t []) = true ∨
        allNot (s ^^^ x) (c.ws.getD t []) = true) :
    x = 0 ∨ x = s := by
  classical
  have hwsLen : c.ws.length = 5 := by
    rw [hvalid.wsEq, List.length_map, hvalid.lamLen]
  let br : Nat := chooseBr x c.ws
  have hbrLt : br < 32 := chooseBr_lt x c.ws hwsLen
  have hgroup : ∀ t < c.ws.length, ∀ u ∈ c.ws.getD t [],
      dotVec (vecOfNat u) (vecOfNat x) =
        if br.testBit t = true then dotVec (vecOfNat u) (vecOfNat s) else 0 := by
    intro t ht u hu
    have hbit := chooseBr_testBit x c.ws t ht
    have hcov := hcover t ht
    by_cases hxW : allNot x (c.ws.getD t []) = true
    · have hbfalse : br.testBit t = false := by
        rw [hbit]
        simp only [hxW, Bool.not_true]
      have hcond : ¬ (br.testBit t = true) := by simp [hbfalse]
      rw [if_neg hcond]
      exact doteq_of_allNot_left (c.ws.getD t []) x hxW u hu
    · have hxWf : allNot x (c.ws.getD t []) = false :=
        Bool.eq_false_iff.mpr hxW
      have hbtrue : br.testBit t = true := by
        rw [hbit]
        simp only [hxWf, Bool.not_false]
      rw [if_pos hbtrue]
      rcases hcov with h | h
      · exact absurd h hxW
      · exact doteq_of_allNot_right (c.ws.getD t []) s x h u hu
  have hcons : (c.dmask.map (fun row => row.map (fun dm => dotBit dm s))).foldl
      (fun acc row => acc && (!(xorBoolBr br row))) true = true := by
    rw [foldl_consistent_true_iff]
    intro row hrow
    obtain ⟨row0, hrow0mem, rfl⟩ := List.mem_map.mp hrow
    obtain ⟨j, hjlt, hjEq⟩ := List.mem_iff_getElem.mp hrow0mem
    have hjltD : j < c.deps.length := by
      simpa [hvalid.dmLen] using hjlt
    have hrowEq : row0 = splitXor (c.deps.getD j 0) c.ws := by
      rw [← hjEq]
      rw [← List.getD_eq_getElem c.dmask [] hjlt]
      exact hvalid.dmEq j hjltD
    have hdepzero := hvalid.depZero j hjltD
    have hX := dotVec_splitXor_branch (c.deps.getD j 0) c.ws
      (vecOfNat x) (vecOfNat s) br (by
        intro t ht
        exact hgroup t ht)
    have hL : dotVec (vecOfNat (xorLinear (c.deps.getD j 0) c.ws.flatten))
        (vecOfNat x) = 0 := by
      rw [hdepzero]
      exact dotVec_zero_left _
    rw [hX] at hL
    rw [vecLinear_dot_eq_xorBool br (splitXor (c.deps.getD j 0) c.ws) s] at hL
    rw [hrowEq]
    exact (zmod2_bool_eq_zero (xorBoolBr br
      ((splitXor (c.deps.getD j 0) c.ws).map (fun dm => dotBit dm s)))).mp hL
  have hforb := hgood br hbrLt hcons
  rcases hforb with h1 | h2
  · left
    apply orth_zero_of_rank c hvalid x hxlt
    intro u huFlat
    obtain ⟨W, hWmem, huW⟩ := List.mem_flatten.mp huFlat
    obtain ⟨t, htlt, rfl⟩ := List.mem_iff_getElem.mp hWmem
    have ht5 : t < c.ws.length := htlt
    have huW' : u ∈ c.ws.getD t [] := by
      rw [List.getD_eq_getElem c.ws [] htlt]
      exact huW
    have hgroup_t := hgroup t ht5 u huW'
    by_cases hbit : br.testBit t = true
    · have hsW : allNot s (c.ws.getD t []) = true := by
        have hks := andBoolBr_map_getD br (fun W => allNot s W) c.ws h1 t htlt hbit
        exact hks
      have hS0 := doteq_of_allNot_left (c.ws.getD t []) s hsW u huW'
      rw [if_pos hbit] at hgroup_t
      have hX0 : dotVec (vecOfNat u) (vecOfNat x) = 0 := by
        rw [hgroup_t, hS0]
      exact (dotBit_iff_dotVec u x).mpr hX0
    · have hbf : br.testBit t = false := Bool.eq_false_iff.mpr hbit
      have hX0 : dotVec (vecOfNat u) (vecOfNat x) = 0 := by
        rw [hgroup_t]
        simp [hbf]
      exact (dotBit_iff_dotVec u x).mpr hX0
  · right
    have hys : ∀ u ∈ c.ws.flatten, dotBit u (s ^^^ x) = false := by
      intro u huFlat
      obtain ⟨W, hWmem, huW⟩ := List.mem_flatten.mp huFlat
      obtain ⟨t, htlt, rfl⟩ := List.mem_iff_getElem.mp hWmem
      have ht5 : t < c.ws.length := htlt
      have ht5' : t < 5 := by simpa [hwsLen] using ht5
      have huW' : u ∈ c.ws.getD t [] := by
        rw [List.getD_eq_getElem c.ws [] htlt]
        exact huW
      have hgroup_t := hgroup t ht5 u huW'
      have hY0 : dotVec (vecOfNat u) (vecOfNat (s ^^^ x)) = 0 := by
        rw [vecOfNat_xor, dotVec_add_right]
        by_cases hbit : br.testBit t = true
        · have hXeqS : dotVec (vecOfNat u) (vecOfNat x) =
              dotVec (vecOfNat u) (vecOfNat s) := by
            rw [hgroup_t, if_pos hbit]
          rw [hXeqS, CharTwo.add_self_eq_zero]
        · have hbf : br.testBit t = false := Bool.eq_false_iff.mpr hbit
          have hX0 : dotVec (vecOfNat u) (vecOfNat x) = 0 := by
            rw [hgroup_t]
            simp [hbf]
          have h31 : (br ^^^ 31).testBit t = true := by
            rw [testBit_xor_31 br t ht5']
            simp [hbf]
          have hsW := andBoolBr_map_getD (br ^^^ 31) (fun W => allNot s W)
            c.ws h2 t htlt h31
          have hS0 := doteq_of_allNot_left (c.ws.getD t []) s hsW u huW'
          rw [hX0, hS0, add_zero]
      exact (dotBit_iff_dotVec u (s ^^^ x)).mpr hY0
    have hylt : (s ^^^ x) < 2^20 := Nat.xor_lt_two_pow hslt hxlt
    have hy0 := orth_zero_of_rank c hvalid (s ^^^ x) hylt hys
    exact (Nat.xor_eq_zero_iff.mp hy0).symm

end S0Finite
end Monomial
end ZpdAffineRank
