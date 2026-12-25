import Research.Zpd.AffineRankMonomialS0Cert

set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace ZpdAffineRank
namespace Monomial
namespace S0Finite

open S0Bits

lemma bdec_congr {P Q : Prop} [Decidable P] [Decidable Q] (h : P ↔ Q) :
    bdec P = bdec Q := by
  by_cases hp : P
  · have hq : Q := h.mp hp
    simp [bdec, hp, hq]
  · have hq : ¬ Q := fun hq => hp (h.mpr hq)
    simp [bdec, hp, hq]

/-! ## Boolean fold and branch lemmas -/

lemma foldl_and_pred_eq_true {α : Type*} (l : List α) (p : α → Bool) :
    ∀ (a : Bool), l.foldl (fun acc u => acc && p u) a = true ↔
      a = true ∧ ∀ u ∈ l, p u = true := by
  induction l with
  | nil => intro a; simp
  | cons b bs ih =>
      intro a
      simp only [List.foldl_cons]
      rw [ih (a && p b)]
      constructor
      · rintro ⟨hab, hbs⟩
        rw [Bool.and_eq_true] at hab
        rcases hab with ⟨ha, hb⟩
        refine ⟨ha, ?_⟩
        intro x hx
        rcases List.mem_cons.mp hx with hxb | hxmem
        · rw [hxb]; exact hb
        · exact hbs x hxmem
      · rintro ⟨ha, hall⟩
        refine ⟨?_, ?_⟩
        · rw [Bool.and_eq_true]
          exact ⟨ha, hall b (List.mem_cons_self ..)⟩
        · intro x hx
          exact hall x (List.mem_cons_of_mem _ hx)

lemma allNot_eq_true_iff (x : Nat) (W : List Nat) :
    allNot x W = true ↔ ∀ u ∈ W, dotBit u x = false := by
  unfold allNot
  rw [foldl_and_pred_eq_true W (fun u => !(dotBit u x)) true]
  constructor
  · rintro ⟨_, hall⟩ u hu
    exact (bool_not_eq_true_iff (dotBit u x)).mp (hall u hu)
  · intro hall
    refine ⟨rfl, ?_⟩
    intro u hu
    exact (bool_not_eq_true_iff (dotBit u x)).mpr (hall u hu)

lemma testBit_shiftRight_one (br t : Nat) :
    (br >>> 1).testBit t = br.testBit (t+1) := by
  rw [Nat.testBit_shiftRight]
  rw [Nat.add_comm 1 t]

lemma andBoolBr_eq_true_iff (br : Nat) :
    ∀ ks : List Bool,
      andBoolBr br ks = true ↔
        ∀ (t : Nat) (ht : t < ks.length),
          br.testBit t = true → ks[t]'ht = true := by
  intro ks
  induction ks generalizing br with
  | nil => simp [andBoolBr]
  | cons b bs ih =>
      unfold andBoolBr
      by_cases hb : br.testBit 0 = true
      · rw [if_pos hb, Bool.and_eq_true, ih (br >>> 1)]
        constructor
        · rintro ⟨hbval, htail⟩ t ht hbit
          cases t with
          | zero =>
              simp only [List.length_cons, List.getElem_cons_zero]
              exact hbval
          | succ t =>
              simp only [List.length_cons, Nat.add_lt_add_iff_right] at ht
              simp only [List.getElem_cons_succ]
              apply htail t ht
              rwa [testBit_shiftRight_one]
        · intro hall
          refine ⟨?_, ?_⟩
          · exact hall 0 (by simp) hb
          · intro t ht hbit
            apply hall (t+1) (by simp [ht])
            rwa [← testBit_shiftRight_one]
      · have hbf : br.testBit 0 = false := Bool.eq_false_iff.mpr hb
        rw [if_neg hb, Bool.true_and, ih (br >>> 1)]
        constructor
        · intro htail t ht hbit
          cases t with
          | zero =>
              rw [hbf] at hbit
              simp at hbit
          | succ t =>
              simp only [List.length_cons, Nat.add_lt_add_iff_right] at ht
              simp only [List.getElem_cons_succ]
              apply htail t ht
              rwa [testBit_shiftRight_one]
        · intro hall
          intro t ht hbit
          apply hall (t+1) (by simp [ht])
          rwa [← testBit_shiftRight_one]

lemma xorBoolBr_eq_false_mul (br : Nat) (b : Bool) :
    xorBoolBr br [b] = false ↔ (br.testBit 0 = true → b = false) := by
  by_cases hb : br.testBit 0 = true
  · simp [xorBoolBr, hb]
  · have hbf : br.testBit 0 = false := Bool.eq_false_iff.mpr hb
    simp [xorBoolBr, hbf]


lemma foldl_consistent_true_iff (br : Nat) (rows : List (List Bool)) :
    rows.foldl (fun acc row => acc && (!(xorBoolBr br row))) true = true ↔
      ∀ row ∈ rows, xorBoolBr br row = false := by
  rw [foldl_and_pred_eq_true rows (fun row => !(xorBoolBr br row)) true]
  constructor
  · rintro ⟨_, hall⟩ row hrow
    exact (bool_not_eq_true_iff (xorBoolBr br row)).mp (hall row hrow)
  · intro hall
    refine ⟨rfl, ?_⟩
    intro row hrow
    exact (bool_not_eq_true_iff (xorBoolBr br row)).mpr (hall row hrow)

lemma vecLinear_dot_eq_xorBool (br : Nat) (row : List Nat) (s : Nat) :
    dotVec (vecLinear br (row.map vecOfNat)) (vecOfNat s) =
      if xorBoolBr br (row.map (fun dm => dotBit dm s)) then (1 : ZMod 2) else 0 := by
  induction row generalizing br with
  | nil =>
      simp [vecLinear, xorBoolBr, dotVec_zero_left]
  | cons dm ms ih =>
      simp only [List.map_cons]
      change dotVec ((if br.testBit 0 then vecOfNat dm else 0) +
          vecLinear (br >>> 1) (List.map vecOfNat ms)) (vecOfNat s) =
        (if xorBoolBr br (dotBit dm s :: List.map (fun dm => dotBit dm s) ms)
          then (1 : ZMod 2) else 0)
      rw [dotVec_add_left, ih (br >>> 1)]
      by_cases hb : br.testBit 0 = true
      · have hcond : (if br.testBit 0 then vecOfNat dm else (0 : Vec20)) = vecOfNat dm := by
          simp [hb]
        have hbool : xorBoolBr br (dotBit dm s ::
            List.map (fun dm => dotBit dm s) ms) =
            xor (dotBit dm s) (xorBoolBr (br >>> 1)
              (List.map (fun dm => dotBit dm s) ms)) := by
          simp [xorBoolBr, hb]
        rw [hcond, hbool, dotVec_vecOfNat, ← boolXor_zmod]
      · have hbf : br.testBit 0 = false := Bool.eq_false_iff.mpr hb
        have hcond : (if br.testBit 0 then vecOfNat dm else (0 : Vec20)) = 0 := by
          simp [hbf]
        have hbool : xorBoolBr br (dotBit dm s ::
            List.map (fun dm => dotBit dm s) ms) =
            xorBoolBr (br >>> 1) (List.map (fun dm => dotBit dm s) ms) := by
          simp [xorBoolBr, hbf]
        rw [hcond, hbool, dotVec_zero_left, zero_add]

lemma dotVec_vecOfNat_xorLinear_eq_if (comb : Nat) (g : List Nat)
    (X S : Vec20) (b : Bool)
    (h : ∀ u ∈ g, dotVec (vecOfNat u) X =
      if b then dotVec (vecOfNat u) S else 0) :
    dotVec (vecOfNat (xorLinear comb g)) X =
      if b then dotVec (vecOfNat (xorLinear comb g)) S else 0 := by
  induction g generalizing comb with
  | nil =>
      simp [xorLinear, vecOfNat_zero, dotVec_zero_left]
  | cons u us ih =>
      by_cases hc : comb.testBit 0 = true
      · have hlin : xorLinear comb (u :: us) =
            u ^^^ xorLinear (comb >>> 1) us := by
          simp [xorLinear, hc]
        have hrest : ∀ x ∈ us, dotVec (vecOfNat x) X =
            if b then dotVec (vecOfNat x) S else 0 :=
          fun x hx => h x (List.mem_cons_of_mem _ hx)
        have hus := ih (comb >>> 1) hrest
        rw [hlin, vecOfNat_xor, dotVec_add_left, h u (List.mem_cons_self ..), hus]
        rw [dotVec_add_left]
        cases b <;> simp
      · have hcf : comb.testBit 0 = false := Bool.eq_false_iff.mpr hc
        have hlin : xorLinear comb (u :: us) = xorLinear (comb >>> 1) us := by
          simp [xorLinear, hcf]
        rw [hlin]
        exact ih (comb >>> 1) (fun x hx => h x (List.mem_cons_of_mem _ hx))

lemma dotVec_splitXor_branch (comb : Nat) (groups : List (List Nat))
    (X S : Vec20) (br : Nat)
    (h : ∀ t < groups.length, ∀ u ∈ groups.getD t [],
      dotVec (vecOfNat u) X =
        if br.testBit t = true then dotVec (vecOfNat u) S else 0) :
    dotVec (vecOfNat (xorLinear comb groups.flatten)) X =
      dotVec (vecLinear br ((splitXor comb groups).map vecOfNat)) S := by
  induction groups generalizing comb br with
  | nil =>
      simp [splitXor, splitXorAt, vecLinear, xorLinear, vecOfNat_zero,
        dotVec_zero_left]
  | cons g gs ih =>
      simp only [List.flatten_cons]
      rw [xorLinear_append]
      have hxor := vecOfNat_xor (xorLinear comb g)
        (xorLinear (comb >>> g.length) gs.flatten)
      rw [hxor, dotVec_add_left]
      have h0cond : ∀ u ∈ g,
          dotVec (vecOfNat u) X =
            if br.testBit 0 = true then dotVec (vecOfNat u) S else 0 := by
        intro u hu
        have hmem : u ∈ (g :: gs).getD 0 [] := by simpa using hu
        exact h 0 (by simp) u hmem
      have hg := dotVec_vecOfNat_xorLinear_eq_if comb g X S
        (br.testBit 0 = true) h0cond
      rw [hg]
      have htail : ∀ t < gs.length, ∀ u ∈ gs.getD t [],
          dotVec (vecOfNat u) X =
            if (br >>> 1).testBit t = true then dotVec (vecOfNat u) S else 0 := by
        intro t ht u hu
        have hle : t + 1 < (g :: gs).length := by simp [ht]
        have hmem : u ∈ (g :: gs).getD (t+1) [] := by
          simpa [List.getD_cons_succ] using hu
        have hup := h (t+1) hle u hmem
        rw [← testBit_shiftRight_one] at hup
        exact hup
      have hgs := ih (comb >>> g.length) (br >>> 1) htail
      rw [hgs]
      simp only [splitXor, splitXorAt, List.map_cons]
      rw [vecLinear, dotVec_add_left]
      by_cases hb : br.testBit 0 = true
      · simp [hb, add_comm]
      · have hbf : br.testBit 0 = false := Bool.eq_false_iff.mpr hb
        simp [hbf, dotVec_zero_left]


def chooseBrGo (x : Nat) : Nat → List (List Nat) → Nat
  | _, [] => 0
  | j, W :: Ws => (if allNot x W then 0 else 1 <<< j) ||| chooseBrGo x (j+1) Ws

def chooseBr (x : Nat) (ws : List (List Nat)) : Nat := chooseBrGo x 0 ws

lemma testBit_two_pow_eq_bdec (n m : Nat) :
    (2 ^ n).testBit m = bdec (m = n) := by
  rw [Nat.testBit_two_pow]
  by_cases h : n = m
  · subst h
    simp [bdec]
  · have h' : ¬ (m = n) := fun h2 => h h2.symm
    simp [bdec, h, h']

lemma chooseBrGo_testBit (x : Nat) (ws : List (List Nat)) :
    ∀ (j t : Nat),
      (chooseBrGo x j ws).testBit t =
        (bdec (j ≤ t ∧ t < j + ws.length) &&
          (!(allNot x (ws.getD (t - j) [])))) := by
  intro j t
  induction ws generalizing j t with
  | nil =>
      have hnot : ¬ (j ≤ t ∧ t < j + ([] : List (List Nat)).length) := by
        intro h
        exact Nat.lt_irrefl t (Nat.lt_of_lt_of_le h.2 h.1)
      have hb : bdec (j ≤ t ∧ t < j + ([] : List (List Nat)).length) = false :=
        bdec_false.mpr hnot
      rw [chooseBrGo, Nat.zero_testBit, hb, Bool.false_and]
  | cons W Ws ih =>
      unfold chooseBrGo
      rw [Nat.testBit_or, ih (j+1)]
      have hterm : ((if allNot x W then (0 : Nat) else 1 <<< j).testBit t) =
          (bdec (t = j) && !(allNot x W)) := by
        have hpow : (1 <<< j) = 2^j := by simp [Nat.shiftLeft_eq]
        by_cases hA : allNot x W = true
        · have hif0 : (if allNot x W then (0 : Nat) else 1 <<< j) = 0 := by
            simp [hA]
          rw [hif0, Nat.zero_testBit]
          simp [hA]
        · have hAf : allNot x W = false := Bool.eq_false_iff.mpr hA
          have hif1 : (if allNot x W then (0 : Nat) else 1 <<< j) = 1 <<< j := by
            simp [hAf]
          rw [hif1, hpow, testBit_two_pow_eq_bdec j t]
          simp [hAf]
      rw [hterm]
      by_cases htj : t = j
      · subst t
        have hcond_true : bdec (j ≤ j ∧ j < j + (W :: Ws).length) = true :=
          bdec_true.mpr (by simp)
        have hno : ¬ (j + 1 ≤ j ∧ j < j + 1 + Ws.length) := by
          intro h
          exact Nat.not_succ_le_self j h.1
        have hd : bdec (j + 1 ≤ j ∧ j < j + 1 + Ws.length) = false :=
          bdec_false.mpr hno
        have hrest : (bdec (j + 1 ≤ j ∧ j < j + 1 + Ws.length) &&
            !(allNot x (Ws.getD (j - (j+1)) []))) = false := by
          rw [hd, Bool.false_and]
        rw [hrest, Bool.or_false, hcond_true, Bool.true_and]
        have hbd : bdec (j = j) = true := bdec_true.mpr rfl
        rw [hbd, Bool.true_and]
        have hget : (W :: Ws).getD (j - j) [] = W := by
          rw [Nat.sub_self, List.getD_cons_zero]
        rw [hget]
      · by_cases hlt : t < j
        · have hlef : ¬ (j ≤ t) := by
            intro h
            exact Nat.lt_irrefl t (Nat.lt_of_lt_of_le hlt h)
          have hltf : ¬ (j < t) := by
            intro h
            exact Nat.lt_irrefl t (Nat.lt_trans hlt h)
          have hne : bdec (t = j) = false := bdec_false.mpr htj
          have hA1 : bdec (j ≤ t ∧ t < j + (W :: Ws).length) = false :=
            bdec_false.mpr (fun h => hlef h.1)
          have hA2 : bdec (j + 1 ≤ t ∧ t < j + 1 + Ws.length) = false :=
            bdec_false.mpr (fun h => hltf (Nat.lt_of_succ_le h.1))
          rw [hA1, hA2, hne]
          simp only [Bool.false_and, Bool.false_or]
        · have hlet : j ≤ t := Nat.le_of_not_lt hlt
          have hgt : j < t := Nat.lt_of_le_of_ne hlet (fun h => htj h.symm)
          have hlen : j + (W :: Ws).length = j + 1 + Ws.length := by
            rw [List.length_cons]
            ac_rfl
          have hcond : (j ≤ t ∧ t < j + (W :: Ws).length) ↔
              (j + 1 ≤ t ∧ t < j + 1 + Ws.length) := by
            rw [hlen]
            constructor
            · rintro ⟨_, h2⟩
              exact ⟨Nat.succ_le_of_lt hgt, h2⟩
            · rintro ⟨h1, h2⟩
              exact ⟨Nat.le_of_succ_le h1, h2⟩
          have hdec : bdec (j ≤ t ∧ t < j + (W :: Ws).length) =
              bdec (j + 1 ≤ t ∧ t < j + 1 + Ws.length) :=
            bdec_congr hcond
          have hidx : (W :: Ws).getD (t - j) [] =
              Ws.getD (t - (j + 1)) [] := by
            have hpos : t - j ≠ 0 := Nat.ne_of_gt (Nat.sub_pos_of_lt hgt)
            have hval : t - j = (t - (j + 1)) + 1 := by
              rw [Nat.sub_succ']
              exact (Nat.sub_one_add_one hpos).symm
            rw [hval, List.getD_cons_succ]
          have hne : bdec (t = j) = false := bdec_false.mpr htj
          rw [hidx, hdec, hne]
          simp only [Bool.false_and, Bool.false_or]

lemma chooseBr_testBit (x : Nat) (ws : List (List Nat)) (t : Nat)
    (ht : t < ws.length) :
    (chooseBr x ws).testBit t = !(allNot x (ws.getD t [])) := by
  unfold chooseBr
  rw [chooseBrGo_testBit x ws 0 t]
  have hcond : 0 ≤ t ∧ t < 0 + ws.length :=
    ⟨Nat.zero_le t, by simpa using ht⟩
  have hsub : t - 0 = t := by simp only [Nat.sub_zero]
  rw [hsub, bdec_true.mpr hcond, Bool.true_and]

lemma chooseBrGo_lt (x : Nat) : ∀ (ws : List (List Nat)) (j : Nat),
    chooseBrGo x j ws < 2^(j + ws.length) := by
  intro ws
  induction ws with
  | nil =>
      intro j
      simp [chooseBrGo]
  | cons W Ws ih =>
      intro j
      unfold chooseBrGo
      apply Nat.or_lt_two_pow
      · by_cases hA : allNot x W = true
        · have hpos : 0 < 2^(j + (W :: Ws).length) := Nat.two_pow_pos _
          simpa [hA] using hpos
        · have hAf : allNot x W = false := Bool.eq_false_iff.mpr hA
          simp only [hAf, Bool.false_eq_true, ite_false]
          have hpow : (1 <<< j) = 2^j := by simp [Nat.shiftLeft_eq]
          rw [hpow]
          apply Nat.pow_lt_pow_right (by norm_num : 1 < 2)
          simp [List.length_cons]
      · have h := ih (j+1)
        have heq : (j + 1) + Ws.length = j + (W :: Ws).length := by
          rw [List.length_cons]
          ac_rfl
        rwa [heq] at h

lemma chooseBr_lt (x : Nat) (ws : List (List Nat)) (hlen : ws.length = 5) :
    chooseBr x ws < 32 := by
  unfold chooseBr
  have h := chooseBrGo_lt x ws 0
  rw [hlen] at h
  simpa using h

lemma orth_zero_of_rank (c : SCert) (hvalid : ValidCert c)
    (x : Nat) (hxlt : x < 2^20)
    (horth : ∀ u ∈ c.ws.flatten, dotBit u x = false) : x = 0 := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.zero_testBit]
  by_cases hj : j < 20
  · let i : Fin 20 := ⟨j, hj⟩
    have hr := hvalid.rankEq i.val hj
    have hx := dotBit_xorLinear (c.rankCombos.getD i.val 0) c.ws.flatten x horth
    rw [hr, dotBit_single i x] at hx
    exact hx
  · have hjle : 20 ≤ j := Nat.le_of_not_gt hj
    have hle : 2^20 ≤ 2^j := Nat.pow_le_pow_right Nat.zero_lt_two hjle
    exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hxlt hle)

end S0Finite
end Monomial
end ZpdAffineRank
