import Research.Zpd.AffineRankMonomialS0Core

/-!
# Linear algebra over `F₂` for the twenty-bit code space
-/

set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace ZpdAffineRank
namespace Monomial
namespace S0Finite

open S0Bits

abbrev Vec20 := Fin 20 → ZMod 2

/-- The bit `i` of a natural number as an element of `ZMod 2`. -/
def bitZ (a : Nat) (i : Fin 20) : ZMod 2 :=
  if a.testBit i.val then 1 else 0

/-- A natural number as a twenty-bit vector over `ZMod 2`. -/
def vecOfNat (x : Nat) : Vec20 := fun i => bitZ x i

/-- Standard dot product on `Vec20`. -/
def dotVec (u x : Vec20) : ZMod 2 := ∑ i : Fin 20, u i * x i

lemma zmod2_one_ne_zero : (1 : ZMod 2) ≠ 0 := by
  intro h
  have hv := congrArg ZMod.val h
  simp [ZMod.val_one] at hv

lemma zmod2_bool_eq_zero (b : Bool) :
    (if b then (1 : ZMod 2) else 0) = 0 ↔ b = false := by
  cases b
  · simp only [Bool.false_eq_true, if_false, true_iff]
  · simp only [if_true, Bool.true_eq_false, false_iff, zmod2_one_ne_zero]

lemma zmod2_bool_inj (b c : Bool) :
    (if b then (1 : ZMod 2) else 0) = (if c then 1 else 0) → b = c := by
  cases b <;> cases c <;> simp [zmod2_one_ne_zero]

lemma boolXor_zmod (b c : Bool) :
    (if xor b c then (1 : ZMod 2) else 0) =
      (if b then 1 else 0) + (if c then 1 else 0) := by
  cases b <;> cases c <;> simp [Bool.xor, CharTwo.add_self_eq_zero]

lemma bitZ_xor (a b : Nat) (i : Fin 20) :
    bitZ (a ^^^ b) i = bitZ a i + bitZ b i := by
  unfold bitZ
  rw [Nat.testBit_xor]
  exact boolXor_zmod (a.testBit i.val) (b.testBit i.val)

lemma vecOfNat_xor (a b : Nat) :
    vecOfNat (a ^^^ b) = vecOfNat a + vecOfNat b := by
  funext i
  exact bitZ_xor a b i

lemma vecOfNat_zero : vecOfNat 0 = 0 := by
  funext i
  unfold vecOfNat bitZ
  rw [Nat.zero_testBit]
  rfl

lemma xorBits_sum (a : Nat) :
    ∀ n : Nat,
      (∑ i : Fin n, (if a.testBit i.val then (1 : ZMod 2) else 0)) =
        (if xorBits a n then 1 else 0) := by
  intro n
  induction n generalizing a with
  | zero =>
      simp [xorBits]
  | succ n ih =>
      rw [Fin.sum_univ_succ]
      have h0 : (if a.testBit (0 : Fin (n+1)).val then (1 : ZMod 2) else 0) =
          (if a.testBit 0 then 1 else 0) := by
        rfl
      rw [h0]
      have hshift : ∀ i : Fin n,
          (if a.testBit i.succ.val then (1 : ZMod 2) else 0) =
            (if (a >>> 1).testBit i.val then 1 else 0) := by
        intro i
        have hval : i.succ.val = 1 + i.val := by simp [Nat.add_comm]
        rw [hval, Nat.testBit_shiftRight]
      simp_rw [hshift]
      rw [ih (a >>> 1)]
      simp only [xorBits]
      exact (boolXor_zmod (a.testBit 0) (xorBits (a >>> 1) n)).symm

lemma dotVec_vecOfNat (u x : Nat) :
    dotVec (vecOfNat u) (vecOfNat x) = if dotBit u x then (1 : ZMod 2) else 0 := by
  unfold dotVec vecOfNat bitZ dotBit
  have hsum : (∑ i : Fin 20,
      (if u.testBit i.val then (1 : ZMod 2) else 0) *
        (if x.testBit i.val then 1 else 0)) =
      ∑ i : Fin 20, (if (u &&& x).testBit i.val then (1 : ZMod 2) else 0) := by
    apply Finset.sum_congr rfl
    intro i _
    rw [Nat.testBit_and]
    cases u.testBit i.val <;> cases x.testBit i.val <;> simp
  rw [hsum]
  exact xorBits_sum (u &&& x) 20

lemma dotVec_add_left (u v x : Vec20) :
    dotVec (u + v) x = dotVec u x + dotVec v x := by
  unfold dotVec
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [Pi.add_apply, add_mul]

lemma dotVec_add_right (u x y : Vec20) :
    dotVec u (x + y) = dotVec u x + dotVec u y := by
  unfold dotVec
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [Pi.add_apply, mul_add]

lemma dotVec_zero_left (x : Vec20) : dotVec 0 x = 0 := by
  unfold dotVec
  simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero]

lemma dotVec_zero_right (u : Vec20) : dotVec u 0 = 0 := by
  unfold dotVec
  simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero]

lemma dotBit_iff_dotVec (u x : Nat) :
    dotBit u x = false ↔ dotVec (vecOfNat u) (vecOfNat x) = 0 := by
  rw [dotVec_vecOfNat]
  exact (zmod2_bool_eq_zero (dotBit u x)).symm

lemma dotBit_of_zero_dotVec (u x : Nat)
    (h : dotVec (vecOfNat u) (vecOfNat x) = 0) : dotBit u x = false :=
  (dotBit_iff_dotVec u x).mpr h

lemma dotVec_of_dotBit_false (u x : Nat)
    (h : dotBit u x = false) : dotVec (vecOfNat u) (vecOfNat x) = 0 :=
  (dotBit_iff_dotVec u x).mp h

lemma dotVec_vecOfNat_xor_left (u v x : Nat) :
    dotVec (vecOfNat (u ^^^ v)) (vecOfNat x) =
      dotVec (vecOfNat u) (vecOfNat x) + dotVec (vecOfNat v) (vecOfNat x) := by
  rw [vecOfNat_xor]
  exact dotVec_add_left _ _ _

lemma dotVec_vecOfNat_xor_right (u x y : Nat) :
    dotVec (vecOfNat u) (vecOfNat (x ^^^ y)) =
      dotVec (vecOfNat u) (vecOfNat x) + dotVec (vecOfNat u) (vecOfNat y) := by
  rw [vecOfNat_xor]
  exact dotVec_add_right _ _ _

/-- XOR of a list of natural masks selected by the bits of `comb`. -/
def xorLinear : Nat → List Nat → Nat
  | _, [] => 0
  | comb, m::ms =>
      (if comb.testBit 0 then m else 0) ^^^ xorLinear (comb >>> 1) ms

/-- Vector-level version of `xorLinear`. -/
def vecLinear : Nat → List Vec20 → Vec20
  | _, [] => 0
  | comb, v::vs =>
      (if comb.testBit 0 then v else 0) + vecLinear (comb >>> 1) vs

lemma vecOfNat_xorLinear (comb : Nat) : ∀ (l : List Nat),
    vecOfNat (xorLinear comb l) = vecLinear comb (l.map vecOfNat) := by
  intro l
  induction l generalizing comb with
  | nil => simp [xorLinear, vecLinear, vecOfNat_zero]
  | cons m ms ih =>
      rw [List.map_cons]
      change (vecOfNat ((if comb.testBit 0 then m else 0) ^^^ xorLinear (comb >>> 1) ms)) =
        (if comb.testBit 0 then vecOfNat m else 0) + vecLinear (comb >>> 1) (List.map vecOfNat ms)
      rw [vecOfNat_xor, ih (comb >>> 1)]
      by_cases hb : (comb.testBit 0) = true
      · rw [if_pos hb, if_pos hb]
      · rw [if_neg hb, if_neg hb, vecOfNat_zero, zero_add]

lemma dotVec_vecLinear_zero (comb : Nat) (l : List Vec20) (x : Vec20)
    (h : ∀ v ∈ l, dotVec v x = 0) :
    dotVec (vecLinear comb l) x = 0 := by
  induction l generalizing comb with
  | nil => simp [vecLinear, dotVec_zero_left]
  | cons v vs ih =>
      rw [vecLinear, dotVec_add_left]
      have hv : dotVec v x = 0 := h v (List.mem_cons_self ..)
      have hvs : ∀ w ∈ vs, dotVec w x = 0 :=
        fun w hw => h w (List.mem_cons_of_mem _ hw)
      rw [ih (comb >>> 1) hvs]
      by_cases hb : (comb.testBit 0) = true
      · rw [if_pos hb, hv, add_zero]
      · rw [if_neg hb, dotVec_zero_left, zero_add]

lemma dotBit_zero_left (x : Nat) : dotBit 0 x = false := by
  rw [dotBit_iff_dotVec, vecOfNat_zero]
  exact dotVec_zero_left _

lemma dotBit_zero_right (u : Nat) : dotBit u 0 = false := by
  rw [dotBit_iff_dotVec]
  have : vecOfNat 0 = 0 := vecOfNat_zero
  rw [this, dotVec_zero_right]

lemma dotBit_xor_line_left (u v x : Nat) :
    dotBit (u ^^^ v) x = xor (dotBit u x) (dotBit v x) := by
  have h := dotVec_vecOfNat_xor_left u v x
  rw [dotVec_vecOfNat, dotVec_vecOfNat, dotVec_vecOfNat] at h
  rw [← boolXor_zmod] at h
  exact zmod2_bool_inj _ _ h

lemma dotBit_xor_line_right (u x y : Nat) :
    dotBit u (x ^^^ y) = xor (dotBit u x) (dotBit u y) := by
  have h := dotVec_vecOfNat_xor_right u x y
  rw [dotVec_vecOfNat, dotVec_vecOfNat, dotVec_vecOfNat] at h
  rw [← boolXor_zmod] at h
  exact zmod2_bool_inj _ _ h

lemma dotBit_xorLinear (comb : Nat) (l : List Nat) (x : Nat)
    (h : ∀ u ∈ l, dotBit u x = false) :
    dotBit (xorLinear comb l) x = false := by
  have hv : vecOfNat (xorLinear comb l) = vecLinear comb (l.map vecOfNat) :=
    vecOfNat_xorLinear comb l
  rw [dotBit_iff_dotVec, hv]
  apply dotVec_vecLinear_zero
  intro v hv
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
  exact dotVec_of_dotBit_false u x (h u hu)

lemma dotBit_single (i : Fin 20) (x : Nat) :
    dotBit (1 <<< i.val) x = x.testBit i.val := by
  have hpow : (1 <<< i.val) = 2^i.val := by simp [Nat.shiftLeft_eq]
  have hvec : vecOfNat (1 <<< i.val) = Pi.single i (1 : ZMod 2) := by
    funext j
    unfold vecOfNat bitZ
    rw [hpow, Nat.testBit_two_pow]
    by_cases hji : j = i
    · subst hji
      simp [bdec, Pi.single_eq_same]
    · have hij : i ≠ j := fun h => hji h.symm
      have hval : i.val ≠ j.val := fun h => hij (Fin.ext h)
      simp [hji, hij, hval, Pi.single_eq_of_ne hij]
  have hdot : dotVec (vecOfNat (1 <<< i.val)) (vecOfNat x) = vecOfNat x i := by
    rw [hvec]
    unfold dotVec
    rw [Finset.sum_eq_single i]
    · simp [Pi.single_eq_same]
    · intro j _ hji
      simp [Pi.single_eq_of_ne hji, zero_mul]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  have h1 := dotVec_vecOfNat (1 <<< i.val) x
  rw [hdot] at h1
  apply zmod2_bool_inj (dotBit (1 <<< i.val) x) (x.testBit i.val)
  rw [← h1]
  unfold vecOfNat bitZ
  rfl

end S0Finite
end Monomial
end ZpdAffineRank
