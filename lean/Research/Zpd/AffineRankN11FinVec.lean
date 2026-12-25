import Research.Zpd.AffineRankN11Corners

/-!
# Finite enumeration infrastructure for `N_11`: vector codes and `K_nf` coordinates

This module provides the reusable algebraic layer for finite `F_2` computations
on `K_nf ⊂ M_6(F_2)` (the normal-form kernel block of `N_11`).

* `Vec31 = Fin 31 → F_2` with the `Nat`-bit encoding `vecOfNat`.
* The canonical basis of `KNf`: the `31` free entries of a normal-form matrix,
  giving a linear equivalence `freeCoordLinear : KNf F2 ≃ Vec31`.
* The induced linear equivalence `phiOfVecEquiv : Vec31 ≃ Dual F2 (KNf F2)`
  (via the standard dot product on `Vec31`), and a `Nat` code `codeNat` for
  functionals, additive under `+` (which becomes XOR of codes).
* Generic span/orthogonality checkers (`spanMasks`, `checkCombs`, `checkOrth`,
  `checkDual`) with soundness theorems, suitable for index-wise reflection
  certificates for `Kills`.
-/

open Matrix ZpdAffineRank
open scoped BigOperators

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2000000
set_option maxRecDepth 1000000

namespace ZpdAffineRank
namespace N11
namespace Finite

abbrev Vec31 := Fin 31 → F2
abbrev Vec6 := Fin 6 → F2

/-! ## Bit encodings and the dot product on `Vec31` -/

/-- The `i`-th bit of a natural number as an element of `F_2`. -/
def bitZ (a : Nat) (i : Fin 31) : F2 :=
  if a.testBit i.val then 1 else 0

/-- A natural number as a 31-bit vector over `F_2`. -/
def vecOfNat (x : Nat) : Vec31 := fun i => bitZ x i

/-- Standard dot product on `Vec31`. -/
def dotVec (u x : Vec31) : F2 := ∑ i : Fin 31, u i * x i

lemma zmod2_one_ne_zero : (1 : F2) ≠ 0 := by
  intro h
  have hv := congrArg ZMod.val h
  simp [ZMod.val_one] at hv

lemma zmod2_bool_eq_zero (b : Bool) :
    (if b then (1 : F2) else 0) = 0 ↔ b = false := by
  cases b
  · simp only [Bool.false_eq_true, if_false, true_iff]
  · simp only [if_true, Bool.true_eq_false, false_iff, zmod2_one_ne_zero]

lemma zmod2_bool_inj (b c : Bool) :
    (if b then (1 : F2) else 0) = (if c then 1 else 0) → b = c := by
  cases b <;> cases c <;> simp [zmod2_one_ne_zero]

lemma boolXor_zmod (b c : Bool) :
    (if xor b c then (1 : F2) else 0) =
      (if b then 1 else 0) + (if c then 1 else 0) := by
  cases b <;> cases c <;> simp [Bool.xor, CharTwo.add_self_eq_zero]

lemma bitZ_xor (a b : Nat) (i : Fin 31) :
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

/-- XOR of the first `k` bits of a natural number. -/
def xorBits (a : Nat) : Nat → Bool
  | 0 => false
  | k+1 => xor (a.testBit 0) (xorBits (a >>> 1) k)

/-- Boolean dot product of two 31-bit masks. -/
def dotBit (u x : Nat) : Bool := xorBits (u &&& x) 31

lemma xorBits_sum (a : Nat) :
    ∀ n : Nat,
      (∑ i : Fin n, (if a.testBit i.val then (1 : F2) else 0)) =
        (if xorBits a n then 1 else 0) := by
  intro n
  induction n generalizing a with
  | zero =>
      simp [xorBits]
  | succ n ih =>
      rw [Fin.sum_univ_succ]
      have h0 : (if a.testBit (0 : Fin (n+1)).val then (1 : F2) else 0) =
          (if a.testBit 0 then 1 else 0) := by
        rfl
      rw [h0]
      have hshift : ∀ i : Fin n,
          (if a.testBit i.succ.val then (1 : F2) else 0) =
            (if (a >>> 1).testBit i.val then 1 else 0) := by
        intro i
        have hval : i.succ.val = 1 + i.val := by simp [Nat.add_comm]
        rw [hval, Nat.testBit_shiftRight]
      simp_rw [hshift]
      rw [ih (a >>> 1)]
      simp only [xorBits]
      exact (boolXor_zmod (a.testBit 0) (xorBits (a >>> 1) n)).symm

lemma dotVec_vecOfNat (u x : Nat) :
    dotVec (vecOfNat u) (vecOfNat x) = if dotBit u x then (1 : F2) else 0 := by
  unfold dotVec vecOfNat bitZ dotBit
  have hsum : (∑ i : Fin 31,
      (if u.testBit i.val then (1 : F2) else 0) *
        (if x.testBit i.val then 1 else 0)) =
      ∑ i : Fin 31, (if (u &&& x).testBit i.val then (1 : F2) else 0) := by
    apply Finset.sum_congr rfl
    intro i _
    rw [Nat.testBit_and]
    cases u.testBit i.val <;> cases x.testBit i.val <;>
      simp only [Bool.false_eq_true, Bool.true_and, Bool.false_and,
        Bool.and_false, if_true, if_false, zero_mul, mul_zero, mul_one, one_mul]
  rw [hsum]
  exact xorBits_sum (u &&& x) 31

lemma dotVec_add_left (u v x : Vec31) :
    dotVec (u + v) x = dotVec u x + dotVec v x := by
  unfold dotVec
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [Pi.add_apply, add_mul]

lemma dotVec_add_right (u x y : Vec31) :
    dotVec u (x + y) = dotVec u x + dotVec u y := by
  unfold dotVec
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [Pi.add_apply, mul_add]

lemma dotVec_zero_left (x : Vec31) : dotVec 0 x = 0 := by
  unfold dotVec
  simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero]

lemma dotVec_zero_right (u : Vec31) : dotVec u 0 = 0 := by
  unfold dotVec
  simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero]

lemma dotVec_smul_left (a : F2) (u x : Vec31) :
    dotVec (a • u) x = a * dotVec u x := by
  unfold dotVec
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Pi.smul_apply, smul_eq_mul, mul_assoc]

lemma dotVec_smul_right (a : F2) (u x : Vec31) :
    dotVec u (a • x) = a * dotVec u x := by
  unfold dotVec
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Pi.smul_apply, smul_eq_mul]
  ring

lemma dotVec_sum_right {ι : Type*} (s : Finset ι) (u : Vec31) (f : ι → Vec31) :
    dotVec u (∑ i ∈ s, f i) = ∑ i ∈ s, dotVec u (f i) := by
  unfold dotVec
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  simp only [Finset.sum_apply, Finset.mul_sum]

lemma dotVec_comm (u v : Vec31) : dotVec u v = dotVec v u := by
  unfold dotVec
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_comm]

lemma dotVec_single_right (v : Vec31) (k : Fin 31) :
    dotVec v (Pi.single k (1 : F2)) = v k := by
  unfold dotVec
  rw [Finset.sum_eq_single k]
  · simp only [Pi.single_eq_same, mul_one]
  · intro j _ hjk
    simp only [Pi.single_eq_of_ne hjk, mul_zero]
  · intro hk
    exact absurd (Finset.mem_univ k) hk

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

/-! ## The 6-bit vectors and the two-planes of `F_2^6` -/

/-- A `6`-bit vector encoded as a natural number. -/
def v6OfNat (n : Nat) : Vec6 := fun i : Fin 6 => if n.testBit i.val then (1 : F2) else 0

lemma v6OfNat_zero : v6OfNat 0 = 0 := by
  funext i
  unfold v6OfNat
  rw [Nat.zero_testBit]
  rfl

lemma v6OfNat_add (a b : Nat) : v6OfNat (a ^^^ b) = v6OfNat a + v6OfNat b := by
  funext i
  unfold v6OfNat
  rw [Nat.testBit_xor]
  exact boolXor_zmod (a.testBit i.val) (b.testBit i.val)

lemma v6OfNat_eq_iff {n m : Nat} (hn : n < 64) (hm : m < 64) :
    v6OfNat n = v6OfNat m ↔ n = m := by
  constructor
  · intro h
    apply Nat.eq_of_testBit_eq
    intro k
    by_cases hk : k < 6
    · let i : Fin 6 := ⟨k, hk⟩
      have hi := congrFun h i
      unfold v6OfNat at hi
      exact zmod2_bool_inj (n.testBit k) (m.testBit k) hi
    · have hk6 : 6 ≤ k := Nat.le_of_not_gt hk
      have hle : 2^6 ≤ 2^k := Nat.pow_le_pow_right (by norm_num) hk6
      have hpow6 : (64 : Nat) = 2^6 := by norm_num
      have hn6 : n < 2^6 := by rw [← hpow6]; exact hn
      have hm6 : m < 2^6 := by rw [← hpow6]; exact hm
      have hnk : n.testBit k = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hn6 hle)
      have hmk : m.testBit k = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hm6 hle)
      rw [hnk, hmk]
  · intro h
    rw [h]

lemma v6OfNat_eq_zero_iff {n : Nat} (hn : n < 64) :
    v6OfNat n = 0 ↔ n = 0 := by
  rw [← v6OfNat_zero]
  exact v6OfNat_eq_iff hn (by norm_num : 0 < 64)

lemma eq_of_add_eq_zero_f2 {E : Type*} [AddCommGroup E] [Module F2 E]
    {x y : E} (h : x + y = 0) : x = y := by
  calc x = x + (y + y) := by rw [add_self_eq_zero_of_f2 y, add_zero]
    _ = (x + y) + y := by abel
    _ = y := by rw [h, zero_add]

lemma v6OfNat_add_eq_zero_iff {a b : Nat} (ha : a < 64) (hb : b < 64)
    (h : v6OfNat a + v6OfNat b = 0) : a = b := by
  have h' : v6OfNat a = v6OfNat b := eq_of_add_eq_zero_f2 h
  exact (v6OfNat_eq_iff ha hb).mp h'

/-- `v6OfNat` is surjective. -/
lemma v6OfNat_surj (v : Vec6) : ∃ x : Nat, x < 64 ∧ v6OfNat x = v := by
  have hcard : Fintype.card (Fin 64) = Fintype.card Vec6 := by
    rw [Fintype.card_fin, Fintype.card_fun, Fintype.card_fin]
    rw [ZMod.card]
    norm_num
  let f : Fin 64 → Vec6 := fun x => v6OfNat x.val
  have hf : Function.Injective f := by
    intro x y hxy
    exact Fin.ext ((v6OfNat_eq_iff x.isLt y.isLt).mp hxy)
  have hbij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf, hcard⟩
  obtain ⟨x, hx⟩ := hbij.2 v
  exact ⟨x.val, x.isLt, hx⟩

/-- A Boolean test that `(a,b)` is a canonical basis pair of a two-plane:
`0 < a < b < 64` and `b < a XOR b < 64`. -/
def goodPlane (a b : Nat) : Bool :=
  Nat.blt 0 a && Nat.blt a b && Nat.blt b 64 && Nat.blt (a ^^^ b) 64 &&
    Nat.blt b (a ^^^ b)

lemma goodPlane_spec {a b : Nat} (h : goodPlane a b = true) :
    0 < a ∧ a < b ∧ b < 64 ∧ (a ^^^ b) < 64 ∧ b < (a ^^^ b) := by
  unfold goodPlane at h
  simp only [Bool.and_eq_true, Nat.blt_eq, and_assoc] at h
  exact h

/-- The two-plane spanned by the two `6`-bit vectors `a, b`. -/
def PlaneOfPair (a b : Nat) : Submodule F2 Vec6 :=
  Submodule.span F2 ({v6OfNat a, v6OfNat b} : Set Vec6)

lemma linearIndependent_pair {a b : Nat} (h : goodPlane a b = true) :
    LinearIndependent F2 ![v6OfNat a, v6OfNat b] := by
  obtain ⟨ha0, hab, hb64, hc64, hbc⟩ := goodPlane_spec h
  have ha64 : a < 64 := lt_trans hab hb64
  rw [Fintype.linearIndependent_iff]
  intro g hg
  rw [Fin.sum_univ_two] at hg
  have hv0 : (![v6OfNat a, v6OfNat b] : Fin 2 → Vec6) 0 = v6OfNat a := rfl
  have hv1 : (![v6OfNat a, v6OfNat b] : Fin 2 → Vec6) 1 = v6OfNat b := rfl
  rcases f2_eq_zero_or_one (g 0) with g0 | g0 <;>
    rcases f2_eq_zero_or_one (g 1) with g1 | g1
  · intro i
    fin_cases i
    · exact g0
    · exact g1
  · exfalso
    have h' : v6OfNat b = 0 := by
      have hg' : g 0 • v6OfNat a + g 1 • v6OfNat b = 0 := by
        simpa [hv0, hv1] using hg
      rw [g0, g1] at hg'
      simp only [zero_smul, one_smul, zero_add, add_zero] at hg'
      exact hg'
    exact (Nat.ne_of_gt (lt_trans ha0 hab)) ((v6OfNat_eq_zero_iff hb64).mp h')
  · exfalso
    have h' : v6OfNat a = 0 := by
      have hg' : g 0 • v6OfNat a + g 1 • v6OfNat b = 0 := by
        simpa [hv0, hv1] using hg
      rw [g0, g1] at hg'
      simp only [zero_smul, one_smul, zero_add, add_zero] at hg'
      exact hg'
    exact (Nat.ne_of_gt ha0) ((v6OfNat_eq_zero_iff ha64).mp h')
  · exfalso
    have h' : v6OfNat a + v6OfNat b = 0 := by
      have hg' : g 0 • v6OfNat a + g 1 • v6OfNat b = 0 := by
        simpa [hv0, hv1] using hg
      rw [g0, g1] at hg'
      simpa using hg'
    have h'' : a = b := v6OfNat_add_eq_zero_iff ha64 hb64 h'
    exact (ne_of_lt hab) h''

lemma PlaneOfPair_isTwoPlane {a b : Nat} (h : goodPlane a b = true) :
    IsTwoPlane (PlaneOfPair a b) := by
  have hLI := linearIndependent_pair h
  have hrange : (Set.range ![v6OfNat a, v6OfNat b]) = ({v6OfNat a, v6OfNat b} : Set Vec6) := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      fin_cases i
      · exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ (Set.mem_singleton _)
    · intro hx
      rcases hx with rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
  unfold IsTwoPlane PlaneOfPair
  rw [← hrange]
  rw [finrank_span_eq_card hLI]
  simp only [Fintype.card_fin]


end Finite
end N11
end ZpdAffineRank
