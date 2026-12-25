import Research.Zpd.AffineRankMonomialS1ZeroCore
import Research.Zpd.AffineRankMonomialCover11Span
import Research.Zpd.AffineRankMonomialCover11Dim
import Research.Zpd.AffineRankMonomialS2Main
import Research.Zpd.AffineRankMonomialCodim2Proof
import Research.Zpd.PaperAffineRankMonomial
import Research.Zpd.AffineRankMonomialS1Data

set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option linter.unusedVariables false

open Matrix
open scoped BigOperators Matrix

namespace ZpdAffineRank
namespace Monomial
namespace S1

abbrev K2 := F2

def bitF2 (b : Bool) : F2 := if b then 1 else 0

/-! ### Basic F2 bit facts -/

lemma f2_eq_zero_or_one (x : F2) : x = 0 ∨ x = 1 := by
  have hx : (x.val : F2) = x := ZMod.natCast_zmod_val x
  have hlt : x.val < 2 := ZMod.val_lt x
  have hcases : x.val = 0 ∨ x.val = 1 := by
    by_cases h0 : x.val = 0
    · exact Or.inl h0
    · right
      have hle : x.val ≤ 1 := Nat.lt_succ_iff.mp hlt
      have hpos : 0 < x.val := Nat.pos_of_ne_zero h0
      exact Nat.le_antisymm hle hpos
  rcases hcases with h | h
  · left; rw [← hx, h]; norm_num
  · right; rw [← hx, h]; norm_num

lemma f2_one_add_one : (1 : F2) + 1 = 0 := by
  have h : (2 : F2) = 0 := CharP.cast_eq_zero F2 2
  rwa [← one_add_one_eq_two] at h

lemma f2_if_bne (a b : Bool) :
    bitF2 (a != b) = bitF2 a + bitF2 b := by
  cases a <;> cases b <;>
    simp only [bitF2, Bool.false_bne, Bool.bne_false, Bool.true_bne, Bool.bne_true,
      Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_true, ite_false,
      zero_add, add_zero, f2_one_add_one]

lemma f2_if_bne_ite (a b : Bool) :
    (if (a != b) then (1 : F2) else 0) =
      (if a then (1 : F2) else 0) + (if b then (1 : F2) else 0) := by
  have h := f2_if_bne a b
  unfold bitF2 at h
  exact h

lemma f2_if_eq_one (x : F2) : (if x = 1 then (1 : F2) else 0) = x := by
  rcases f2_eq_zero_or_one x with h | h
  · rw [h]
    simp only [zero_ne_one, ite_false]
  · rw [h]
    simp only [ite_true]

/-! ### Encoding a function `Fin 20 → Bool` as a 20-bit natural -/

def maskOfBits20 (b : Fin 20 → Bool) : Nat :=
  (Nat.bit (b 0) (Nat.bit (b 1) (Nat.bit (b 2) (Nat.bit (b 3) (Nat.bit (b 4) (Nat.bit (b 5) (Nat.bit (b 6) (Nat.bit (b 7) (Nat.bit (b 8) (Nat.bit (b 9) (Nat.bit (b 10) (Nat.bit (b 11) (Nat.bit (b 12) (Nat.bit (b 13) (Nat.bit (b 14) (Nat.bit (b 15) (Nat.bit (b 16) (Nat.bit (b 17) (Nat.bit (b 18) (Nat.bit (b 19) 0))))))))))))))))))))

lemma maskOfBits20_testBit (b : Fin 20 → Bool) (j : Fin 20) :
    (maskOfBits20 b).testBit j.val = b j := by
  fin_cases j <;>
    simp only [maskOfBits20, Nat.testBit_bit_zero, Nat.testBit_bit_succ] <;>
    first | rfl | (congr 1; exact Fin.ext rfl)

lemma maskOfBits20_lt (b : Fin 20 → Bool) : maskOfBits20 b < 2 ^ 20 := by
  unfold maskOfBits20
  repeat rw [Nat.bit_lt_two_pow_succ_iff]
  norm_num

/-! ### Vector/mask pairing in `F₂^20` -/

def pairF2 (v w : Fin 20 → F2) : F2 := ∑ j : Fin 20, v j * w j

lemma foldl_bne_bitF2 (l : List Nat) (f : Nat → Bool) (acc : Bool) :
    bitF2 (l.foldl (fun a j => a != f j) acc) =
      bitF2 acc + (l.map (fun j => bitF2 (f j))).sum := by
  induction l generalizing acc with
  | nil => simp only [List.foldl_nil, List.map_nil, List.sum_nil, add_zero]
  | cons x xs ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    rw [ih (acc != f x), f2_if_bne]
    ring

lemma finset_sum_range_eq_list_sum (n : Nat) (f : Nat → F2) :
    (∑ i ∈ Finset.range n, f i) = ((List.range n).map f).sum := by
  induction n with
  | zero => simp only [Finset.range_zero, Finset.sum_empty, List.range_zero, List.map_nil, List.sum_nil]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, List.range_succ, List.map_append]
    simp only [List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil,
      add_zero]

lemma pairF2_maskVec (a b : Nat) :
    pairF2 (Zpd.MonomialCover11.maskVec (K := F2) a)
           (Zpd.MonomialCover11.maskVec (K := F2) b) =
      bitF2 (S1ZeroData.parityMask a b) := by
  unfold pairF2
  have hsum : (∑ j : Fin 20,
      Zpd.MonomialCover11.maskVec (K := F2) a j *
      Zpd.MonomialCover11.maskVec (K := F2) b j) =
      ∑ j : Fin 20, (if a.testBit j.val && b.testBit j.val then (1 : F2) else 0) := by
    apply Finset.sum_congr rfl
    intro j _
    unfold Zpd.MonomialCover11.maskVec
    by_cases ha : a.testBit j.val <;> by_cases hb : b.testBit j.val <;>
      simp only [ha, hb, Bool.false_eq_true, ite_false, ite_true, one_mul, mul_zero,
        mul_one, zero_mul, Bool.and_false, Bool.and_true, Bool.false_and, Bool.true_and]
  rw [hsum]
  let f : Nat → Bool := fun j => a.testBit j && b.testBit j
  have hfold := foldl_bne_bitF2 (List.range 20) f false
  have hfold' : bitF2 (S1ZeroData.parityMask a b) =
      (List.map (fun j => bitF2 (f j)) (List.range 20)).sum := by
    unfold S1ZeroData.parityMask
    rw [hfold]
    have hb0 : bitF2 false = 0 := rfl
    rw [hb0, zero_add]
  rw [hfold']
  have hfin : (∑ j : Fin 20, (if f j.val then (1 : F2) else 0)) =
      ∑ j ∈ Finset.range 20, (if f j then (1 : F2) else 0) := by
    rw [Fin.sum_univ_eq_sum_range (fun j => if f j then (1 : F2) else 0) 20]
  change (∑ j : Fin 20, (if f j.val then (1 : F2) else 0)) = _
  rw [hfin, finset_sum_range_eq_list_sum]
  rfl
lemma bitF2_beq_one (x : F2) : bitF2 (x == 1) = x := by
  rcases f2_eq_zero_or_one x with h | h
  · rw [h]
    have hb : ((0 : F2) == 1) = false := rfl
    rw [hb]
    rfl
  · rw [h]
    have hb : ((1 : F2) == 1) = true := rfl
    rw [hb]
    rfl

lemma foldl_bne_and_comm (l : List Nat) (f g : Nat → Bool) (acc : Bool) :
    l.foldl (fun a j => a != (f j && g j)) acc =
      l.foldl (fun a j => a != (g j && f j)) acc := by
  induction l generalizing acc with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons]
    rw [Bool.and_comm (f x) (g x)]
    exact ih _

lemma parityMask_comm (a b : Nat) : S1ZeroData.parityMask a b = S1ZeroData.parityMask b a := by
  unfold S1ZeroData.parityMask
  exact foldl_bne_and_comm (List.range 20) (fun j => a.testBit j) (fun j => b.testBit j) false

lemma maskVec_apply_bitF2 (n : Nat) (k : Fin 20) :
    Zpd.MonomialCover11.maskVec (K := F2) n k = bitF2 (n.testBit k.val) := rfl

lemma maskVec_sum_standard (g : Nat) (hg : g < 2 ^ 20) :
    Zpd.MonomialCover11.maskVec (K := F2) g =
      ∑ k : Fin 20, (if g.testBit k.val then (1 : F2) else 0) •
        (Pi.single k (1 : F2) : Fin 20 → F2) := by
  funext j
  rw [Finset.sum_apply]
  rw [Finset.sum_eq_single j]
  · simp only [Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one,
      Zpd.MonomialCover11.maskVec]
  · intro k _ hkj
    have hne : ¬ (j = k) := fun h => hkj h.symm
    simp only [Pi.smul_apply, Pi.single_eq_of_ne hne, smul_zero, mul_zero]
  · intro hj
    exact (hj (Finset.mem_univ j)).elim

lemma freeMaskMat_apply (g : Nat) :
    freeCoordEquiv F2 (freeMaskMat (K := F2) g) =
      Zpd.MonomialCover11.maskVec (K := F2) g := by
  unfold freeMaskMat
  exact (freeCoordEquiv F2).apply_symm_apply _

lemma freeMaskMat_eq_of_maskVec_eq {g h : Nat}
    (heq : Zpd.MonomialCover11.maskVec (K := F2) g =
      Zpd.MonomialCover11.maskVec (K := F2) h) :
    freeMaskMat (K := F2) g = freeMaskMat (K := F2) h := by
  apply (freeCoordEquiv F2).injective
  rw [freeMaskMat_apply, freeMaskMat_apply, heq]

lemma freeMaskMat_add_mask (a b : Nat) :
    freeMaskMat (K := F2) (a ^^^ b) =
      freeMaskMat (K := F2) a + freeMaskMat (K := F2) b := by
  apply (freeCoordEquiv F2).injective
  rw [map_add, freeMaskMat_apply, freeMaskMat_apply, freeMaskMat_apply]
  exact Zpd.MonomialCover11.maskVec_natXor a b

lemma freeMaskMat_zero : freeMaskMat (K := F2) 0 = 0 := by
  apply (freeCoordEquiv F2).injective
  rw [map_zero, freeMaskMat_apply]
  exact Zpd.MonomialCover11.maskVec_zero

noncomputable def dualVec (φ : Module.Dual F2 (KSpace F2)) : Fin 20 → F2 :=
  fun k => φ (freeMaskMat (K := F2) (2 ^ k.val))

lemma eval_freeMaskMat (φ : Module.Dual F2 (KSpace F2)) (g : Nat) (hg : g < 2 ^ 20) :
    φ (freeMaskMat (K := F2) g) =
      ∑ k : Fin 20, (if g.testBit k.val then (1 : F2) else 0) * dualVec φ k := by
  have hmask := maskVec_sum_standard g hg
  have hpow : ∀ k : Fin 20,
      freeCoordEquiv F2 (freeMaskMat (K := F2) (2 ^ k.val)) =
        (Pi.single k (1 : F2) : Fin 20 → F2) := by
    intro k
    rw [freeMaskMat_apply]
    exact Zpd.MonomialCover11.maskVec_two_pow k
  have hfm : freeMaskMat (K := F2) g =
      ∑ k : Fin 20, (if g.testBit k.val then (1 : F2) else 0) •
        freeMaskMat (K := F2) (2 ^ k.val) := by
    apply (freeCoordEquiv F2).injective
    rw [map_sum]
    have hsum : (∑ k : Fin 20,
        freeCoordEquiv F2 ((if g.testBit k.val then (1 : F2) else 0) •
          freeMaskMat (K := F2) (2 ^ k.val))) =
        ∑ k : Fin 20, (if g.testBit k.val then (1 : F2) else 0) •
          (Pi.single k (1 : F2) : Fin 20 → F2) := by
      apply Finset.sum_congr rfl
      intro k _
      rw [map_smul, hpow k]
    rw [hsum, freeMaskMat_apply, ← hmask]
  rw [hfm, map_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [map_smul, smul_eq_mul]
  rfl

noncomputable def dualMask (φ : Module.Dual F2 (KSpace F2)) : Nat :=
  maskOfBits20 (fun k => dualVec φ k == 1)

lemma dualMask_testBit (φ : Module.Dual F2 (KSpace F2)) (k : Fin 20) :
    (dualMask φ).testBit k.val = (dualVec φ k == 1) :=
  maskOfBits20_testBit _ k

lemma dualMask_lt (φ : Module.Dual F2 (KSpace F2)) : dualMask φ < 2 ^ 20 :=
  maskOfBits20_lt _

lemma dualMask_eval (φ : Module.Dual F2 (KSpace F2)) (g : Nat) (hg : g < 2 ^ 20) :
    φ (freeMaskMat (K := F2) g) = bitF2 (S1ZeroData.parityMask (dualMask φ) g) := by
  rw [eval_freeMaskMat φ g hg]
  have hterm : (∑ k : Fin 20,
      (if g.testBit k.val then (1 : F2) else 0) * dualVec φ k) =
      pairF2 (Zpd.MonomialCover11.maskVec (K := F2) g)
             (Zpd.MonomialCover11.maskVec (K := F2) (dualMask φ)) := by
    unfold pairF2
    apply Finset.sum_congr rfl
    intro k _
    rw [maskVec_apply_bitF2, maskVec_apply_bitF2]
    rw [← bitF2_beq_one (dualVec φ k), ← dualMask_testBit φ k]
    unfold bitF2
    cases g.testBit k.val <;> cases (dualMask φ).testBit k.val <;>
      simp only [ite_true, ite_false, one_mul, mul_zero, mul_one, zero_mul, zero_add,
        add_zero]
  rw [hterm, pairF2_maskVec, parityMask_comm]

lemma freeMaskMat_pow_basis (φ : Module.Dual F2 (KSpace F2))
    (h : ∀ k : Fin 20, φ (freeMaskMat (K := F2) (2 ^ k.val)) = 0) : φ = 0 := by
  apply LinearMap.ext
  intro C
  have hpow : ∀ k : Fin 20,
      freeCoordEquiv F2 (freeMaskMat (K := F2) (2 ^ k.val)) =
        (Pi.single k (1 : F2) : Fin 20 → F2) := by
    intro k
    rw [freeMaskMat_apply]
    exact Zpd.MonomialCover11.maskVec_two_pow k
  have hvec : freeCoordEquiv F2 C =
      ∑ k : Fin 20, (freeCoordEquiv F2 C k) • (Pi.single k (1 : F2) : Fin 20 → F2) := by
    funext j
    rw [Finset.sum_apply]
    rw [Finset.sum_eq_single j]
    · simp only [Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
    · intro k _ hkj
      have hne : ¬ (j = k) := fun hh => hkj hh.symm
      simp only [Pi.smul_apply, Pi.single_eq_of_ne hne, smul_zero, mul_zero]
    · intro hj
      exact (hj (Finset.mem_univ j)).elim
  have hC : C = ∑ k : Fin 20,
      (freeCoordEquiv F2 C k) • freeMaskMat (K := F2) (2 ^ k.val) := by
    apply (freeCoordEquiv F2).injective
    rw [map_sum]
    have hsum : (∑ k : Fin 20,
        freeCoordEquiv F2 ((freeCoordEquiv F2 C k) •
          freeMaskMat (K := F2) (2 ^ k.val))) =
        ∑ k : Fin 20, (freeCoordEquiv F2 C k) •
          (Pi.single k (1 : F2) : Fin 20 → F2) := by
      apply Finset.sum_congr rfl
      intro k _
      rw [map_smul, hpow k]
    rw [hsum, ← hvec]
  rw [hC, map_sum]
  apply Finset.sum_eq_zero
  intro k _
  rw [map_smul, h k, smul_zero]

lemma dualMask_zero_iff (φ : Module.Dual F2 (KSpace F2)) :
    dualMask φ = 0 ↔ φ = 0 := by
  constructor
  · intro h0
    apply freeMaskMat_pow_basis
    intro k
    have hbit : (dualMask φ).testBit k.val = false := by rw [h0]; exact Nat.zero_testBit k.val
    rw [dualMask_testBit] at hbit
    have hx : dualVec φ k = 0 := by
      have h1 := bitF2_beq_one (dualVec φ k)
      rw [hbit] at h1
      exact h1.symm
    rw [dualVec] at hx
    exact hx
  · intro hφ
    apply Nat.eq_of_testBit_eq
    intro k
    by_cases hk : k < 20
    · let kf : Fin 20 := ⟨k, hk⟩
      have h1 := dualMask_testBit φ kf
      change (dualMask φ).testBit k = (dualVec φ kf == 1) at h1
      rw [h1]
      unfold dualVec
      rw [hφ]
      have hb : (((0 : Module.Dual F2 (KSpace F2)) (freeMaskMat (K := F2) (2 ^ kf.val))) == (1 : F2)) = false := rfl
      rw [hb]
      exact (Nat.zero_testBit k).symm
    · have hk20 : 20 ≤ k := Nat.le_of_not_gt hk
      have hlt : dualMask φ < 2 ^ k :=
        lt_of_lt_of_le (dualMask_lt φ)
          (Nat.pow_le_pow_right (Nat.zero_lt_succ 1) hk20)
      have hfalse : (dualMask φ).testBit k = false := Nat.testBit_lt_two_pow hlt
      rw [hfalse]
      exact (Nat.zero_testBit k).symm

lemma dualMask_injective : Function.Injective (dualMask : Module.Dual F2 (KSpace F2) → Nat) := by
  intro φ ψ h
  have hscale : ∀ k : Fin 20, dualVec φ k = dualVec ψ k := by
    intro k
    have hb := congrArg (fun n : Nat => n.testBit k.val) h
    rw [dualMask_testBit, dualMask_testBit] at hb
    exact (bitF2_beq_one (dualVec φ k)).symm.trans
      ((congrArg bitF2 hb).trans (bitF2_beq_one (dualVec ψ k)))
  apply sub_eq_zero.mp
  apply freeMaskMat_pow_basis
  intro k
  change φ (freeMaskMat (K := F2) (2 ^ k.val)) -
    ψ (freeMaskMat (K := F2) (2 ^ k.val)) = 0
  rw [sub_eq_zero]
  exact hscale k
lemma bitF2_eq_zero_iff (b : Bool) : bitF2 b = 0 ↔ b = false := by
  cases b with
  | false =>
    simp only [bitF2, Bool.false_eq_true, ite_false]
  | true =>
    simp only [bitF2]
    exact ⟨fun h => absurd h one_ne_zero, fun h => Bool.noConfusion h⟩

lemma freeMaskMat_expand (g : Nat) (hg : g < 2 ^ 20) :
    freeMaskMat (K := F2) g =
      ∑ k : Fin 20, (if g.testBit k.val then (1 : F2) else 0) •
        freeMaskMat (K := F2) (2 ^ k.val) := by
  have hmask := maskVec_sum_standard g hg
  have hpow : ∀ k : Fin 20,
      freeCoordEquiv F2 (freeMaskMat (K := F2) (2 ^ k.val)) =
        (Pi.single k (1 : F2) : Fin 20 → F2) := by
    intro k
    rw [freeMaskMat_apply]
    exact Zpd.MonomialCover11.maskVec_two_pow k
  apply (freeCoordEquiv F2).injective
  rw [map_sum]
  have hsum : (∑ k : Fin 20,
      freeCoordEquiv F2 ((if g.testBit k.val then (1 : F2) else 0) •
        freeMaskMat (K := F2) (2 ^ k.val))) =
      ∑ k : Fin 20, (if g.testBit k.val then (1 : F2) else 0) •
        (Pi.single k (1 : F2) : Fin 20 → F2) := by
    apply Finset.sum_congr rfl
    intro k _
    rw [map_smul, hpow k]
  rw [hsum, freeMaskMat_apply, ← hmask]

lemma freeMaskMat_vecMask (v : Fin 20 → F2) :
    freeMaskMat (K := F2) (maskOfBits20 (fun k => v k == 1)) =
      (freeCoordEquiv F2).symm v := by
  apply (freeCoordEquiv F2).injective
  rw [freeMaskMat_apply]
  funext k
  rw [maskVec_apply_bitF2, maskOfBits20_testBit]
  have hv : (freeCoordEquiv F2) ((freeCoordEquiv F2).symm v) = v :=
    (freeCoordEquiv F2).apply_symm_apply v
  rw [hv]
  exact bitF2_beq_one (v k)

noncomputable def rowLin (r : Fin 5) : KSpace F2 →ₗ[F2] V5 where
  toFun C := fun j => C.1 r j
  map_add' A B := by
    funext j
    rfl
  map_smul' a A := by
    funext j
    rfl

def dot5F2 (h : Nat) (r : Fin 5 → Bool) : F2 :=
  ∑ j : Fin 5, bitF2 (h.testBit j.val) * bitF2 (r j)

def rowEqMask (h : Nat) (r : Fin 5) : Nat :=
  maskOfBits20 (fun k => dot5F2 h (rowBit (2 ^ k.val) r) == 1)

lemma rowEqMask_testBit (h : Nat) (r : Fin 5) (k : Fin 20) :
    (rowEqMask h r).testBit k.val = (dot5F2 h (rowBit (2 ^ k.val) r) == 1) :=
  maskOfBits20_testBit _ k

lemma dot_vb_rowBit (h g : Nat) (r : Fin 5) :
    dot (vbNat F2 h) (fun j : Fin 5 => bitF2 (rowBit g r j)) =
      dot5F2 h (rowBit g r) := by
  unfold dot dot5F2 vbNat
  apply Finset.sum_congr rfl
  intro j _
  rfl

lemma dot_row_freeMaskMat_pow (h : Nat) (r : Fin 5) (k : Fin 20) :
    dot (vbNat F2 h) (rowLin r (freeMaskMat (K := F2) (2 ^ k.val))) =
      dot5F2 h (rowBit (2 ^ k.val) r) := by
  have hrow : rowLin r (freeMaskMat (K := F2) (2 ^ k.val)) =
      fun j : Fin 5 => bitF2 (rowBit (2 ^ k.val) r j) := by
    funext j
    have h := congrFun (freeMaskMat_row_eq (K := F2) (2 ^ k.val) r) j
    change (freeMaskMat (K := F2) (2 ^ k.val)).1 r j = bitF2 (rowBit (2 ^ k.val) r j)
    rw [h]
    rfl
  rw [hrow]
  exact dot_vb_rowBit h _ r

noncomputable def dotLin (h : Nat) : V5 →ₗ[F2] F2 where
  toFun w := dot (vbNat F2 h) w
  map_add' w₁ w₂ := by
    unfold dot
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [Pi.add_apply, mul_add]
  map_smul' a w := by
    unfold dot
    change (∑ i : Fin 5, vbNat F2 h i * (a * w i)) =
      a * (∑ i : Fin 5, vbNat F2 h i * w i)
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring

lemma rowEqMask_eval (h : Nat) (r : Fin 5) (g : Nat) (hg : g < 2 ^ 20) :
    dot (vbNat F2 h) (rowLin r (freeMaskMat (K := F2) g)) =
      bitF2 (S1ZeroData.parityMask (rowEqMask h r) g) := by
  rw [freeMaskMat_expand g hg, map_sum]
  have hsum : (∑ k : Fin 20, rowLin r ((if g.testBit k.val then (1 : F2) else 0) •
      freeMaskMat (K := F2) (2 ^ k.val))) =
      ∑ k : Fin 20, (if g.testBit k.val then (1 : F2) else 0) •
        rowLin r (freeMaskMat (K := F2) (2 ^ k.val)) := by
    apply Finset.sum_congr rfl
    intro k _
    rw [map_smul]
  rw [hsum]
  change (dotLin h) (∑ k : Fin 20,
      (if g.testBit k.val then (1 : F2) else 0) •
        rowLin r (freeMaskMat (K := F2) (2 ^ k.val))) = _
  rw [map_sum]
  have hsum2 : (∑ k : Fin 20, (dotLin h) ((if g.testBit k.val then (1 : F2) else 0) •
      rowLin r (freeMaskMat (K := F2) (2 ^ k.val)))) =
      ∑ k : Fin 20, (if g.testBit k.val then (1 : F2) else 0) *
        dot (vbNat F2 h) (rowLin r (freeMaskMat (K := F2) (2 ^ k.val))) := by
    apply Finset.sum_congr rfl
    intro k _
    rw [map_smul, smul_eq_mul]
    rfl
  rw [hsum2]
  have hterm : (∑ k : Fin 20,
      (if g.testBit k.val then (1 : F2) else 0) *
        dot (vbNat F2 h) (rowLin r (freeMaskMat (K := F2) (2 ^ k.val)))) =
      pairF2 (Zpd.MonomialCover11.maskVec (K := F2) g)
             (Zpd.MonomialCover11.maskVec (K := F2) (rowEqMask h r)) := by
    unfold pairF2
    apply Finset.sum_congr rfl
    intro k _
    rw [dot_row_freeMaskMat_pow, maskVec_apply_bitF2, maskVec_apply_bitF2,
      rowEqMask_testBit]
    rw [bitF2_beq_one (dot5F2 h (rowBit (2 ^ k.val) r))]
    rfl
  rw [hterm, pairF2_maskVec, parityMask_comm]

lemma dot_add_right (v w₁ w₂ : V5) : dot v (w₁ + w₂) = dot v w₁ + dot v w₂ := by
  unfold dot
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [Pi.add_apply, mul_add]

lemma dot_zero_right (v : V5) : dot v 0 = 0 := by
  unfold dot
  simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero]

lemma dot_smul_right (a : F2) (v w : V5) : dot v (a • w) = a * dot v w := by
  unfold dot
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Pi.smul_apply, smul_eq_mul]
  ring

lemma dot_zero_of_mem_span_pair {h a b : Nat}
    (ha : dot (vbNat F2 h) (vbNat F2 a) = 0)
    (hb : dot (vbNat F2 h) (vbNat F2 b) = 0)
    {w : V5} (hw : w ∈ Submodule.span F2 {vbNat F2 a, vbNat F2 b}) :
    dot (vbNat F2 h) w = 0 := by
  induction hw using Submodule.span_induction with
  | mem y hy =>
    rcases hy with rfl | rfl
    · exact ha
    · exact hb
  | zero => exact dot_zero_right _
  | add x y _ _ hx hy => rw [dot_add_right, hx, hy, add_zero]
  | smul c x _ hx => rw [dot_smul_right, hx, mul_zero]

lemma parityMask_false_of_dot_zero {h g : Nat} {rfin : Fin 5}
    (hg : g < 2 ^ 20)
    (hzero : dot (vbNat F2 h) (rowLin rfin (freeMaskMat (K := F2) g)) = 0) :
    S1ZeroData.parityMask (rowEqMask h rfin) g = false := by
  rw [rowEqMask_eval h rfin g hg] at hzero
  exact (bitF2_eq_zero_iff _).mp hzero

lemma parityMask_false_of_mem_KW {a b : Nat} {C : KSpace F2}
    (hC : C ∈ KW (Submodule.span F2 {vbNat F2 a, vbNat F2 b}))
    {h : Nat} (ha : dot (vbNat F2 h) (vbNat F2 a) = 0)
    (hb : dot (vbNat F2 h) (vbNat F2 b) = 0) (r : Fin 5) :
    S1ZeroData.parityMask (rowEqMask h r)
      (maskOfBits20 (fun k => freeCoordEquiv F2 C k == 1)) = false := by
  have hfm : freeMaskMat (K := F2) (maskOfBits20 (fun k => freeCoordEquiv F2 C k == 1)) = C := by
    rw [freeMaskMat_vecMask]
    exact (freeCoordEquiv F2).symm_apply_apply C
  have hlt : maskOfBits20 (fun k => freeCoordEquiv F2 C k == 1) < 2 ^ 20 := maskOfBits20_lt _
  have hzero : dot (vbNat F2 h) (rowLin r (freeMaskMat (K := F2)
      (maskOfBits20 (fun k => freeCoordEquiv F2 C k == 1)))) = 0 := by
    rw [hfm]
    have hrowmem : rowLin r C ∈ Submodule.span F2 {vbNat F2 a, vbNat F2 b} := hC r
    exact dot_zero_of_mem_span_pair ha hb hrowmem
  exact parityMask_false_of_dot_zero (rfin := r) hlt hzero

end S1
end Monomial
end ZpdAffineRank
