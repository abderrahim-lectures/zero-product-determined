import Mathlib
import Research.Zpd.AffineRankMonomialCoverData

open scoped BigOperators

namespace Zpd.MonomialCover11

set_option maxRecDepth 20000
set_option linter.unusedVariables false

/-! ## Basic bit-mask vector lemmas -/

variable {K : Type*} [Field K] [CharP K 2]

lemma nat_land_eq (a b : Nat) : Nat.land a b = (a &&& b) := rfl

lemma nat_xor_eq (a b : Nat) : Nat.xor a b = (a ^^^ b) := rfl

def maskVec (m : Nat) : Fin 20 → K :=
  fun k => if m.testBit k.val then (1 : K) else 0

lemma maskVec_zero : maskVec (K := K) 0 = 0 := by
  funext k
  simp only [maskVec, Pi.zero_apply, Nat.zero_testBit, Bool.false_eq_true, ite_false]

lemma maskVec_natXor (a b : Nat) :
    maskVec (K := K) (a ^^^ b) = maskVec a + maskVec b := by
  funext k
  simp only [maskVec, Pi.add_apply, Nat.testBit_xor]
  cases ha : a.testBit k.val <;> cases hb : b.testBit k.val <;>
    simp only [ha, hb, Bool.false_xor, Bool.xor_false, Bool.true_xor, Bool.xor_true,
      Bool.not_true, Bool.not_false, Bool.false_eq_true, eq_self_iff_true,
      ite_true, ite_false, zero_add, add_zero, CharTwo.add_self_eq_zero]

lemma maskVec_natXor' (a b : Nat) :
    maskVec (K := K) (Nat.xor a b) = maskVec a + maskVec b := by
  rw [nat_xor_eq]
  exact maskVec_natXor a b

lemma maskVec_two_pow (k : Fin 20) :
    maskVec (K := K) (2 ^ k.val) = Pi.single k (1 : K) := by
  funext j
  rw [maskVec, Pi.single_apply]
  by_cases h : k = j
  · subst h
    rw [Nat.testBit_two_pow_self, if_pos rfl, if_pos rfl]
  · have hjk : j ≠ k := fun heq => h heq.symm
    have hne : k.val ≠ j.val := fun hv => h (Fin.ext hv)
    rw [Nat.testBit_two_pow_of_ne hne, if_neg hjk]
    simp only [Bool.false_eq_true, ite_false]

/-- The lower-triangle coordinate subspace, i.e. `K^(1)` in free coordinates. -/
def Kone (K : Type*) [Field K] : Submodule K (Fin 20 → K) where
  carrier := {v | ∀ k : Fin 20, uppsMask.testBit k.val = true → v k = 0}
  add_mem' := by
    intro x y hx hy k hk
    simp only [Pi.add_apply, hx k hk, hy k hk, add_zero]
  zero_mem' := by
    intro k hk
    rfl
  smul_mem' := by
    intro a x hx k hk
    simp only [Pi.smul_apply, hx k hk, smul_zero]

lemma maskVec_add_mem_Kone_of_land_eq {a b : Nat}
    (h : a &&& uppsMask = b &&& uppsMask) :
    maskVec (K := K) a + maskVec (K := K) b ∈ Kone K := by
  intro k hk
  have hb := congrArg (fun n : Nat => n.testBit k.val) h
  simp only [Nat.testBit_land] at hb
  rw [hk] at hb
  simp only [Bool.and_true] at hb
  simp only [Pi.add_apply, maskVec, hb, CharTwo.add_self_eq_zero]

lemma sigma_eq_of_land_eq (σ : (Fin 20 → K) →ₗ[K] K)
    (hσ : ∀ v ∈ Kone K, σ v = 0) {a b : Nat}
    (h : a &&& uppsMask = b &&& uppsMask) :
    σ (maskVec (K := K) a) = σ (maskVec (K := K) b) := by
  have hmem := maskVec_add_mem_Kone_of_land_eq (K := K) h
  have h0 := hσ _ hmem
  rw [map_add] at h0
  exact CharTwo.add_eq_zero.mp h0

/-! ## Spans of generator lists -/

def spanMasks (K : Type*) [Field K] (L : List Nat) : Submodule K (Fin 20 → K) :=
  Submodule.span K (Set.range fun x : {g : Nat // g ∈ L} => maskVec (K := K) x.1)

lemma maskVec_mem_spanMasks {L : List Nat} {g : Nat} (hg : g ∈ L) :
    maskVec (K := K) g ∈ spanMasks K L :=
  Submodule.subset_span ⟨⟨g, hg⟩, rfl⟩

lemma spanMasks_mono {L1 L2 : List Nat} (h : ∀ x ∈ L1, x ∈ L2) :
    spanMasks K L1 ≤ spanMasks K L2 := by
  apply Submodule.span_mono
  rintro y ⟨x, rfl⟩
  exact ⟨⟨x.1, h x.1 x.2⟩, rfl⟩

lemma maskVec_xorMasks_mem_span {L allowed : List Nat}
    (h : ∀ x ∈ L, x ∈ allowed) :
    maskVec (K := K) (xorMasks L) ∈ spanMasks K allowed := by
  induction L with
  | nil =>
      simp only [xorMasks, maskVec_zero]
      exact (spanMasks K allowed).zero_mem
  | cons x xs ih =>
      have hx : maskVec (K := K) x ∈ spanMasks K allowed :=
        maskVec_mem_spanMasks (h x (List.mem_cons.mpr (Or.inl rfl)))
      have hxs : maskVec (K := K) (xorMasks xs) ∈ spanMasks K allowed :=
        ih (fun y hy => h y (List.mem_cons.mpr (Or.inr hy)))
      have hxor : maskVec (K := K) (xorMasks (x :: xs)) =
          maskVec x + maskVec (xorMasks xs) := by
        simp only [xorMasks]
        exact maskVec_natXor' x (xorMasks xs)
      rw [hxor]
      exact (spanMasks K allowed).add_mem hx hxs

lemma span_eq_top_of_units {W : Submodule K (Fin 20 → K)}
    (h : ∀ k : Fin 20, Pi.single k (1 : K) ∈ W) : W = ⊤ := by
  rw [Submodule.eq_top_iff']
  intro v
  have hv : v = ∑ k : Fin 20, v k • Pi.single k (1 : K) := by
    funext j
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
    rw [Finset.sum_eq_single j]
    · rw [if_pos rfl, mul_one]
    · intro k _ hkj
      rw [if_neg (Ne.symm hkj), mul_zero]
    · intro hj
      exfalso
      exact hj (Finset.mem_univ j)
  rw [hv]
  exact W.sum_mem (fun k _ => W.smul_mem (v k) (h k))

/-! ## Soundness of the finite checks -/

lemma memNat_sound {x : Nat} : ∀ {l : List Nat}, memNat x l = true → x ∈ l
  | [], h => by
      simp only [memNat] at h
      cases h
  | y :: ys, h => by
      simp only [memNat] at h
      rw [Bool.or_eq_true] at h
      rcases h with hxy | hrest
      · have hx : x = y := beq_iff_eq.mp hxy
        rw [hx]
        exact List.mem_cons.mpr (Or.inl rfl)
      · exact List.mem_cons_of_mem y (memNat_sound hrest)

lemma exprMem_sound {allowed expr : List Nat} (h : exprMem allowed expr = true) :
    ∀ x ∈ expr, x ∈ allowed := by
  have hh := List.all_eq_true.mp h
  intro x hx
  exact memNat_sound (hh x hx)

lemma checkFullExprs_sound {allowed : List Nat} :
    ∀ {targets : List Nat} {exprs : List (List Nat)},
      checkFullExprs allowed targets exprs = true →
      ∀ t ∈ targets, maskVec (K := K) t ∈ spanMasks K allowed
  | [], [], h => by
      intro t ht
      exact absurd ht (List.not_mem_nil)
  | t :: ts, c :: cs, h => by
      simp only [checkFullExprs, Bool.and_eq_true] at h
      rcases h with ⟨hhead, htail⟩
      rcases hhead with ⟨hxor, hexpr⟩
      have hxeq : xorMasks c = t := beq_iff_eq.mp hxor
      have hmem : ∀ x ∈ c, x ∈ allowed := exprMem_sound hexpr
      have hheadmem : maskVec (K := K) t ∈ spanMasks K allowed := by
        rw [← hxeq]
        exact maskVec_xorMasks_mem_span hmem
      intro u hu
      rcases List.mem_cons.mp hu with rfl | hu'
      · exact hheadmem
      · exact checkFullExprs_sound htail u hu'
  | [], _ :: _, h => by
      simp only [checkFullExprs] at h
      cases h
  | _ :: _, [], h => by
      simp only [checkFullExprs] at h
      cases h

lemma two_pow_mem_unitMasks (k : Fin 20) : 2 ^ k.val ∈ unitMasks := by
  fin_cases k <;> norm_num [unitMasks]

lemma checkFullEntry_sound {e : Nat × List (List Nat)}
    (h : checkFullEntry e = true) :
    spanMasks K (activeGenList e.1) = ⊤ := by
  have hmem : ∀ t ∈ unitMasks,
      maskVec (K := K) t ∈ spanMasks K (activeGenList e.1) :=
    checkFullExprs_sound h
  have hsingle : ∀ k : Fin 20,
      Pi.single k (1 : K) ∈ spanMasks K (activeGenList e.1) := by
    intro k
    rw [← maskVec_two_pow (K := K) k]
    exact hmem (2 ^ k.val) (two_pow_mem_unitMasks k)
  exact span_eq_top_of_units hsingle

lemma checkContPairs_sound {allowed : List Nat} :
    ∀ {pairs : List (Nat × List Nat)},
      checkContPairs allowed pairs = true →
      ∀ p ∈ pairs,
        (xorMasks p.2 &&& uppsMask) = p.1 ∧
        ∀ x ∈ p.2, x ∈ allowed
  | [], h => by
      intro p hp
      exact absurd hp (List.not_mem_nil)
  | (t, c) :: ps, h => by
      simp only [checkContPairs, Bool.and_eq_true] at h
      rcases h with ⟨hhead, htail⟩
      rcases hhead with ⟨hxor, hexpr⟩
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hp'
      · have hxEq : Nat.land (xorMasks c) uppsMask = t := beq_iff_eq.mp hxor
        exact ⟨by simpa only [← nat_land_eq] using hxEq, exprMem_sound hexpr⟩
      · exact checkContPairs_sound htail p hp'

lemma checkContEntry_sound {e : Nat × List (Nat × List Nat)}
    (h : checkContEntry e = true) :
    ∀ g ∈ activeGenList e.1, ∃ c : List Nat,
      (xorMasks c &&& uppsMask) = (g &&& uppsMask) ∧
      ∀ x ∈ c, x ∈ inactiveGenList e.1 := by
  simp only [checkContEntry, Bool.and_eq_true] at h
  rcases h with ⟨htargets, hpairs⟩
  have htargeq : e.2.map Prod.fst =
      (activeGenList e.1).map (fun g => Nat.land g uppsMask) :=
    beq_iff_eq.mp htargets
  intro g hg
  have hmem := List.mem_map_of_mem (l := activeGenList e.1)
    (f := fun g => Nat.land g uppsMask) hg
  rw [← htargeq] at hmem
  rcases List.mem_map.mp hmem with ⟨p, hp, hpval⟩
  have hsound := checkContPairs_sound hpairs p hp
  refine ⟨p.2, ?_, hsound.2⟩
  have hpv : (xorMasks p.2 &&& uppsMask) = Nat.land g uppsMask := by
    rw [hsound.1]
    exact hpval
  rw [hpv, nat_land_eq]

lemma checkEmptyData_sound (h : checkEmptyData = true) :
    spanMasks K allGensList = ⊤ := by
  simp only [checkEmptyData, Bool.and_eq_true] at h
  rcases h with ⟨htargets, hexprs⟩
  have htargeq : emptyData.map Prod.fst = unitMasks := beq_iff_eq.mp htargets
  have hall := List.all_eq_true.mp hexprs
  have hmem : ∀ t ∈ unitMasks,
      maskVec (K := K) t ∈ spanMasks K allGensList := by
    intro t ht
    rw [← htargeq] at ht
    rcases List.mem_map.mp ht with ⟨p, hp, hpval⟩
    have hcheck := hall p hp
    simp only [Bool.and_eq_true] at hcheck
    rcases hcheck with ⟨hxor, hexpr⟩
    have hxeq : xorMasks p.2 = p.1 := beq_iff_eq.mp hxor
    rw [← hpval, ← hxeq]
    exact maskVec_xorMasks_mem_span (exprMem_sound hexpr)
  have hsingle : ∀ k : Fin 20,
      Pi.single k (1 : K) ∈ spanMasks K allGensList := by
    intro k
    rw [← maskVec_two_pow (K := K) k]
    exact hmem (2 ^ k.val) (two_pow_mem_unitMasks k)
  exact span_eq_top_of_units hsingle

/-! ## Covering combinatorics -/

lemma certOK_combo : comboOK = true := by
  have h := certOK_true
  simp only [certOK, Bool.and_eq_true, and_assoc] at h
  exact h.1

lemma certOK_empty : checkEmptyData = true := by
  have h := certOK_true
  simp only [certOK, Bool.and_eq_true, and_assoc] at h
  exact h.2.1

lemma certOK_full : minFullData.all checkFullEntry = true := by
  have h := certOK_true
  simp only [certOK, Bool.and_eq_true, and_assoc] at h
  exact h.2.2.1

lemma certOK_cont : maxNFData.all checkContEntry = true := by
  have h := certOK_true
  simp only [certOK, Bool.and_eq_true, and_assoc] at h
  exact h.2.2.2.1

lemma comboOK_sound (h : comboOK = true) {m : Nat} (hm : m < 2048) :
    (∃ e ∈ maxNFData, m &&& e.1 = m) ∨
    (∃ e ∈ minFullData, m &&& e.1 = e.1) := by
  have hrange : m ∈ List.range 2048 := List.mem_range.mpr hm
  have hc : maskCovered m = true := (List.all_eq_true.mp h) m hrange
  unfold maskCovered at hc
  rw [Bool.or_eq_true] at hc
  rcases hc with hmax | hmin
  · left
    rcases List.any_eq_true.mp hmax with ⟨e, he, hpred⟩
    have hEq : Nat.land m e.1 = m := beq_iff_eq.mp hpred
    exact ⟨e, he, by simpa only [← nat_land_eq] using hEq⟩
  · right
    rcases List.any_eq_true.mp hmin with ⟨e, he, hpred⟩
    have hEq : Nat.land m e.1 = e.1 := beq_iff_eq.mp hpred
    exact ⟨e, he, by simpa only [← nat_land_eq] using hEq⟩

lemma mem_activeGenList_iff {m x : Nat} :
    x ∈ activeGenList m ↔
      ∃ j : Fin 11, m.testBit j.val = true ∧ x ∈ gensByPlane j := by
  unfold activeGenList
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨j, _, hmem⟩
    cases hb : m.testBit j.val with
    | true =>
        refine ⟨j, hb, ?_⟩
        simpa only [hb, eq_self_iff_true, ite_true] using hmem
    | false =>
        rw [hb] at hmem
        simp only [Bool.false_eq_true, ite_false] at hmem
        exact absurd hmem (List.not_mem_nil)
  · rintro ⟨j, hb, hx⟩
    refine ⟨j, List.mem_finRange j, ?_⟩
    rw [hb, if_pos rfl]
    exact hx

lemma mem_inactiveGenList_iff {m x : Nat} :
    x ∈ inactiveGenList m ↔
      ∃ j : Fin 11, m.testBit j.val = false ∧ x ∈ gensByPlane j := by
  unfold inactiveGenList
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨j, _, hmem⟩
    cases hb : m.testBit j.val with
    | true =>
        rw [hb] at hmem
        simp only [eq_self_iff_true, ite_true] at hmem
        exact absurd hmem (List.not_mem_nil)
    | false =>
        refine ⟨j, hb, ?_⟩
        simpa only [hb, Bool.false_eq_true, ite_false] using hmem
  · rintro ⟨j, hb, hx⟩
    refine ⟨j, List.mem_finRange j, ?_⟩
    simp only [hb, Bool.false_eq_true, ite_false]
    exact hx

lemma activeGenList_subset_of_submask {F m : Nat}
    (h : m &&& F = F) :
    ∀ x ∈ activeGenList F, x ∈ activeGenList m := by
  intro x hx
  rw [mem_activeGenList_iff] at hx ⊢
  rcases hx with ⟨j, hjF, hxg⟩
  refine ⟨j, ?_, hxg⟩
  have hb := congrArg (fun n : Nat => n.testBit j.val) h
  simp only [Nat.testBit_land] at hb
  rw [hjF] at hb
  simpa only [Bool.and_true] using hb

lemma mem_allGensList_iff {x : Nat} :
    x ∈ allGensList ↔ ∃ j : Fin 11, x ∈ gensByPlane j := by
  unfold allGensList
  rw [List.mem_flatten]
  constructor
  · rintro ⟨B, hB, hxB⟩
    rw [List.mem_iff_get] at hB
    rcases hB with ⟨i, rfl⟩
    have hi : i.val < 11 := by
      calc i.val < gensByPlaneList.length := i.isLt
        _ = 11 := gensByPlaneList_length
    refine ⟨⟨i.val, hi⟩, ?_⟩
    exact hxB
  · rintro ⟨j, hxj⟩
    refine ⟨gensByPlane j, ?_, hxj⟩
    rw [List.mem_iff_get]
    refine ⟨⟨j.val, ?_⟩, rfl⟩
    rw [gensByPlaneList_length]
    exact j.isLt

lemma sigma_maskVec_xorMasks_zero (σ : (Fin 20 → K) →ₗ[K] K) {L : List Nat}
    (h : ∀ x ∈ L, σ (maskVec (K := K) x) = 0) :
    σ (maskVec (K := K) (xorMasks L)) = 0 := by
  induction L with
  | nil =>
      simp only [xorMasks, maskVec_zero, map_zero]
  | cons x xs ih =>
      have hx := h x (List.mem_cons.mpr (Or.inl rfl))
      have hxs := ih (fun y hy => h y (List.mem_cons.mpr (Or.inr hy)))
      simp only [xorMasks]
      rw [maskVec_natXor', map_add, hx, hxs, add_zero]

lemma sigma_eq_zero_on_spanMasks (σ : (Fin 20 → K) →ₗ[K] K) {L : List Nat}
    (hzero : ∀ x ∈ L, σ (maskVec (K := K) x) = 0) :
    ∀ v ∈ spanMasks K L, σ v = 0 := by
  intro v hv
  induction hv using Submodule.span_induction with
  | mem y hy =>
      rcases hy with ⟨x, rfl⟩
      exact hzero x.1 x.2
  | zero => exact map_zero σ
  | add x y hx hy ihx ihy =>
      rw [map_add, ihx, ihy, add_zero]
  | smul c x hx ih =>
      rw [map_smul, ih, smul_zero]

/-! ## Active sets -/

noncomputable def activeBool (K : Type*) [Field K]
    (σ : (Fin 20 → K) →ₗ[K] K) (j : Fin 11) : Bool := by
  classical
  exact if ∀ g ∈ gensByPlane j, σ (maskVec (K := K) g) = 0 then false else true

lemma activeBool_false_iff (σ : (Fin 20 → K) →ₗ[K] K) (j : Fin 11) :
    activeBool K σ j = false ↔
      ∀ g ∈ gensByPlane j, σ (maskVec (K := K) g) = 0 := by
  unfold activeBool
  classical
  split_ifs with h
  · exact ⟨fun _ => h, fun _ => rfl⟩
  · constructor
    · intro hf
      cases hf
    · intro hzero
      exact absurd hzero h

lemma activeBool_true_iff (σ : (Fin 20 → K) →ₗ[K] K) (j : Fin 11) :
    activeBool K σ j = true ↔
      ∃ g ∈ gensByPlane j, σ (maskVec (K := K) g) ≠ 0 := by
  constructor
  · intro ht
    by_contra hno
    have hzero : ∀ g ∈ gensByPlane j, σ (maskVec (K := K) g) = 0 := by
      intro g hg
      by_contra hne
      exact hno ⟨g, hg, hne⟩
    have hf := (activeBool_false_iff (K := K) σ j).mpr hzero
    rw [ht] at hf
    cases hf
  · rintro ⟨g, hg, hne⟩
    cases hb : activeBool K σ j with
    | true => rfl
    | false =>
        have hzero := (activeBool_false_iff (K := K) σ j).mp hb
        exact absurd (hzero g hg) hne

def maskOfBool (b : Fin 11 → Bool) : Nat :=
  Nat.bit (b 0) (Nat.bit (b 1) (Nat.bit (b 2) (Nat.bit (b 3) (Nat.bit (b 4)
  (Nat.bit (b 5) (Nat.bit (b 6) (Nat.bit (b 7) (Nat.bit (b 8) (Nat.bit (b 9)
  (Nat.bit (b 10) 0))))))))))

lemma maskOfBool_testBit (b : Fin 11 → Bool) (j : Fin 11) :
    (maskOfBool b).testBit j.val = b j := by
  fin_cases j <;>
    simp only [maskOfBool, Nat.testBit_bit_zero, Nat.testBit_bit_succ] <;>
    first | rfl | (congr 1; exact Fin.ext rfl)

lemma maskOfBool_lt (b : Fin 11 → Bool) : maskOfBool b < 2048 := by
  unfold maskOfBool
  show Nat.bit (b 0) (Nat.bit (b 1) (Nat.bit (b 2) (Nat.bit (b 3) (Nat.bit (b 4)
    (Nat.bit (b 5) (Nat.bit (b 6) (Nat.bit (b 7) (Nat.bit (b 8) (Nat.bit (b 9)
    (Nat.bit (b 10) 0)))))))))) < 2 ^ 11
  repeat rw [Nat.bit_lt_two_pow_succ_iff]
  norm_num

noncomputable def activeMask (K : Type*) [Field K]
    (σ : (Fin 20 → K) →ₗ[K] K) : Nat :=
  maskOfBool (activeBool K σ)

lemma activeMask_testBit (σ : (Fin 20 → K) →ₗ[K] K) (j : Fin 11) :
    (activeMask K σ).testBit j.val = activeBool K σ j :=
  maskOfBool_testBit (activeBool K σ) j

lemma activeMask_lt (σ : (Fin 20 → K) →ₗ[K] K) :
    activeMask K σ < 2048 :=
  maskOfBool_lt (activeBool K σ)

/-! ## Main combinatorial consequence of the covering certificate -/

theorem activeSpan_activeMask_eq_top
    (σ : (Fin 20 → K) →ₗ[K] K)
    (hσne : σ ≠ 0)
    (hσKone : ∀ v ∈ Kone K, σ v = 0) :
    spanMasks K (activeGenList (activeMask K σ)) = ⊤ := by
  classical
  by_cases hex : ∃ j : Fin 11, activeBool K σ j = true
  · rcases hex with ⟨j0, hj0⟩
    have hbit0 : (activeMask K σ).testBit j0.val = true := by
      rw [activeMask_testBit]
      exact hj0
    have hlt : activeMask K σ < 2048 := activeMask_lt σ
    have hcover := comboOK_sound certOK_combo hlt
    rcases hcover with hmax | hmin
    · exfalso
      rcases hmax with ⟨eJ, heJ, hsub⟩
      have hcont : checkContEntry eJ = true :=
        (List.all_eq_true.mp certOK_cont) eJ heJ
      rcases (activeBool_true_iff (K := K) σ j0).mp hj0 with ⟨g0, hg0, hσg0⟩
      have hbitJ : (eJ.1).testBit j0.val = true := by
        have hb := congrArg (fun n : Nat => n.testBit j0.val) hsub
        simp only [Nat.testBit_land] at hb
        rw [hbit0] at hb
        simpa only [Bool.true_and] using hb
      have hg0J : g0 ∈ activeGenList eJ.1 := by
        rw [mem_activeGenList_iff]
        exact ⟨j0, hbitJ, hg0⟩
      rcases checkContEntry_sound hcont g0 hg0J with ⟨c, hlandc, hcinact⟩
      have hckill : ∀ x ∈ c, σ (maskVec (K := K) x) = 0 := by
        intro x hx
        have hxJ := hcinact x hx
        rw [mem_inactiveGenList_iff] at hxJ
        rcases hxJ with ⟨j, hjfalse, hxgen⟩
        have hABfalse : activeBool K σ j = false := by
          have hb := congrArg (fun n : Nat => n.testBit j.val) hsub
          simp only [Nat.testBit_land] at hb
          rw [hjfalse] at hb
          simp only [Bool.and_false] at hb
          have hbit := hb.symm
          rw [activeMask_testBit] at hbit
          exact hbit
        exact (activeBool_false_iff (K := K) σ j).mp hABfalse x hxgen
      have hzero := sigma_maskVec_xorMasks_zero σ hckill
      have heq := sigma_eq_of_land_eq σ hσKone hlandc
      rw [hzero] at heq
      exact hσg0 heq.symm
    · rcases hmin with ⟨eF, heF, hsubF⟩
      have hfull : checkFullEntry eF = true :=
        (List.all_eq_true.mp certOK_full) eF heF
      have htopF : spanMasks K (activeGenList eF.1) = ⊤ :=
        checkFullEntry_sound hfull
      have hmono : spanMasks K (activeGenList eF.1) ≤
          spanMasks K (activeGenList (activeMask K σ)) :=
        spanMasks_mono (activeGenList_subset_of_submask hsubF)
      rw [Submodule.eq_top_iff']
      intro v
      have hv : v ∈ spanMasks K (activeGenList eF.1) := by
        rw [htopF]
        trivial
      exact hmono hv
  · exfalso
    have hzeroall : ∀ x ∈ allGensList, σ (maskVec (K := K) x) = 0 := by
      intro x hx
      rw [mem_allGensList_iff] at hx
      rcases hx with ⟨j, hxj⟩
      have hbf : activeBool K σ j = false := by
        cases hb : activeBool K σ j with
        | false => rfl
        | true => exact absurd ⟨j, hb⟩ hex
      exact (activeBool_false_iff (K := K) σ j).mp hbf x hxj
    have hemp := checkEmptyData_sound (K := K) certOK_empty
    have htopzero : ∀ v : Fin 20 → K, σ v = 0 := by
      intro v
      have hv : v ∈ spanMasks K allGensList := by
        rw [hemp]
        trivial
      exact sigma_eq_zero_on_spanMasks σ hzeroall v hv
    apply hσne
    apply LinearMap.ext
    intro v
    exact htopzero v

end Zpd.MonomialCover11
