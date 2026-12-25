import Research.Zpd.AffineRankMonomialS1MaskBridge

set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

open Matrix
open scoped BigOperators Matrix

namespace ZpdAffineRank
namespace Monomial
namespace S1

lemma pBoolTrue {P : Prop} [d : Decidable P] : (d.1 = true) ↔ P := by
  cases d with
  | isTrue h => simp [h]
  | isFalse h => simp [h]

lemma pBoolFalse {P : Prop} [d : Decidable P] : (d.1 = false) ↔ ¬ P := by
  cases d with
  | isTrue h => simp [h]
  | isFalse h => simp [h]

lemma pBoolOfTrue {P : Prop} [d : Decidable P] (h : P) : d.1 = true :=
  (pBoolTrue (P := P)).mpr h

lemma pBoolOfFalse {P : Prop} [d : Decidable P] (h : ¬ P) : d.1 = false :=
  (pBoolFalse (P := P)).mpr h

lemma pBoolElim {P : Prop} [d : Decidable P] (h : d.1 = true) : P :=
  (pBoolTrue (P := P)).mp h

/-! ### XOR masks and parity linearity -/

lemma maskVec_xorMasks (L : List Nat) :
    Zpd.MonomialCover11.maskVec (K := F2) (Zpd.MonomialCover11.xorMasks L) =
      (L.map (fun x => Zpd.MonomialCover11.maskVec (K := F2) x)).sum := by
  induction L with
  | nil =>
    simp only [Zpd.MonomialCover11.xorMasks, Zpd.MonomialCover11.maskVec_zero,
      List.map_nil, List.sum_nil]
  | cons x xs ih =>
    simp only [Zpd.MonomialCover11.xorMasks, List.map_cons, List.sum_cons]
    rw [Zpd.MonomialCover11.nat_xor_eq]
    rw [Zpd.MonomialCover11.maskVec_natXor]
    rw [ih]

lemma freeMaskMat_xorMasks (L : List Nat) :
    freeMaskMat (K := F2) (Zpd.MonomialCover11.xorMasks L) =
      (L.map (fun x => freeMaskMat (K := F2) x)).sum := by
  induction L with
  | nil =>
    simp only [Zpd.MonomialCover11.xorMasks, freeMaskMat_zero, List.map_nil, List.sum_nil]
  | cons x xs ih =>
    simp only [Zpd.MonomialCover11.xorMasks, List.map_cons, List.sum_cons]
    rw [Zpd.MonomialCover11.nat_xor_eq]
    rw [freeMaskMat_add_mask]
    rw [ih]

lemma pairF2_add_left (v₁ v₂ w : Fin 20 → F2) :
    pairF2 (v₁ + v₂) w = pairF2 v₁ w + pairF2 v₂ w := by
  unfold pairF2
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [Pi.add_apply, add_mul]

noncomputable def pairF2AddHom (w : Fin 20 → F2) : (Fin 20 → F2) →+ F2 where
  toFun v := pairF2 v w
  map_zero' := by
    unfold pairF2
    simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero]
  map_add' x y := pairF2_add_left x y w

lemma pairF2_list_sum_left (L : List (Fin 20 → F2)) (w : Fin 20 → F2) :
    pairF2 L.sum w = (L.map (fun x => pairF2 x w)).sum := by
  have h := List.sum_map_hom L id (pairF2AddHom w)
  change (L.map (fun x => pairF2 x w)).sum = pairF2 (List.map id L).sum w at h
  rw [List.map_id] at h
  exact h.symm

lemma parityMask_eq_false_iff_pairF2 (a b : Nat) :
    S1ZeroData.parityMask a b = false ↔
      pairF2 (Zpd.MonomialCover11.maskVec (K := F2) a)
             (Zpd.MonomialCover11.maskVec (K := F2) b) = 0 := by
  constructor
  · intro h
    rw [pairF2_maskVec, h]
    rfl
  · intro h
    rw [pairF2_maskVec] at h
    exact (bitF2_eq_zero_iff _).mp h

lemma parityMask_xorMasks_false (m : Nat) {L : List Nat}
    (h : ∀ x ∈ L, S1ZeroData.parityMask x m = false) :
    S1ZeroData.parityMask (Zpd.MonomialCover11.xorMasks L) m = false := by
  rw [parityMask_eq_false_iff_pairF2]
  rw [maskVec_xorMasks]
  have hzero : pairF2 (L.map (fun x => Zpd.MonomialCover11.maskVec (K := F2) x)).sum
      (Zpd.MonomialCover11.maskVec (K := F2) m) = 0 := by
    rw [pairF2_list_sum_left]
    rw [List.map_map]
    change (L.map (fun x => pairF2 (Zpd.MonomialCover11.maskVec (K := F2) x)
      (Zpd.MonomialCover11.maskVec (K := F2) m))).sum = 0
    have hmap2 : (L.map (fun x => pairF2 (Zpd.MonomialCover11.maskVec (K := F2) x)
        (Zpd.MonomialCover11.maskVec (K := F2) m))) =
        L.map (fun x => bitF2 (S1ZeroData.parityMask x m)) := by
      apply List.map_congr_left
      intro x hx
      exact pairF2_maskVec x m
    rw [hmap2]
    have hsum0 : ∀ (M : List Nat),
        (∀ x ∈ M, S1ZeroData.parityMask x m = false) →
          (M.map (fun x => bitF2 (S1ZeroData.parityMask x m))).sum = 0 := by
      intro M hM
      induction M with
      | nil => rfl
      | cons x xs ih =>
        simp only [List.map_cons, List.sum_cons]
        have hx : S1ZeroData.parityMask x m = false := hM x (by simp)
        rw [hx]
        have hxs : ∀ y ∈ xs, S1ZeroData.parityMask y m = false :=
          fun y hy => hM y (List.mem_cons_of_mem x hy)
        rw [ih hxs]
        exact zero_add 0
    exact hsum0 L h
  exact hzero

/-! ### Spans of free-mask matrices -/

noncomputable def spanFree (L : List Nat) : Submodule F2 (KSpace F2) :=
  Submodule.span F2 (Set.range fun x : {g : Nat // g ∈ L} => freeMaskMat (K := F2) x.1)

lemma freeMaskMat_mem_spanFree {L : List Nat} {g : Nat} (hg : g ∈ L) :
    freeMaskMat (K := F2) g ∈ spanFree L :=
  Submodule.subset_span ⟨⟨g, hg⟩, rfl⟩

lemma freeMaskMat_xorMasks_mem_spanFree {L allowed : List Nat}
    (h : ∀ x ∈ L, x ∈ allowed) :
    freeMaskMat (K := F2) (Zpd.MonomialCover11.xorMasks L) ∈ spanFree allowed := by
  rw [freeMaskMat_xorMasks]
  induction L with
  | nil =>
    simp only [List.map_nil, List.sum_nil]
    exact (spanFree allowed).zero_mem
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (spanFree allowed).add_mem
      (freeMaskMat_mem_spanFree (h x (List.mem_cons.mpr (Or.inl rfl))))
      (ih (fun y hy => h y (List.mem_cons.mpr (Or.inr hy))))

lemma spanFree_mono {L₁ L₂ : List Nat} (h : ∀ x ∈ L₁, x ∈ L₂) :
    spanFree L₁ ≤ spanFree L₂ := by
  apply Submodule.span_mono
  rintro _ ⟨x, rfl⟩
  exact ⟨⟨x.1, h x.1 x.2⟩, rfl⟩

lemma memNat_sound {x : Nat} : ∀ {l : List Nat},
    Zpd.MonomialCover11.memNat x l = true → x ∈ l
  | [], h => by simp only [Zpd.MonomialCover11.memNat] at h; cases h
  | y :: ys, h => by
      simp only [Zpd.MonomialCover11.memNat, Bool.or_eq_true] at h
      rcases h with hxy | hrest
      · have hx : x = y := beq_iff_eq.mp hxy
        rw [hx]; exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem y (memNat_sound hrest)

def exprOK (allowed : List Nat) (target : Nat) (expr : List Nat) : Bool :=
  (Zpd.MonomialCover11.xorMasks expr == target) &&
    expr.all (fun x => Zpd.MonomialCover11.memNat x allowed)

lemma exprOK_sound {allowed : List Nat} {target : Nat} {expr : List Nat}
    (h : exprOK allowed target expr = true) :
    freeMaskMat (K := F2) target ∈ spanFree allowed := by
  simp only [exprOK, Bool.and_eq_true] at h
  rcases h with ⟨hxor, hmem⟩
  have hx : Zpd.MonomialCover11.xorMasks expr = target := beq_iff_eq.mp hxor
  rw [← hx]
  apply freeMaskMat_xorMasks_mem_spanFree
  intro x hxmem
  exact memNat_sound (List.all_eq_true.mp hmem x hxmem)

def exprsOK (allowed : List Nat) (targets : List Nat) (exprs : List (List Nat)) : Bool :=
  match targets, exprs with
  | [], [] => true
  | t :: ts, e :: es => exprOK allowed t e && exprsOK allowed ts es
  | _, _ => false

lemma exprsOK_sound {allowed : List Nat} {targets : List Nat} {exprs : List (List Nat)}
    (h : exprsOK allowed targets exprs = true) :
    ∀ t ∈ targets, freeMaskMat (K := F2) t ∈ spanFree allowed := by
  induction targets generalizing exprs with
  | nil =>
    intro t ht
    cases ht
  | cons a as ih =>
    cases exprs with
    | nil =>
      simp only [exprsOK] at h
      cases h
    | cons e es =>
      simp only [exprsOK, Bool.and_eq_true] at h
      intro t ht
      rcases List.mem_cons.mp ht with rfl | ht'
      · exact exprOK_sound h.1
      · exact ih h.2 t ht'
lemma pairF2_comm (v w : Fin 20 → F2) : pairF2 v w = pairF2 w v := by
  unfold pairF2
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_comm]

lemma pairF2_add_right (v w₁ w₂ : Fin 20 → F2) :
    pairF2 v (w₁ + w₂) = pairF2 v w₁ + pairF2 v w₂ := by
  rw [pairF2_comm, pairF2_add_left, pairF2_comm, pairF2_comm w₂]

lemma pairF2_smul_left (a : F2) (v w : Fin 20 → F2) :
    pairF2 (a • v) w = a * pairF2 v w := by
  unfold pairF2
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Pi.smul_apply, smul_eq_mul]
  ring

lemma pairF2_smul_right (a : F2) (v w : Fin 20 → F2) :
    pairF2 v (a • w) = a * pairF2 v w := by
  rw [pairF2_comm, pairF2_smul_left, pairF2_comm]

lemma pairF2_pow_right (a : Nat) (k : Fin 20) :
    pairF2 (Zpd.MonomialCover11.maskVec (K := F2) a)
      (Zpd.MonomialCover11.maskVec (K := F2) (2 ^ k.val)) =
      bitF2 (a.testBit k.val) := by
  rw [Zpd.MonomialCover11.maskVec_two_pow]
  unfold pairF2
  rw [Finset.sum_eq_single k]
  · rw [Pi.single_eq_same, mul_one, maskVec_apply_bitF2]
  · intro j _ hjk
    rw [Pi.single_eq_of_ne hjk, mul_zero]
  · intro hk
    exact (hk (Finset.mem_univ k)).elim

lemma pairF2_pow_left (a : Nat) (k : Fin 20) :
    pairF2 (Zpd.MonomialCover11.maskVec (K := F2) (2 ^ k.val))
      (Zpd.MonomialCover11.maskVec (K := F2) a) =
      bitF2 (a.testBit k.val) := by
  rw [pairF2_comm]
  exact pairF2_pow_right a k

lemma pairF2_maskVec_eq_zero_iff (a b : Nat) :
    pairF2 (Zpd.MonomialCover11.maskVec (K := F2) a)
           (Zpd.MonomialCover11.maskVec (K := F2) b) = 0 ↔
      S1ZeroData.parityMask a b = false := by
  rw [pairF2_maskVec, bitF2_eq_zero_iff]

lemma maskVec_vecMask (v : Fin 20 → F2) :
    Zpd.MonomialCover11.maskVec (K := F2)
      (maskOfBits20 (fun k => v k == 1)) = v := by
  funext k
  rw [maskVec_apply_bitF2, maskOfBits20_testBit]
  exact bitF2_beq_one (v k)

lemma maskOfBits20_maskVec (r : Nat) (hr : r < 2 ^ 20) :
    maskOfBits20 (fun k => Zpd.MonomialCover11.maskVec (K := F2) r k == 1) = r := by
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < 20
  · let kf : Fin 20 := ⟨k, hk⟩
    have h1 : (maskOfBits20 (fun j => Zpd.MonomialCover11.maskVec (K := F2) r j == 1)).testBit k =
        (Zpd.MonomialCover11.maskVec (K := F2) r kf == 1) := maskOfBits20_testBit _ kf
    rw [h1, maskVec_apply_bitF2]
    cases hbit : r.testBit k with
    | false => rfl
    | true => rfl
  · have hk20 : 20 ≤ k := Nat.le_of_not_gt hk
    have hlt : maskOfBits20 (fun j => Zpd.MonomialCover11.maskVec (K := F2) r j == 1) < 2 ^ k :=
      lt_of_lt_of_le (maskOfBits20_lt _) (Nat.pow_le_pow_right (Nat.zero_lt_succ 1) hk20)
    have hfalse : (maskOfBits20 (fun j => Zpd.MonomialCover11.maskVec (K := F2) r j == 1)).testBit k = false :=
      Nat.testBit_lt_two_pow hlt
    have hrf : r.testBit k = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hr (Nat.pow_le_pow_right (Nat.zero_lt_succ 1) hk20))
    rw [hfalse, hrf]

lemma vecMask_freeCoord_freeMaskMat (r : Nat) (hr : r < 2 ^ 20) :
    maskOfBits20 (fun k => freeCoordEquiv F2 (freeMaskMat (K := F2) r) k == 1) = r := by
  have h : (fun k => freeCoordEquiv F2 (freeMaskMat (K := F2) r) k == 1) =
      (fun k => Zpd.MonomialCover11.maskVec (K := F2) r k == 1) := by
    funext k
    rw [freeMaskMat_apply]
  rw [h]
  exact maskOfBits20_maskVec r hr

lemma xorMasks_lt_two_pow {L : List Nat} (h : ∀ x ∈ L, x < 2 ^ 20) :
    Zpd.MonomialCover11.xorMasks L < 2 ^ 20 := by
  induction L with
  | nil =>
    simp only [Zpd.MonomialCover11.xorMasks]
    exact Nat.two_pow_pos 20
  | cons x xs ih =>
    simp only [Zpd.MonomialCover11.xorMasks]
    rw [Zpd.MonomialCover11.nat_xor_eq]
    apply Nat.xor_lt_two_pow
    · exact h x (List.mem_cons_self ..)
    · exact ih (fun y hy => h y (List.mem_cons_of_mem x hy))
lemma bitF2_true : bitF2 true = (1 : F2) := rfl
lemma bitF2_false : bitF2 false = (0 : F2) := rfl

def dot5Bits (a b : Nat) : Bool :=
  (dot5F2 a (fun j : Fin 5 => b.testBit j.val)) == 1

lemma dot_vb_eq_bitF2_dot5Bits (a b : Nat) :
    dot (vbNat F2 a) (vbNat F2 b) = bitF2 (dot5Bits a b) := by
  unfold dot dot5Bits vbNat
  rw [bitF2_beq_one]
  rfl

def rowsOK (d : S1Data.PlaneData) : Bool :=
  d.base.all (fun g => (List.finRange 5).all (fun i => rowOKbits d.a d.b (rowBit g i)))

lemma rowsOK_apply {d : S1Data.PlaneData} (h : rowsOK d = true) {g : Nat} (hg : g ∈ d.base)
    (i : Fin 5) : rowOKbits d.a d.b (rowBit g i) = true := by
  unfold rowsOK at h
  have hg' := List.all_eq_true.mp h g hg
  exact List.all_eq_true.mp hg' i (List.mem_finRange i)

lemma freeMaskMat_mem_KW_of_rowsOK {d : S1Data.PlaneData} (h : rowsOK d = true)
    {g : Nat} (hg : g ∈ d.base) :
    freeMaskMat (K := F2) g ∈ KW (Submodule.span F2 {vbNat F2 d.a, vbNat F2 d.b}) := by
  change ∀ i : Fin 5, (fun j : Fin 5 => (freeMaskMat (K := F2) g).1 i j) ∈
    Submodule.span F2 {vbNat F2 d.a, vbNat F2 d.b}
  intro i
  have hrow := rowsOK_apply h hg i
  have heq := freeMaskMat_row_eq (K := F2) g i
  rw [heq]
  exact rowOKbits_sound hrow

lemma spanFree_le_of_mem (W : Submodule F2 (KSpace F2)) {L : List Nat}
    (h : ∀ g ∈ L, freeMaskMat (K := F2) g ∈ W) :
    spanFree L ≤ W := by
  apply Submodule.span_le.mpr
  rintro x ⟨⟨g, hg⟩, rfl⟩
  exact h g hg

def eqMasks (hs : List Nat) : List Nat :=
  hs.flatMap (fun h => (List.finRange 5).map (fun r => rowEqMask h r))

lemma mem_eqMasks {hs : List Nat} {e : Nat} (he : e ∈ eqMasks hs) :
    ∃ h ∈ hs, ∃ r : Fin 5, rowEqMask h r = e := by
  unfold eqMasks at he
  rcases List.mem_flatMap.mp he with ⟨h, hh, he'⟩
  rcases List.mem_map.mp he' with ⟨r, _, rfl⟩
  exact ⟨h, hh, r, rfl⟩

def hsOrthOK (d : S1Data.PlaneData) : Bool :=
  d.hs.all (fun h => (!(dot5Bits h d.a)) && (!(dot5Bits h d.b)))

lemma hsOrth_dot {d : S1Data.PlaneData} (h : hsOrthOK d = true)
    {hval : Nat} (hh : hval ∈ d.hs) :
    dot (vbNat F2 hval) (vbNat F2 d.a) = 0 ∧
      dot (vbNat F2 hval) (vbNat F2 d.b) = 0 := by
  unfold hsOrthOK at h
  have hh' := List.all_eq_true.mp h hval hh
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hh'
  constructor
  · rw [dot_vb_eq_bitF2_dot5Bits, hh'.1]
    rfl
  · rw [dot_vb_eq_bitF2_dot5Bits, hh'.2]
    rfl

def nonPivots (P : List Nat) : List Nat :=
  (List.range 20).filter (fun k => !(P.elem k))

def pivotOK (R P : List Nat) : Bool :=
  (R.length == P.length) && (P.all (fun p => p < 20)) &&
  (List.finRange R.length).all (fun j =>
    (R.getD j.val 0).testBit (P.getD j.val 0) &&
    (List.finRange R.length).all (fun l =>
      if l = j then true else !((R.getD j.val 0).testBit (P.getD l.val 0))))

lemma pivotOK_props {R P : List Nat} (h : pivotOK R P = true) :
    R.length = P.length ∧ (∀ p ∈ P, p < 20) ∧
    (∀ j l : Nat, j < R.length → l < R.length →
      (R.getD j 0).testBit (P.getD j 0) = true ∧
      (j ≠ l → (R.getD j 0).testBit (P.getD l 0) = false)) := by
  unfold pivotOK at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨hlen, hp⟩, hall⟩
  refine ⟨hlen, fun p hp' => pBoolElim (List.all_eq_true.mp hp p hp'), ?_⟩
  intro j l hj hl
  let jf : Fin R.length := ⟨j, hj⟩
  let lf : Fin R.length := ⟨l, hl⟩
  have hj' := List.all_eq_true.mp hall jf (List.mem_finRange jf)
  simp only [Bool.and_eq_true] at hj'
  rcases hj' with ⟨hself, hall2⟩
  constructor
  · exact hself
  · intro hne
    have hl' := List.all_eq_true.mp hall2 lf (List.mem_finRange lf)
    have hne' : lf ≠ jf := by
      intro heq
      apply hne
      exact (congrArg Fin.val heq).symm
    rw [if_neg hne'] at hl'
    simp only [Bool.not_eq_true'] at hl'
    exact hl'

def dualOK (P ds : List Nat) : Bool :=
  (ds.length == (nonPivots P).length) &&
  (List.finRange ds.length).all (fun j =>
    (List.finRange ds.length).all (fun l =>
      S1ZeroData.parityMask (ds.getD j.val 0)
        (2 ^ ((nonPivots P).getD l.val 0)) == (j.val == l.val)))

lemma dualOK_props {P ds : List Nat} (h : dualOK P ds = true) :
    ds.length = (nonPivots P).length ∧
    ∀ j l : Nat, j < ds.length → l < ds.length →
      S1ZeroData.parityMask (ds.getD j 0)
        (2 ^ ((nonPivots P).getD l 0)) = (j == l) := by
  unfold dualOK at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨hlen, hall⟩
  refine ⟨hlen, ?_⟩
  intro j l hj hl
  let jf : Fin ds.length := ⟨j, hj⟩
  let lf : Fin ds.length := ⟨l, hl⟩
  have hj' := List.all_eq_true.mp hall jf (List.mem_finRange jf)
  have hl' := List.all_eq_true.mp hj' lf (List.mem_finRange lf)
  exact beq_iff_eq.mp hl'
lemma exprsOK_length {allowed : List Nat} :
    ∀ {targets : List Nat} {exprs : List (List Nat)},
      exprsOK allowed targets exprs = true → targets.length = exprs.length
  | [], [], _ => rfl
  | [], _ :: _, h => by simp only [exprsOK] at h; cases h
  | _ :: _, [], h => by simp only [exprsOK] at h; cases h
  | _ :: ts, _ :: es, h => by
      simp only [exprsOK, Bool.and_eq_true] at h
      exact congrArg Nat.succ (exprsOK_length h.2)

lemma exprsOK_get {allowed : List Nat} :
    ∀ {targets : List Nat} {exprs : List (List Nat)},
      exprsOK allowed targets exprs = true →
      ∀ (j : Nat) (hj : j < targets.length),
        exprOK allowed (targets.getD j 0) (exprs.getD j []) = true
  | [], [], _, j, hj => by cases hj
  | [], _ :: _, h, _, _ => by simp only [exprsOK] at h; cases h
  | _ :: _, [], h, _, _ => by simp only [exprsOK] at h; cases h
  | t :: ts, e :: es, h, j, hj => by
      simp only [exprsOK, Bool.and_eq_true] at h
      cases j with
      | zero => exact h.1
      | succ j' =>
        simp only [List.getD_cons_succ]
        exact exprsOK_get h.2 j' (by simp only [List.length_cons] at hj; exact Nat.lt_of_succ_lt_succ hj)

lemma exprOK_parts {allowed : List Nat} {target : Nat} {expr : List Nat}
    (h : exprOK allowed target expr = true) :
    Zpd.MonomialCover11.xorMasks expr = target ∧
      ∀ x ∈ expr, x ∈ allowed := by
  simp only [exprOK, Bool.and_eq_true] at h
  rcases h with ⟨hxor, hmem⟩
  exact ⟨beq_iff_eq.mp hxor,
    fun x hx => memNat_sound (List.all_eq_true.mp hmem x hx)⟩

lemma list_all_lt_getD {L : List Nat} (h : L.all (fun x => x < 2 ^ 20) = true)
    {j : Nat} (hj : j < L.length) : L.getD j 0 < 2 ^ 20 := by
  rw [List.getD_eq_getElem L 0 hj]
  exact pBoolElim (List.all_eq_true.mp h (L[j]'hj) (List.getElem_mem hj))

lemma list_all_lt_getD_mem {L : List Nat} {j : Nat} (hj : j < L.length) :
    L.getD j 0 ∈ L := by
  rw [List.getD_eq_getElem L 0 hj]
  exact List.getElem_mem hj

lemma parityMask_ds_vanish_on_KW (d : S1Data.PlaneData)
    (hrows : rowsOK d = true)
    (h_rref_base : exprsOK d.rref d.base d.bExprs = true)
    (heqs : eqMasks d.hs = d.eqs)
    (horth : hsOrthOK d = true)
    (hds : exprsOK d.eqs d.ds d.dSels = true)
    {C : KSpace F2}
    (hC : C ∈ KW (Submodule.span F2 {vbNat F2 d.a, vbNat F2 d.b}))
    (l : Nat) (hl : l < d.ds.length) :
    S1ZeroData.parityMask (d.ds.getD l 0)
      (maskOfBits20 (fun k => freeCoordEquiv F2 C k == 1)) = false := by
  have hlT : l < d.ds.length := hl
  have htargetlen : d.ds.length = d.dSels.length := exprsOK_length (allowed := d.eqs) hds
  have hgetT : exprOK d.eqs (d.ds.getD l 0) (d.dSels.getD l []) = true := by
    have h := exprsOK_get (allowed := d.eqs) hds l hlT
    exact h
  -- need get expr for target l; exprsOK_get indexed by target length
  -- but target list is d.ds, so yes
  rcases exprOK_parts hgetT with ⟨hxor, hselmem⟩
  rw [← hxor]
  apply parityMask_xorMasks_false
  intro e he
  have heeq : e ∈ d.eqs := hselmem e he
  rw [← heqs] at heeq
  rcases mem_eqMasks heeq with ⟨h, hh, r, rfl⟩
  have horthh := hsOrth_dot horth hh
  exact parityMask_false_of_mem_KW hC horthh.1 horthh.2 r
noncomputable def pairF2LinearLeft (v : Fin 20 → F2) : (Fin 20 → F2) →ₗ[F2] F2 where
  toFun w := pairF2 v w
  map_add' := pairF2_add_right v
  map_smul' a w := pairF2_smul_right a v w

noncomputable def dualMaskLin (d : S1Data.PlaneData) :
    (Fin 20 → F2) →ₗ[F2] (Fin (nonPivots d.pivots).length → F2) where
  toFun v l := pairF2 (Zpd.MonomialCover11.maskVec (K := F2) (d.ds.getD l.val 0)) v
  map_add' v w := by
    funext l
    exact pairF2_add_right _ v w
  map_smul' a v := by
    funext l
    exact pairF2_smul_right a _ v

lemma dualMaskLin_apply (d : S1Data.PlaneData) (v : Fin 20 → F2)
    (l : Fin (nonPivots d.pivots).length) :
    dualMaskLin d v l =
      pairF2 (Zpd.MonomialCover11.maskVec (K := F2) (d.ds.getD l.val 0)) v := rfl

lemma dualMaskLin_surjective (d : S1Data.PlaneData)
    (hdual : dualOK d.pivots d.ds = true) :
    Function.Surjective (dualMaskLin d) := by
  intro a
  let Q := nonPivots d.pivots
  have hprop := dualOK_props hdual
  have hlen : d.ds.length = Q.length := hprop.1
  let v : Fin 20 → F2 := ∑ j : Fin Q.length,
    a j • Zpd.MonomialCover11.maskVec (K := F2) (2 ^ (Q.getD j.val 0))
  refine ⟨v, ?_⟩
  funext l
  change pairF2 (Zpd.MonomialCover11.maskVec (K := F2) (d.ds.getD l.val 0)) v = a l
  have hv : pairF2 (Zpd.MonomialCover11.maskVec (K := F2) (d.ds.getD l.val 0)) v =
      ∑ j : Fin Q.length, a j *
        pairF2 (Zpd.MonomialCover11.maskVec (K := F2) (d.ds.getD l.val 0))
          (Zpd.MonomialCover11.maskVec (K := F2) (2 ^ (Q.getD j.val 0))) := by
    change (pairF2LinearLeft (Zpd.MonomialCover11.maskVec (K := F2) (d.ds.getD l.val 0))) v = _
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [map_smul, smul_eq_mul]
    rfl
  rw [hv]
  rw [Finset.sum_eq_single l]
  · have hll : (l.val == l.val) = true := beq_self_eq_true l.val
    have hp := hprop.2 l.val l.val (by rw [hlen]; exact l.isLt) (by rw [hlen]; exact l.isLt)
    change S1ZeroData.parityMask (d.ds.getD l.val 0)
      (2 ^ (Q.getD l.val 0)) = _ at hp
    rw [pairF2_maskVec, hp, hll, bitF2_true, mul_one]
  · intro j _ hjl
    have hjQ : j.val < Q.length := j.isLt
    have hjl' : l.val ≠ j.val := fun h => hjl (Fin.ext h.symm)
    have hneq : (l.val == j.val) = false := by
      cases hbeq : (l.val == j.val) with
      | false => rfl
      | true => exact absurd (beq_iff_eq.mp hbeq) hjl'
    have hp := hprop.2 l.val j.val (by rw [hlen]; exact l.isLt) (by rw [hlen]; exact hjQ)
    change S1ZeroData.parityMask (d.ds.getD l.val 0)
      (2 ^ (Q.getD j.val 0)) = _ at hp
    rw [pairF2_maskVec, hp, hneq, bitF2_false, mul_zero]
  · intro hl
    exact (hl (Finset.mem_univ l)).elim
lemma pivot_nodup {R P : List Nat} (h : pivotOK R P = true) : P.Nodup := by
  have hp := pivotOK_props h
  rw [List.nodup_iff_injective_getElem]
  intro i j hij
  by_contra hne
  have hne_val : i.val ≠ j.val := fun hv => hne (Fin.ext hv)
  have hiR : i.val < R.length := by rw [hp.1]; exact i.isLt
  have hjR : j.val < R.length := by rw [hp.1]; exact j.isLt
  have hprop := hp.2.2 i.val j.val hiR hjR
  have hPi : P.getD i.val 0 = P[i] := by
    rw [List.getD_eq_getElem P 0 i.isLt]; rfl
  have hPj : P.getD j.val 0 = P[j] := by
    rw [List.getD_eq_getElem P 0 j.isLt]; rfl
  have heqP : P.getD i.val 0 = P.getD j.val 0 := by
    rw [hPi, hPj]
    exact hij
  have hbit := hprop.1
  rw [heqP] at hbit
  have hfalse := hprop.2 hne_val
  rw [hfalse] at hbit
  exact Bool.noConfusion hbit

lemma pivot_all_lt {R P : List Nat} (h : pivotOK R P = true) {p : Nat} (hp : p ∈ P) : p < 20 :=
  (pivotOK_props h).2.1 p hp

lemma nonPivots_length {R P : List Nat} (h : pivotOK R P = true) :
    (nonPivots P).length = 20 - R.length := by
  have hprops := pivotOK_props h
  have hlenRP := hprops.1
  have hnodupP : P.Nodup := pivot_nodup h
  have hnodupF : (nonPivots P).Nodup := List.Nodup.filter _ (List.nodup_range)
  have hsub : P.toFinset ⊆ Finset.range 20 := by
    intro x hx
    rw [List.mem_toFinset] at hx
    exact Finset.mem_range.mpr (hprops.2.1 x hx)
  have hem : ∀ x : Nat, (List.elem x P = false) ↔ x ∉ P := by
    intro x
    constructor
    · intro h hmem
      have htrue := List.elem_iff.mpr hmem
      rw [h] at htrue
      exact Bool.noConfusion htrue
    · intro hmem
      cases hb : List.elem x P with
      | false => rfl
      | true => exact absurd (List.elem_iff.mp hb) hmem
  have hto : (nonPivots P).toFinset = (Finset.range 20) \ P.toFinset := by
    ext x
    rw [List.mem_toFinset, Finset.mem_sdiff, List.mem_toFinset]
    constructor
    · intro hx
      rw [nonPivots, List.mem_filter, List.mem_range] at hx
      exact ⟨Finset.mem_range.mpr (by exact hx.1 |>.trans_eq rfl),
        fun hmem => by
          have hnot := hx.2
          have hnot' : List.elem x P = false := by
            cases hb : List.elem x P with
            | false => rfl
            | true => rw [hb] at hnot; exact Bool.noConfusion hnot
          exact (hem x).mp hnot' hmem⟩
    · rintro ⟨hxr, hxn⟩
      rw [nonPivots, List.mem_filter, List.mem_range]
      refine ⟨Finset.mem_range.mp hxr, ?_⟩
      rw [hem x |>.mpr hxn]
      rfl
  have hcardF : (nonPivots P).length = ((Finset.range 20) \ P.toFinset).card := by
    rw [← hto]
    exact (List.toFinset_card_of_nodup hnodupF).symm
  have hcardP : P.toFinset.card = P.length := List.toFinset_card_of_nodup hnodupP
  rw [hcardF, Finset.card_sdiff_of_subset hsub, Finset.card_range, hcardP, hlenRP]

lemma rref_mask_linearIndependent {R P : List Nat} (h : pivotOK R P = true) :
    LinearIndependent F2
      (fun j : Fin R.length =>
        Zpd.MonomialCover11.maskVec (K := F2) (R.getD j.val 0)) := by
  have hprops := pivotOK_props h
  rw [Fintype.linearIndependent_iff]
  intro g hg j
  have hjlt : j.val < R.length := j.isLt
  have hplt : P.getD j.val 0 < 20 := by
    rw [List.getD_eq_getElem P 0 (by rw [← hprops.1]; exact j.isLt)]
    exact hprops.2.1 _ (List.getElem_mem (by rw [← hprops.1]; exact j.isLt))
  let p : Fin 20 := ⟨P.getD j.val 0, hplt⟩
  have hcoord := congrFun hg p
  -- simplify LHS
  have hsum : (∑ i : Fin R.length, g i •
      Zpd.MonomialCover11.maskVec (K := F2) (R.getD i.val 0)) p =
      ∑ i : Fin R.length, g i *
        bitF2 ((R.getD i.val 0).testBit (P.getD j.val 0)) := by
    rw [Finset.sum_apply]
    apply Finset.sum_congr rfl
    intro i _
    rw [Pi.smul_apply, smul_eq_mul, maskVec_apply_bitF2]
  rw [hsum] at hcoord
  have hterm : (∑ i : Fin R.length, g i *
        bitF2 ((R.getD i.val 0).testBit (P.getD j.val 0))) = g j := by
    rw [Finset.sum_eq_single j]
    · have hpj := hprops.2.2 j.val j.val hjlt hjlt
      rw [hpj.1, bitF2_true, mul_one]
    · intro i _ hij
      have hir : i.val < R.length := i.isLt
      have hne : i.val ≠ j.val := fun he => hij (Fin.ext he)
      have hp2 := hprops.2.2 i.val j.val hir hjlt
      rw [hp2.2 hne, bitF2_false, mul_zero]
    · intro hj'
      exact (hj' (Finset.mem_univ j)).elim
  rw [hterm] at hcoord
  exact hcoord

lemma spanFree_eq_span_range_getD {L : List Nat} :
    spanFree L = Submodule.span F2 (Set.range fun j : Fin L.length =>
      freeMaskMat (K := F2) (L.getD j.val 0)) := by
  unfold spanFree
  congr 1
  ext y
  constructor
  · rintro ⟨⟨g, hg⟩, rfl⟩
    rw [List.mem_iff_get] at hg
    rcases hg with ⟨j, rfl⟩
    refine ⟨j, ?_⟩
    have hget : L.getD j.val 0 = L.get j := by
      rw [List.getD_eq_getElem L 0 j.isLt]
      rfl
    change freeMaskMat (K := F2) (L.getD j.val 0) = freeMaskMat (K := F2) (L.get j)
    rw [hget]
  · rintro ⟨j, rfl⟩
    exact ⟨⟨L.getD j.val 0, list_all_lt_getD_mem j.isLt⟩, rfl⟩

lemma freeMaskMat_getD_linearIndependent {R P : List Nat} (h : pivotOK R P = true) :
    LinearIndependent F2
      (fun j : Fin R.length => freeMaskMat (K := F2) (R.getD j.val 0)) := by
  have hmask := rref_mask_linearIndependent h
  rw [Fintype.linearIndependent_iff] at hmask ⊢
  intro g hg
  apply hmask g
  have hcong := congrArg (fun C : KSpace F2 => freeCoordEquiv F2 C) hg
  rw [map_zero] at hcong
  have hleft : freeCoordEquiv F2 (∑ i : Fin R.length,
      g i • freeMaskMat (K := F2) (R.getD i.val 0)) =
      ∑ i : Fin R.length,
        g i • Zpd.MonomialCover11.maskVec (K := F2) (R.getD i.val 0) := by
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul, freeMaskMat_apply]
  rw [hleft] at hcong
  exact hcong

lemma finrank_spanFree_rref {R P : List Nat} (h : pivotOK R P = true) :
    Module.finrank F2 (spanFree R) = R.length := by
  have hli := freeMaskMat_getD_linearIndependent h
  rw [spanFree_eq_span_range_getD]
  rw [finrank_span_eq_card hli]
  rw [Fintype.card_fin]
noncomputable def psiMask (d : S1Data.PlaneData) :
    KSpace F2 →ₗ[F2] (Fin (nonPivots d.pivots).length → F2) :=
  (dualMaskLin d).comp (freeCoordEquiv F2).toLinearMap

lemma psiMask_apply (d : S1Data.PlaneData) (C : KSpace F2)
    (l : Fin (nonPivots d.pivots).length) :
    psiMask d C l =
      pairF2 (Zpd.MonomialCover11.maskVec (K := F2) (d.ds.getD l.val 0))
        (freeCoordEquiv F2 C) := rfl

lemma nonPivots_len_le {R P : List Nat} (h : pivotOK R P = true) :
    R.length ≤ 20 := by
  have hp := pivotOK_props h
  have hnodup : P.Nodup := pivot_nodup h
  have hsub : P.toFinset ⊆ Finset.range 20 := by
    intro x hx
    rw [List.mem_toFinset] at hx
    exact Finset.mem_range.mpr (hp.2.1 x hx)
  have hcard : P.toFinset.card = P.length := List.toFinset_card_of_nodup hnodup
  have hle : P.toFinset.card ≤ (Finset.range 20).card := Finset.card_le_card hsub
  rw [hcard, Finset.card_range, ← hp.1] at hle
  exact hle

lemma psiMask_surjective (d : S1Data.PlaneData)
    (hdual : dualOK d.pivots d.ds = true) :
    Function.Surjective (psiMask d) := by
  intro a
  obtain ⟨v, hv⟩ := dualMaskLin_surjective d hdual a
  obtain ⟨C, hC⟩ := (freeCoordEquiv F2).surjective v
  refine ⟨C, ?_⟩
  funext l
  change dualMaskLin d (freeCoordEquiv F2 C) l = a l
  rw [hC]
  exact congrFun hv l

lemma ker_psiMask_le_spanFree (d : S1Data.PlaneData)
    (hrows : rowsOK d = true)
    (hbase_rref : exprsOK d.base d.rref d.rExprs = true)
    (hrref_base : exprsOK d.rref d.base d.bExprs = true)
    (heqs : eqMasks d.hs = d.eqs)
    (horth : hsOrthOK d = true)
    (hds : exprsOK d.eqs d.ds d.dSels = true)
    (hpiv : pivotOK d.rref d.pivots = true)
    (hdual : dualOK d.pivots d.ds = true)
    (hsmallR : d.rref.all (fun x => x < 2 ^ 20) = true) :
    KW (Submodule.span F2 {vbNat F2 d.a, vbNat F2 d.b}) =
      spanFree d.rref := by
  have hrows_all := hrows
  -- base in KW
  have hbaseKW : spanFree d.base ≤
      KW (Submodule.span F2 {vbNat F2 d.a, vbNat F2 d.b}) :=
    spanFree_le_of_mem _ (fun g hg => freeMaskMat_mem_KW_of_rowsOK hrows hg)
  have hrref_base_span : spanFree d.rref ≤ spanFree d.base :=
    spanFree_le_of_mem _ (fun g hg => exprsOK_sound hbase_rref g hg)
  have hbase_rref_span : spanFree d.base ≤ spanFree d.rref :=
    spanFree_le_of_mem _ (fun g hg => exprsOK_sound hrref_base g hg)
  have hrrefKW : spanFree d.rref ≤
      KW (Submodule.span F2 {vbNat F2 d.a, vbNat F2 d.b}) :=
    le_trans hrref_base_span hbaseKW
  -- prove every D vanishes on KW
  have hKWD : ∀ {C : KSpace F2},
      C ∈ KW (Submodule.span F2 {vbNat F2 d.a, vbNat F2 d.b}) →
      ∀ (l : Nat) (hl : l < d.ds.length),
        S1ZeroData.parityMask (d.ds.getD l 0)
          (maskOfBits20 (fun k => freeCoordEquiv F2 C k == 1)) = false := by
    intro C hC l hl
    exact parityMask_ds_vanish_on_KW d hrows hrref_base heqs horth hds hC l hl
  -- Ψ kills KW
  have hKWker : KW (Submodule.span F2 {vbNat F2 d.a, vbNat F2 d.b}) ≤
      LinearMap.ker (psiMask d) := by
    intro C hC
    rw [LinearMap.mem_ker]
    funext l
    rw [psiMask_apply]
    have hpropdual := dualOK_props hdual
    have hlen : d.ds.length = (nonPivots d.pivots).length := hpropdual.1
    have hl : l.val < d.ds.length := by rw [hlen]; exact l.isLt
    have hpar := hKWD hC l.val hl
    change S1ZeroData.parityMask (d.ds.getD l.val 0)
      (maskOfBits20 (fun k => freeCoordEquiv F2 C k == 1)) = false at hpar
    have hpf := parityMask_eq_false_iff_pairF2 (d.ds.getD l.val 0)
      (maskOfBits20 (fun k => freeCoordEquiv F2 C k == 1))
    rw [hpf] at hpar
    rw [maskVec_vecMask] at hpar
    exact hpar
  -- Ψ kills spanFree rref
  have hSpanKer : spanFree d.rref ≤ LinearMap.ker (psiMask d) :=
    le_trans hrrefKW hKWker
  -- finrank ker Ψ = R.length
  have hsurj := psiMask_surjective d hdual
  have hrange : (psiMask d).range = ⊤ := LinearMap.range_eq_top.mpr hsurj
  have hrangeDim : Module.finrank F2 ((psiMask d).range) =
      (nonPivots d.pivots).length := by
    rw [hrange, finrank_top, Module.finrank_fin_fun]
  have hrank := LinearMap.finrank_range_add_finrank_ker (psiMask d)
  rw [hrangeDim, finrank_KSpace] at hrank
  have hQ : (nonPivots d.pivots).length = 20 - d.rref.length :=
    nonPivots_length hpiv
  have hRle := nonPivots_len_le hpiv
  have hkerdim : Module.finrank F2 (LinearMap.ker (psiMask d)) = d.rref.length := by
    let k := Module.finrank F2 (LinearMap.ker (psiMask d))
    have hrank' : k + (nonPivots d.pivots).length = 20 := by
      change Module.finrank F2 (LinearMap.ker (psiMask d)) +
        (nonPivots d.pivots).length = 20
      rw [Nat.add_comm]
      exact hrank
    have hk : k + (20 - d.rref.length) = 20 := by
      calc k + (20 - d.rref.length)
          = k + (nonPivots d.pivots).length := by rw [hQ]
        _ = 20 := hrank'
    have hcancel : k + (20 - d.rref.length) =
        d.rref.length + (20 - d.rref.length) := by
      rw [Nat.add_sub_of_le hRle]
      exact hk
    exact Nat.add_right_cancel hcancel
  have hspanDim := finrank_spanFree_rref hpiv
  have hker_eq : LinearMap.ker (psiMask d) = spanFree d.rref := by
    symm
    apply Submodule.eq_of_le_of_finrank_eq hSpanKer
    rw [hkerdim, hspanDim]
  rw [hker_eq] at hKWker
  exact le_antisymm hKWker hrrefKW
def smallListOK (L : List Nat) : Bool := L.all (fun x => x < 2 ^ 20)

def planeCert (d : S1Data.PlaneData) : Bool :=
  rowsOK d &&
  exprsOK d.base d.rref d.rExprs &&
  exprsOK d.rref d.base d.bExprs &&
  (eqMasks d.hs == d.eqs) &&
  hsOrthOK d &&
  smallListOK d.base &&
  smallListOK d.rref &&
  smallListOK d.eqs &&
  smallListOK d.ds &&
  pivotOK d.rref d.pivots &&
  exprsOK d.eqs d.ds d.dSels &&
  dualOK d.pivots d.ds

theorem headCertOK : S1Data.headData.all planeCert = true := rfl
theorem coreCertOK : S1Data.coreData.all planeCert = true := rfl
def Good (d : S1Data.PlaneData) : Prop :=
  rowsOK d = true ∧
  exprsOK d.base d.rref d.rExprs = true ∧
  exprsOK d.rref d.base d.bExprs = true ∧
  eqMasks d.hs = d.eqs ∧
  hsOrthOK d = true ∧
  smallListOK d.base = true ∧
  smallListOK d.rref = true ∧
  smallListOK d.eqs = true ∧
  smallListOK d.ds = true ∧
  pivotOK d.rref d.pivots = true ∧
  exprsOK d.eqs d.ds d.dSels = true ∧
  dualOK d.pivots d.ds = true

lemma planeCert_good {d : S1Data.PlaneData} (h : planeCert d = true) : Good d := by
  unfold planeCert at h
  simp only [Bool.and_eq_true, beq_iff_eq, and_assoc] at h
  unfold Good
  exact h

lemma good_of_mem_head {d : S1Data.PlaneData} (hd : d ∈ S1Data.headData) : Good d :=
  planeCert_good (List.all_eq_true.mp headCertOK d hd)

lemma good_of_mem_core {d : S1Data.PlaneData} (hd : d ∈ S1Data.coreData) : Good d :=
  planeCert_good (List.all_eq_true.mp coreCertOK d hd)

lemma headData_length : S1Data.headData.length = 10 := rfl
lemma coreData_length : S1Data.coreData.length = 15 := rfl

lemma KW_eq_spanFree_of_good {d : S1Data.PlaneData} (h : Good d) :
    KW (Submodule.span F2 {vbNat F2 d.a, vbNat F2 d.b}) = spanFree d.rref := by
  rcases h with ⟨hrows, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
  exact ker_psiMask_le_spanFree d hrows h1 h2 h3 h4 h10 h9 h11 h6

end S1
end Monomial
end ZpdAffineRank
