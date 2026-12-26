import Research.Zpd.AffineRankN11FinVec

/-!
# Span masks, dual checks and orthogonality for `Vec31`
-/

open Matrix ZpdAffineRank
open scoped BigOperators

set_option linter.unusedVariables false
set_option maxHeartbeats 2000000
set_option maxRecDepth 1000000

namespace ZpdAffineRank
namespace N11
namespace Finite

/-! ## Span masks and checkers -/

/-- `l[k]` for `k : Fin l.length`. -/
def listGet {α : Type*} (l : List α) (k : Fin l.length) : α := l[k.val]'k.isLt

lemma listGet_mem {α : Type*} (l : List α) (k : Fin l.length) : listGet l k ∈ l :=
  List.getElem_mem k.isLt

/-- The span of the 31-bit vectors of a mask list. -/
def spanMasks (l : List Nat) : Submodule F2 Vec31 :=
  Submodule.span F2 (Set.range (fun k : Fin l.length => vecOfNat (listGet l k)))

lemma spanMasks_empty : spanMasks [] = ⊥ := by
  unfold spanMasks
  have : (Set.range (fun k : Fin ([] : List Nat).length => vecOfNat (listGet [] k))) = ∅ := by
    ext x
    constructor
    · rintro ⟨k, _⟩
      exact Fin.elim0 k
    · intro hx
      cases hx
  rw [this, Submodule.span_empty]

lemma spanMasks_cons_le (m : Nat) (ms : List Nat) :
    spanMasks ms ≤ spanMasks (m :: ms) := by
  rw [spanMasks, Submodule.span_le]
  rintro _ ⟨k, rfl⟩
  apply Submodule.subset_span
  refine ⟨⟨k.val + 1, by simp only [List.length_cons]; exact Nat.succ_lt_succ k.isLt⟩, ?_⟩
  show vecOfNat (listGet (m :: ms) ⟨k.val + 1, _⟩) = vecOfNat (listGet ms k)
  congr 1

/-- XOR of a list of masks selected by the bits of `comb`. -/
def xorLinear : Nat → List Nat → Nat
  | _, [] => 0
  | comb, m :: ms =>
      (if comb.testBit 0 then m else 0) ^^^ xorLinear (comb >>> 1) ms

/-- Vector-level version of `xorLinear`. -/
def vecLinear : Nat → List Vec31 → Vec31
  | _, [] => 0
  | comb, v :: vs =>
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

lemma vecLinear_mem_spanMasks (l : List Nat) :
    ∀ c : Nat, vecLinear c (l.map vecOfNat) ∈ spanMasks l := by
  induction l with
  | nil =>
      intro c
      change vecLinear c ([] : List Vec31) ∈ spanMasks []
      rw [show vecLinear c ([] : List Vec31) = 0 from rfl]
      exact (spanMasks []).zero_mem
  | cons m ms ih =>
      intro c
      simp only [List.map_cons]
      change (if c.testBit 0 then vecOfNat m else 0) +
        vecLinear (c >>> 1) (ms.map vecOfNat) ∈ spanMasks (m :: ms)
      apply Submodule.add_mem
      · by_cases hb : c.testBit 0 = true
        · rw [if_pos hb]
          apply Submodule.subset_span
          refine ⟨⟨0, by simp only [List.length_cons]; norm_num⟩, ?_⟩
          show vecOfNat (listGet (m :: ms) ⟨0, _⟩) = vecOfNat m
          congr 1
        · rw [if_neg hb]
          exact (spanMasks (m :: ms)).zero_mem
      · exact spanMasks_cons_le m ms (ih (c >>> 1))

lemma vecOfNat_xorLinear_mem_spanMasks (comb : Nat) (l : List Nat) :
    vecOfNat (xorLinear comb l) ∈ spanMasks l := by
  rw [vecOfNat_xorLinear]
  exact vecLinear_mem_spanMasks l comb

def checkCombs : List Nat → List Nat → List Nat → Bool
  | [], _, [] => true
  | t :: ts, basis, c :: cs => Nat.beq (xorLinear c basis) t && checkCombs ts basis cs
  | _, _, _ => false

lemma checkCombs_sound (basis : List Nat) :
    ∀ (targets combs : List Nat), checkCombs targets basis combs = true →
      ∀ t ∈ targets, vecOfNat t ∈ spanMasks basis := by
  intro targets
  induction targets with
  | nil =>
      intro combs h t ht
      simp only [List.mem_nil_iff] at ht
  | cons t ts ih =>
      intro combs h x hx
      cases combs with
      | nil =>
          simp only [checkCombs] at h
          exact Bool.noConfusion h
      | cons c cs =>
          simp only [checkCombs, Bool.and_eq_true, Nat.beq_eq] at h
          obtain ⟨ht, hrest⟩ := h
          rcases List.mem_cons.mp hx with rfl | hmem
          · rw [← ht]
            exact vecOfNat_xorLinear_mem_spanMasks c basis
          · exact ih cs hrest x hmem

/-- The Boolean dot product of two masks, with a single `true → 1` conversion. -/
lemma dotVec_eq_if_dotBit (a b : Nat) :
    dotVec (vecOfNat a) (vecOfNat b) = if dotBit a b then (1 : F2) else 0 :=
  dotVec_vecOfNat a b

lemma bool_not_eq_true_iff (b : Bool) : ((!b) = true) ↔ (b = false) := by
  cases b <;> simp

def checkOrth (bs ws : List Nat) : Bool :=
  bs.all (fun b => ws.all (fun w => !(dotBit w b)))

lemma checkOrth_sound {bs ws : List Nat} (h : checkOrth bs ws = true) :
    ∀ b ∈ bs, ∀ w ∈ ws, dotBit w b = false := by
  unfold checkOrth at h
  rw [List.all_eq_true] at h
  intro b hb w hw
  have h1 := h b hb
  rw [List.all_eq_true] at h1
  have h2 := h1 w hw
  exact (bool_not_eq_true_iff (dotBit w b)).mp h2

def checkDual (bs cs : List Nat) : Bool :=
  Nat.beq bs.length cs.length &&
  (List.finRange cs.length).all (fun i =>
    (List.finRange bs.length).all (fun j =>
      Nat.beq (if dotBit (cs.getD i.val 0) (bs.getD j.val 0) then 1 else 0)
              (if i.val = j.val then 1 else 0)))

lemma nat_ite_one_zero_eq_iff {b : Bool} {P : Prop} [Decidable P]
    (h : (if b then (1 : Nat) else 0) = (if P then 1 else 0)) :
    (b = true ↔ P) := by
  cases b <;> by_cases hp : P <;>
    simp only [Bool.false_eq_true, hp, ite_true, ite_false] at h ⊢
  · exact absurd h (by norm_num)
  · exact absurd h (by norm_num)

lemma checkDual_spec {bs cs : List Nat} (h : checkDual bs cs = true) :
    bs.length = cs.length ∧
    ∀ (j k : Nat) (hj : j < bs.length) (hk : k < bs.length),
      (dotBit (cs.getD j 0) (bs.getD k 0) = true ↔ j = k) := by
  unfold checkDual at h
  rw [Bool.and_eq_true, Nat.beq_eq] at h
  obtain ⟨hlen, hall⟩ := h
  constructor
  · exact hlen
  · intro j k hj hk
    have hjlt : j < cs.length := by rw [← hlen]; exact hj
    let j' : Fin cs.length := ⟨j, hjlt⟩
    have hmem_i : j' ∈ List.finRange cs.length := List.mem_finRange j'
    have h1 := (List.all_eq_true.mp hall) j' hmem_i
    let k' : Fin bs.length := ⟨k, hk⟩
    have hmem_j : k' ∈ List.finRange bs.length := List.mem_finRange k'
    have h2 := (List.all_eq_true.mp h1) k' hmem_j
    rw [Nat.beq_eq] at h2
    exact nat_ite_one_zero_eq_iff h2

lemma dotBit_iff_dotVec_true (u x : Nat) :
    dotBit u x = true ↔ dotVec (vecOfNat u) (vecOfNat x) = 1 := by
  rw [dotVec_vecOfNat]
  cases h : dotBit u x <;> simp [h, zmod2_one_ne_zero]

lemma listGet_eq_getD {α : Type*} (l : List α) (k : Fin l.length) (d : α) :
    listGet l k = l.getD k.val d := by
  rw [List.getD_eq_getElem l d k.isLt]
  rfl

lemma linearIndependent_of_checkDual {bs cs : List Nat} (h : checkDual bs cs = true) :
    LinearIndependent F2 (fun k : Fin bs.length => vecOfNat (listGet bs k)) := by
  have hspec := checkDual_spec h
  obtain ⟨hlen, hdelta⟩ := hspec
  rw [Fintype.linearIndependent_iff]
  intro g hg j
  let cj : Nat := listGet cs ⟨j.val, hlen ▸ j.isLt⟩
  have hcjD : cj = cs.getD j.val 0 := by
    rw [← listGet_eq_getD cs ⟨j.val, hlen ▸ j.isLt⟩ 0]
  have hget : ∀ k : Fin bs.length, listGet bs k = bs.getD k.val 0 := by
    intro k
    exact listGet_eq_getD bs k 0
  have hterm : ∀ k : Fin bs.length,
      dotVec (vecOfNat cj) (g k • vecOfNat (listGet bs k)) =
        if k = j then g k else 0 := by
    intro k
    rw [dotVec_smul_right]
    by_cases hkj : k = j
    · subst hkj
      have hb : dotBit cj (listGet bs k) = true := by
        rw [hcjD, hget k]
        exact (hdelta k.val k.val k.isLt k.isLt).mpr rfl
      rw [dotVec_vecOfNat, hb]
      simp only [ite_true, Bool.true_eq_false, if_true, mul_one]
    · have hne : j.val ≠ k.val := fun hv => hkj (Fin.ext hv.symm)
      have hb : dotBit cj (listGet bs k) = false := by
        rw [hcjD, hget k]
        cases hbit : dotBit (cs.getD j.val 0) (bs.getD k.val 0)
        · rfl
        · exact absurd ((hdelta j.val k.val j.isLt k.isLt).mp hbit) hne
      rw [dotVec_vecOfNat, hb]
      simp only [Bool.false_eq_true, ite_false, if_false, mul_zero]
      rw [if_neg hkj]
  have hsum : dotVec (vecOfNat cj) (∑ k : Fin bs.length, g k • vecOfNat (listGet bs k)) =
      ∑ k : Fin bs.length, dotVec (vecOfNat cj) (g k • vecOfNat (listGet bs k)) := by
    let L : Vec31 →ₗ[F2] F2 :=
      { toFun := fun v => dotVec (vecOfNat cj) v
        map_add' := by intro v w; exact dotVec_add_right (vecOfNat cj) v w
        map_smul' := by
          intro a v
          rw [dotVec_smul_right, smul_eq_mul]
          rfl }
    change L (∑ k : Fin bs.length, g k • vecOfNat (listGet bs k)) = _
    rw [map_sum]
    rfl
  have hdot : dotVec (vecOfNat cj)
      (∑ k : Fin bs.length, g k • vecOfNat (listGet bs k)) = 0 := by
    have hcongr := congrArg (fun v => dotVec (vecOfNat cj) v) hg
    simpa only [dotVec_zero_right] using hcongr
  rw [hsum] at hdot
  simp only [hterm] at hdot
  have hsumj : (∑ k : Fin bs.length, if k = j then g k else 0) = g j := by
    rw [Finset.sum_eq_single j]
    · simp only [if_true]
    · intro k _ hkj
      simp only [hkj, if_false]
    · intro hj
      exact absurd (Finset.mem_univ j) hj
  rw [hsumj] at hdot
  exact hdot

/-! ## The dot product as a nondegenerate bilinear form -/

def dotBilin : LinearMap.BilinForm F2 Vec31 where
  toFun u :=
    { toFun := fun v => dotVec u v
      map_add' := by intro v w; exact dotVec_add_right u v w
      map_smul' := by
        intro a v
        rw [dotVec_smul_right, smul_eq_mul]
        rfl }
  map_add' u w := by
    apply LinearMap.ext
    intro v
    exact dotVec_add_left u w v
  map_smul' a u := by
    apply LinearMap.ext
    intro v
    change dotVec (a • u) v = (RingHom.id F2) a • dotVec u v
    rw [dotVec_smul_left, smul_eq_mul, RingHom.id_apply]

lemma dotBilin_apply (u v : Vec31) : dotBilin u v = dotVec u v := rfl

lemma dotBilin_isSymm : dotBilin.IsSymm := by
  constructor
  intro u v
  exact dotVec_comm u v

lemma dotBilin_nondegenerate : dotBilin.Nondegenerate := by
  constructor
  · intro x hx
    funext k
    have h := hx (Pi.single k (1 : F2))
    change dotVec x (Pi.single k (1 : F2)) = 0 at h
    rw [dotVec_single_right] at h
    exact h
  · intro y hy
    funext k
    have h := hy (Pi.single k (1 : F2))
    change dotVec (Pi.single k (1 : F2)) y = 0 at h
    rw [dotVec_comm, dotVec_single_right] at h
    exact h

lemma finrank_vec31 : Module.finrank F2 Vec31 = 31 := by
  unfold Vec31
  rw [Module.finrank_fin_fun]

/-- Linear map `x ↦ dotVec x y`. -/
def dotVecRight (y : Vec31) : Vec31 →ₗ[F2] F2 where
  toFun x := dotVec x y
  map_add' := by intro x1 x2; exact dotVec_add_left x1 x2 y
  map_smul' := by
    intro a x
    rw [dotVec_smul_left, smul_eq_mul]
    rfl

lemma exists_listGet_of_mem {α : Type*} {l : List α} {a : α} (ha : a ∈ l) :
    ∃ k : Fin l.length, listGet l k = a := by
  rw [List.mem_iff_getElem] at ha
  obtain ⟨n, hn, hna⟩ := ha
  exact ⟨⟨n, hn⟩, hna⟩

lemma finrank_spanMasks (l : List Nat)
    (h : LinearIndependent F2 (fun k : Fin l.length => vecOfNat (listGet l k))) :
    Module.finrank F2 (spanMasks l) = l.length := by
  rw [spanMasks]
  rw [finrank_span_eq_card h]
  simp only [Fintype.card_fin]

/-- If `bs` and `ws` are orthogonal, the span of `ws` is contained in the
orthogonal complement of the span of `bs`. -/
lemma spanMasks_orth_le {bs ws : List Nat} (horth : checkOrth bs ws = true) :
    spanMasks ws ≤ dotBilin.orthogonal (spanMasks bs) := by
  have horth' := checkOrth_sound horth
  rw [spanMasks, Submodule.span_le]
  rintro _ ⟨k, rfl⟩
  change vecOfNat (listGet ws k) ∈ dotBilin.orthogonal (spanMasks bs)
  rw [LinearMap.BilinForm.mem_orthogonal_iff]
  intro x hx
  let y : Vec31 := vecOfNat (listGet ws k)
  let f : Vec31 →ₗ[F2] F2 := dotVecRight y
  have hgen : ∀ g ∈ bs, f (vecOfNat g) = 0 := by
    intro g hg
    have hb : dotBit (listGet ws k) g = false :=
      horth' g hg _ (listGet_mem _ k)
    have hdv : dotVec y (vecOfNat g) = 0 := dotVec_of_dotBit_false _ _ hb
    change dotVec (vecOfNat g) y = 0
    rw [dotVec_comm]
    exact hdv
  have hker : spanMasks bs ≤ LinearMap.ker f := by
    rw [spanMasks, Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker]
    exact hgen (listGet bs j) (listGet_mem _ j)
  have hzero := hker hx
  rw [LinearMap.mem_ker] at hzero
  change dotVec x y = 0 at hzero
  exact hzero

/-- If `checkOrth bs ws`, `checkDual bs` and `checkDual ws` hold and
`bs.length + ws.length = 31`, then `spanMasks ws` is exactly the orthogonal
complement of `spanMasks bs`. -/
lemma orthogonal_eq_of_checks {bs ws cs ds : List Nat}
    (horth : checkOrth bs ws = true)
    (hdbs : checkDual bs cs = true)
    (hdws : checkDual ws ds = true)
    (hlen : bs.length + ws.length = 31) :
    dotBilin.orthogonal (spanMasks bs) = spanMasks ws := by
  have hLIbs := linearIndependent_of_checkDual hdbs
  have hLIws := linearIndependent_of_checkDual hdws
  have hle := spanMasks_orth_le horth
  have hrankbs : Module.finrank F2 (spanMasks bs) = bs.length := finrank_spanMasks bs hLIbs
  have hrankws : Module.finrank F2 (spanMasks ws) = ws.length := finrank_spanMasks ws hLIws
  have horthrank : Module.finrank F2 (dotBilin.orthogonal (spanMasks bs)) =
      Module.finrank F2 Vec31 - Module.finrank F2 (spanMasks bs) :=
    LinearMap.BilinForm.finrank_orthogonal dotBilin_nondegenerate _
  rw [finrank_vec31, hrankbs] at horthrank
  have hsub : 31 - bs.length = ws.length := by
    rw [← hlen]
    exact Nat.add_sub_cancel_left bs.length ws.length
  have hfin : Module.finrank F2 (spanMasks ws) =
      Module.finrank F2 (dotBilin.orthogonal (spanMasks bs)) := by
    rw [horthrank, hsub]
    exact hrankws
  exact (Submodule.eq_of_le_of_finrank_eq hle hfin).symm

def allNot (x : Nat) (W : List Nat) : Bool :=
  W.foldl (fun acc u => acc && (!(dotBit u x))) true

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

/-- If `ws` is a dual basis of `bs` in the sense of `checkOrth` and
`checkDual` (with `bs.length + ws.length = 31`), then membership in
`spanMasks bs` is equivalent to vanishing of all dotted masks of `ws`. -/
lemma mem_spanMasks_iff_allNot {bs ws cs ds : List Nat}
    (horth : checkOrth bs ws = true)
    (hdbs : checkDual bs cs = true)
    (hdws : checkDual ws ds = true)
    (hlen : bs.length + ws.length = 31) (x : Nat) :
    vecOfNat x ∈ spanMasks bs ↔ allNot x ws = true := by
  have horthEq := orthogonal_eq_of_checks horth hdbs hdws hlen
  have hrefl : dotBilin.IsRefl := dotBilin_isSymm.isRefl
  have hdouble : dotBilin.orthogonal (dotBilin.orthogonal (spanMasks bs)) =
      spanMasks bs :=
    LinearMap.BilinForm.orthogonal_orthogonal dotBilin_nondegenerate hrefl _
  constructor
  · intro hx
    rw [allNot_eq_true_iff]
    intro w hw
    rw [dotBit_iff_dotVec]
    obtain ⟨k, hk⟩ := exists_listGet_of_mem hw
    have hwOrth : vecOfNat w ∈ dotBilin.orthogonal (spanMasks bs) := by
      rw [horthEq]
      apply Submodule.subset_span
      refine ⟨k, ?_⟩
      change vecOfNat (listGet ws k) = vecOfNat w
      rw [hk]
    have hB := (LinearMap.BilinForm.mem_orthogonal_iff.mp hwOrth) (vecOfNat x) hx
    change dotVec (vecOfNat x) (vecOfNat w) = 0 at hB
    rw [dotVec_comm]
    exact hB
  · intro hall
    have horth_wp : vecOfNat x ∈
        dotBilin.orthogonal (spanMasks ws) := by
      rw [LinearMap.BilinForm.mem_orthogonal_iff]
      intro y hy
      let f : Vec31 →ₗ[F2] F2 := dotVecRight (vecOfNat x)
      have hker : spanMasks ws ≤ LinearMap.ker f := by
        rw [spanMasks, Submodule.span_le]
        rintro _ ⟨k, rfl⟩
        rw [SetLike.mem_coe, LinearMap.mem_ker]
        change dotVec (vecOfNat (listGet ws k)) (vecOfNat x) = 0
        have hbit : dotBit (listGet ws k) x = false :=
          (allNot_eq_true_iff x ws).mp hall _ (listGet_mem _ k)
        exact dotVec_of_dotBit_false _ _ hbit
      have hzero := hker hy
      rw [LinearMap.mem_ker] at hzero
      exact hzero
    have hx2 : vecOfNat x ∈
        dotBilin.orthogonal (dotBilin.orthogonal (spanMasks bs)) := by
      rw [horthEq]
      exact horth_wp
    rw [hdouble] at hx2
    exact hx2

end Finite
end N11
end ZpdAffineRank
