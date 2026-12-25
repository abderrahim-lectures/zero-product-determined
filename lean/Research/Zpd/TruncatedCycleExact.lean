import Research.Zpd.TruncatedCyclePhi

/-!
# Exact dimension of `W_0(B_q)`

Explicit spanning family of zero-pair tensors attaining the bound
`dim W_0(B_q) = dim ker T - 1`, with dimension counts evaluated for
`q = 2,3,4,5,6`.
-/

set_option linter.unusedSectionVars false
set_option maxRecDepth 200000

open scoped TensorProduct
open LinearMap

namespace TruncatedCycle

namespace Bq

variable {F : Type*} [Field F] {q : ℕ} [NeZero q]

/-! ## Coordinate predicates and free basis tensors -/

/-- Coordinates `(i,r,j,s)` of basis tensors `p_{i,r} ⊗ p_{j,s}`. -/
abbrev Coord (q : ℕ) := Fin q × Fin (q+1) × Fin q × Fin (q+1)

/-- Computable Boolean form of the "free coordinate" predicate. -/
def isFreeB (q : ℕ) (c : Coord q) : Bool :=
  let i := c.1
  let r := c.2.1
  let j := c.2.2.1
  let s := c.2.2.2
  let t := r.val + s.val
  if t = 0 then (if i = j then false else true)
  else if t < q then
    (if j.val = (i.val + r.val) % q then false else true) &&
      (if i.val = (j.val + s.val) % q then false else true)
  else if t = q then (if j.val = (i.val + r.val) % q then false else true)
  else true

/-- The set of free coordinates for `B_q`. -/
def freeSet (q : ℕ) : Finset (Coord q) :=
  Finset.univ.filter (fun c => isFreeB q c)

@[simp] lemma mem_freeSet_iff (c : Coord q) :
    c ∈ freeSet q ↔ isFreeB q c = true := by
  simp only [freeSet, Finset.mem_filter, Finset.mem_univ, true_and]

/-- The basis tensor attached to a coordinate. -/
noncomputable def coordTensor (c : Coord q) : Bq F q ⊗[F] Bq F q :=
  p c.1 c.2.1.val ⊗ₜ[F] p c.2.2.1 c.2.2.2.val

/-- The tensor-coordinate functional attached to a coordinate. -/
noncomputable def coordCoeff (c : Coord q) : Bq F q ⊗[F] Bq F q →ₗ[F] F :=
  tensorCoeff c.1 c.2.1 c.2.2.1 c.2.2.2

lemma coordCoeff_tmul (c : Coord q) (x y : Bq F q) :
    coordCoeff (F := F) (q := q) c (x ⊗ₜ[F] y) =
      x.coeff c.1 c.2.1 * y.coeff c.2.2.1 c.2.2.2 := rfl

lemma coordCoeff_coordTensor (c c' : Coord q) :
    coordCoeff (F := F) (q := q) c' (coordTensor (F := F) (q := q) c) =
      (if c'.1 = c.1 ∧ c'.2.1.val = c.2.1.val then (1 : F) else 0) *
      (if c'.2.2.1 = c.2.2.1 ∧ c'.2.2.2.val = c.2.2.2.val then (1 : F) else 0) := by
  rw [coordTensor, coordCoeff_tmul]
  simp only [coeff_p]

lemma coordTensor_eq_zero_of_free_bound {c c' : Coord q}
    (hc : c ∈ freeSet q) (hne : c' ≠ c) :
    coordCoeff (F := F) (q := q) c' (coordTensor (F := F) (q := q) c) = 0 := by
  rw [coordCoeff_coordTensor]
  by_cases h1 : c'.1 = c.1 ∧ c'.2.1.val = c.2.1.val
  · have h2 : ¬ (c'.2.2.1 = c.2.2.1 ∧ c'.2.2.2.val = c.2.2.2.val) := by
      intro h
      apply hne
      ext <;> simp only [h1.1, h1.2, h.1, h.2]
    rw [if_pos h1, if_neg h2, mul_zero]
  · rw [if_neg h1, zero_mul]


/-! ## A linear independence criterion from pivot functionals -/

lemma finrank_span_finset_eq_card {ι M : Type*} [AddCommGroup M] [Module F M]
    (s : Finset ι) (v : ι → M) (φ : ι → (M →ₗ[F] F))
    (hdiag : ∀ i ∈ s, φ i (v i) = 1)
    (hoff : ∀ i ∈ s, ∀ j ∈ s, j ≠ i → φ j (v i) = 0) :
    Module.finrank F (Submodule.span F (v '' (s : Set ι))) = s.card := by
  classical
  let s' := {x : ι // x ∈ s}
  have hli : LinearIndependent F (fun i : s' => v i.val) := by
    rw [linearIndependent_iff']
    intro t g hsum i hi
    have hval : φ i.val (∑ j ∈ t, g j • v j.val) = 0 := by
      rw [hsum, map_zero]
    have hval' : ∑ j ∈ t, g j * φ i.val (v j.val) = 0 := by
      rw [← hval]
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [map_smul, smul_eq_mul]
    have hdelta : ∀ j ∈ t, φ i.val (v j.val) = if j = i then (1 : F) else 0 := by
      intro j hj
      by_cases hji : j = i
      · subst j
        rw [if_pos rfl]
        exact hdiag i.val i.property
      · have hne : i.val ≠ j.val := fun h => hji (Subtype.ext h.symm)
        rw [if_neg hji]
        exact hoff j.val j.property i.val i.property hne
    have hstep : (∑ j ∈ t, g j * φ i.val (v j.val)) = g i := by
      rw [Finset.sum_congr rfl (fun j hj => by rw [hdelta j hj])]
      rw [Finset.sum_eq_single i]
      · rw [if_pos rfl, _root_.mul_one]
      · intro j _ hji
        rw [if_neg hji, mul_zero]
      · intro hnot
        exact absurd hi hnot
    rw [hstep] at hval'
    exact hval'
  have hspan_eq : Submodule.span F (v '' (s : Set ι)) =
      Submodule.span F (Set.range (fun i : s' => v i.val)) := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨i, hi, rfl⟩
      exact Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact Submodule.subset_span ⟨i.val, i.property, rfl⟩
  rw [hspan_eq, finrank_span_eq_card hli]
  exact Fintype.card_coe s

lemma freeTensor_mem_W0 {c : Coord q} (hc : c ∈ freeSet q) :
    coordTensor (F := F) (q := q) c ∈ Zpd.Z2TwoSided (K := F) (A := Bq F q) := by
  rw [Zpd.Z2TwoSided]
  apply Submodule.subset_span
  refine ⟨p c.1 c.2.1.val, p c.2.2.1 c.2.2.2.val, ?_, ?_, rfl⟩
  · -- first product zero
    rw [mul_eq, mul_p]
    rw [if_neg]
    rintro ⟨hj, hle⟩
    have hcf := hc
    rw [mem_freeSet_iff] at hcf
    unfold isFreeB at hcf
    dsimp only at hcf
    set i := c.1
    set r := c.2.1
    set j := c.2.2.1
    set s := c.2.2.2
    have hsum_val : r.val + s.val ≤ q := hle
    have hsum_eq_shift : j.val = (i.val + r.val) % q := by
      rw [show j = shift i r.val from hj]
      rfl
    by_cases h0 : r.val + s.val = 0
    · rw [if_pos h0] at hcf
      have hr0 : r.val = 0 := by linarith
      have hjval : j.val = i.val := by
        rw [hsum_eq_shift, hr0, Nat.add_zero, Nat.mod_eq_of_lt i.isLt]
      have hjeq : j = i := Fin.ext hjval
      by_cases hij : i = j
      · rw [if_pos hij] at hcf
        exact Bool.false_ne_true hcf
      · exact hij hjeq.symm
    · rw [if_neg h0] at hcf
      by_cases hlt : r.val + s.val < q
      · rw [if_pos hlt] at hcf
        rw [Bool.and_eq_true] at hcf
        have hneq := hcf.1
        have hb : ((if j.val = (i.val + r.val) % q then false else true) = true) := hcf.1
        rw [if_pos hsum_eq_shift] at hb
        exact Bool.false_ne_true hb
      · rw [if_neg hlt] at hcf
        by_cases hqeq : r.val + s.val = q
        · rw [if_pos hqeq] at hcf
          have hb : ((if j.val = (i.val + r.val) % q then false else true) = true) := hcf
          rw [if_pos hsum_eq_shift] at hb
          exact Bool.false_ne_true hb
        · exact absurd (lt_of_le_of_ne hsum_val hqeq) hlt
  · -- reverse product zero
    rw [mul_eq, mul_p]
    rw [if_neg]
    rintro ⟨hj, hle⟩
    have hcf := hc
    rw [mem_freeSet_iff] at hcf
    unfold isFreeB at hcf
    dsimp only at hcf
    set i := c.1
    set r := c.2.1
    set j := c.2.2.1
    set s := c.2.2.2
    have hsum_val : r.val + s.val ≤ q := by linarith
    have hsum_eq_shift : i.val = (j.val + s.val) % q := by
      rw [show i = shift j s.val from hj]
      rfl
    by_cases h0 : r.val + s.val = 0
    · rw [if_pos h0] at hcf
      have hs0 : s.val = 0 := by linarith
      have hival : i.val = j.val := by
        rw [hsum_eq_shift, hs0, Nat.add_zero, Nat.mod_eq_of_lt j.isLt]
      have hij : i = j := Fin.ext hival
      by_cases heq : i = j
      · rw [if_pos heq] at hcf
        exact Bool.false_ne_true hcf
      · exact heq hij
    · rw [if_neg h0] at hcf
      by_cases hlt : r.val + s.val < q
      · rw [if_pos hlt] at hcf
        rw [Bool.and_eq_true] at hcf
        have hb : ((if i.val = (j.val + s.val) % q then false else true) = true) := hcf.2
        rw [if_pos hsum_eq_shift] at hb
        exact Bool.false_ne_true hb
      · rw [if_neg hlt] at hcf
        by_cases hqeq : r.val + s.val = q
        · rw [if_pos hqeq] at hcf
          -- reverse condition implies forward shift condition
          have hshift : j.val = (i.val + r.val) % q := by
            have hnext : i = shift j s.val := by
              apply Fin.ext
              exact hsum_eq_shift
            have hshiftj : shift i r.val = j := by
              rw [hnext, shift_add]
              rw [show s.val + r.val = q by linarith, shift_q]
            rw [← hshiftj]
            rfl
          have hb : ((if j.val = (i.val + r.val) % q then false else true) = true) := hcf
          rw [if_pos hshift] at hb
          exact Bool.false_ne_true hb
        · exact absurd (lt_of_le_of_ne hsum_val hqeq) hlt

lemma finrank_free_span :
    Module.finrank F (Submodule.span F
      (coordTensor (F := F) (q := q) '' ((freeSet q : Finset (Coord q)) : Set (Coord q)))) =
        (freeSet q).card := by
  classical
  apply finrank_span_finset_eq_card
  · intro c hc
    rw [coordCoeff_coordTensor]
    have h1 : c.1 = c.1 ∧ c.2.1.val = c.2.1.val := ⟨rfl, rfl⟩
    have h2 : c.2.2.1 = c.2.2.1 ∧ c.2.2.2.val = c.2.2.2.val := ⟨rfl, rfl⟩
    rw [if_pos h1, if_pos h2]
    ring
  · intro c hc c' hc' hne
    exact coordTensor_eq_zero_of_free_bound hc hne


/-! ## Unpacking the Boolean free predicate -/

lemma ite_false_true_eq_true_iff (P : Prop) [Decidable P] :
    ((if P then false else true) : Bool) = true ↔ ¬ P := by
  by_cases h : P
  · rw [if_pos h]
    simp only [Bool.false_eq_true]
    exact ⟨False.elim, fun hn => absurd h hn⟩
  · rw [if_neg h]
    exact ⟨fun _ => h, fun _ => rfl⟩

lemma isFreeB_eq_true_iff (c : Coord q) :
    isFreeB q c = true ↔
      let i := c.1
      let r := c.2.1
      let j := c.2.2.1
      let s := c.2.2.2
      let t := r.val + s.val
      (t = 0 ∧ i ≠ j) ∨
        (0 < t ∧ t < q ∧ j.val ≠ (i.val + r.val) % q ∧
          i.val ≠ (j.val + s.val) % q) ∨
        (t = q ∧ j.val ≠ (i.val + r.val) % q) ∨
        (q < t) := by
  classical
  unfold isFreeB
  dsimp only
  by_cases h0 : c.2.1.val + c.2.2.2.val = 0
  · rw [if_pos h0, ite_false_true_eq_true_iff]
    constructor
    · intro hne; exact Or.inl ⟨h0, by simpa [eq_comm] using hne⟩
    · intro h; rcases h with ⟨-, hne⟩ | h | h | h
      · simpa [eq_comm] using hne
      · have := h.1; exact absurd h0 (Nat.ne_of_gt this)
      · have : q = 0 := h.1.symm.trans h0
        exact absurd this (NeZero.ne q)
      · have : q < 0 := by rw [← h0]; exact h
        exact absurd this (Nat.not_lt_zero q)
  · rw [if_neg h0]
    by_cases hlt : c.2.1.val + c.2.2.2.val < q
    · rw [if_pos hlt, Bool.and_eq_true, ite_false_true_eq_true_iff,
        ite_false_true_eq_true_iff]
      constructor
      · rintro ⟨h1, h2⟩
        exact Or.inr (Or.inl ⟨Nat.pos_of_ne_zero h0, hlt,
          by simpa [eq_comm] using h1, by simpa [eq_comm] using h2⟩)
      · intro h
        rcases h with ⟨hzero, -⟩ | ⟨-, -, h1, h2⟩ | h | h
        · exact absurd hzero h0
        · exact ⟨by simpa [eq_comm] using h1, by simpa [eq_comm] using h2⟩
        · linarith
        · linarith
    · rw [if_neg hlt]
      by_cases hqeq : c.2.1.val + c.2.2.2.val = q
      · rw [if_pos hqeq, ite_false_true_eq_true_iff]
        constructor
        · intro hne
          exact Or.inr (Or.inr (Or.inl ⟨hqeq, by simpa [eq_comm] using hne⟩))
        · intro h
          rcases h with h | h | h | h
          · exact absurd h.1 h0
          · linarith
          · simpa [eq_comm] using h.2
          · linarith
      · rw [if_neg hqeq]
        constructor
        · intro _
          have hle : q ≤ c.2.1.val + c.2.2.2.val := Nat.le_of_not_lt hlt
          have hlt' : q < c.2.1.val + c.2.2.2.val :=
            lt_of_le_of_ne hle (fun h => hqeq h.symm)
          exact Or.inr (Or.inr (Or.inr hlt'))
        · intro _; rfl


/-! ## Binomial relations in degrees `0 < t < q` -/

/-- Length `t - r` as an element of `Fin (q+1)`. -/
def subDeg (t r : Fin (q+1)) : Fin (q+1) :=
  ⟨t.val - r.val, lt_of_le_of_lt (Nat.sub_le t.val r.val) t.isLt⟩

@[simp] lemma subDeg_val (t r : Fin (q+1)) : (subDeg t r).val = t.val - r.val := rfl

lemma subDeg_eq_zero {t r : Fin (q+1)} (h : t.val ≤ r.val) :
    subDeg t r = zeroDeg := by
  apply Fin.ext
  simp only [subDeg_val, zeroDeg]
  exact Nat.sub_eq_zero_of_le h

lemma p_zero_mul_p {i : Fin q} {t : ℕ} (ht : t ≤ q) :
    (p i 0 : Bq F q) * p i t = p i t := by
  rw [p_mul_p_of (by rw [shift_zero]) (by rw [Nat.zero_add]; exact ht)]
  rw [Nat.zero_add]

lemma p_mul_p_zero_of {i j : Fin q} {r s : ℕ}
    (h : j ≠ shift i r ∨ q < r + s) :
    (p i r : Bq F q) * p j s = 0 := by
  rw [mul_eq, mul_p, if_neg]
  intro hc
  rcases h with hne | hgt
  · exact hne hc.1
  · exact (not_lt_of_ge hc.2) hgt

/-- The `A`-relation zero pair `(p_{a,r}+p_{a,0}, p_{a+r,t-r}-p_{a,t})`. -/
lemma binom_zeroPair_A (a : Fin q) (t r : Fin (q+1))
    (hr1 : 1 ≤ r.val) (hrt : r.val ≤ t.val) (htq : t.val < q) :
    let b : Fin q := shift a r.val
    let s : Fin (q+1) := subDeg t r
    ((p a r.val + p a 0 : Bq F q) * (p b s.val - p a t.val) = 0) ∧
    ((p b s.val - p a t.val : Bq F q) * (p a r.val + p a 0) = 0) := by
  intro b s
  have hrt' : r.val + s.val = t.val := by
    simp only [s, subDeg_val]
    exact Nat.add_sub_cancel' hrt
  have hrq : r.val < q := lt_of_le_of_lt hrt htq
  have hb_ne : b ≠ a := by
    have := shift_ne_self_of_pos_lt a (by linarith : 0 < r.val) hrq
    intro h; exact this h
  have ht0 : 0 < t.val := lt_of_lt_of_le (by linarith : 0 < r.val) hrt
  have hshift_b : shift b s.val = shift a t.val := by
    simp only [b, s, subDeg_val]
    rw [shift_add, Nat.add_sub_cancel' hrt]
  have hta : shift a t.val ≠ a := shift_ne_self_of_pos_lt a ht0 htq
  constructor
  · rw [add_mul, mul_sub, mul_sub, sub_add_eq_add_sub]
    have h1 : (p a r.val : Bq F q) * p b s.val = p a t.val := by
      rw [p_mul_p_of (by rfl) (by rw [hrt']; exact le_of_lt htq)]
      rw [hrt']
    have h2 : (p a r.val : Bq F q) * p a t.val = 0 := by
      exact p_mul_zero_of_shift_ne a r.val t.val
        (shift_ne_self_of_pos_lt a (by linarith : 0 < r.val) hrq)
    have h3 : (p a 0 : Bq F q) * p b s.val = 0 := by
      apply p_mul_p_zero_of
      left
      simp only [shift_zero]
      exact hb_ne
    have h4 : (p a 0 : Bq F q) * p a t.val = p a t.val := p_zero_mul_p (le_of_lt htq)
    rw [h1, h2, h3, h4]
    abel
  · rw [sub_mul, mul_add, mul_add]
    have h1 : (p b s.val : Bq F q) * p a r.val = 0 := by
      apply p_mul_p_zero_of
      left
      intro h
      have : shift a t.val = a := by rw [← hshift_b]; exact h.symm
      exact hta this
    have h2 : (p b s.val : Bq F q) * p a 0 = 0 := by
      apply p_mul_p_zero_of
      left
      intro h
      have : shift a t.val = a := by rw [← hshift_b]; exact h.symm
      exact hta this
    have h3 : (p a t.val : Bq F q) * p a r.val = 0 := by
      apply p_mul_p_zero_of
      left
      exact fun h => hta h.symm
    have h4 : (p a t.val : Bq F q) * p a 0 = 0 := by
      apply p_mul_p_zero_of
      left
      exact fun h => hta h.symm
    rw [h1, h2, h3, h4]
    abel


lemma ite_true_true_eq_true_iff (P : Prop) [Decidable P] :
    ((if P then true else false) : Bool) = true ↔ P := by
  by_cases h : P
  · rw [if_pos h]
    exact ⟨fun _ => h, fun _ => rfl⟩
  · rw [if_neg h]
    exact ⟨fun ht => absurd ht Bool.false_ne_true, fun hp => absurd hp h⟩

lemma coord_ext_val {c : Coord q} {i r j s}
    (h1 : c.1 = i) (h2 : c.2.1.val = r.val)
    (h3 : c.2.2.1 = j) (h4 : c.2.2.2.val = s.val) :
    c = (i, r, j, s) := by
  rcases c with ⟨i', r', j', s'⟩
  simp only at h1 h2 h3 h4
  subst h1
  subst h3
  ext
  · rfl
  · exact h2
  · rfl
  · exact h4

lemma coordCoeff_single_coord (c' : Coord q) (i : Fin q) (r : Fin (q+1))
    (j : Fin q) (s : Fin (q+1)) :
    coordCoeff (F := F) (q := q) c' (p i r.val ⊗ₜ[F] p j s.val) =
      if c' = (i, r, j, s) then 1 else 0 := by
  rw [coordCoeff_tmul, coeff_p, coeff_p]
  by_cases heq : c' = (i, r, j, s)
  · subst heq
    rw [if_pos rfl]
    rw [if_pos (by exact ⟨rfl, rfl⟩)]
    rw [if_pos (by exact ⟨rfl, rfl⟩)]
    ring
  · rw [if_neg heq]
    by_cases h1 : c'.1 = i ∧ c'.2.1.val = r.val
    · have h2 : ¬ (c'.2.2.1 = j ∧ c'.2.2.2.val = s.val) := by
        intro h2
        apply heq
        exact coord_ext_val h1.1 h1.2 h2.1 h2.2
      rw [if_pos h1, if_neg h2, mul_zero]
    · rw [if_neg h1, zero_mul]


/-! ## The binomial families in degrees `0 < t < q` -/

/-- Index type for the `A`- and `B`-relation binomials. -/
abbrev BinCoord (q : ℕ) := Fin q × Fin (q+1) × Fin (q+1) × Bool

/-- Computable membership predicate for binomial indices. -/
def isBinomB (q : ℕ) (c : BinCoord q) : Bool :=
  let t := c.2.1
  let r := c.2.2.1
  (if 1 ≤ r.val then true else false) &&
    ((if r.val ≤ t.val then true else false) &&
      (if t.val < q then true else false))

/-- The set of binomial indices. -/
def binomSet (q : ℕ) : Finset (BinCoord q) :=
  Finset.univ.filter (fun c => isBinomB q c)

@[simp] lemma mem_binomSet_iff (c : BinCoord q) :
    c ∈ binomSet q ↔
      1 ≤ c.2.2.1.val ∧ c.2.2.1.val ≤ c.2.1.val ∧ c.2.1.val < q := by
  simp only [binomSet, Finset.mem_filter, Finset.mem_univ, true_and]
  unfold isBinomB
  rw [Bool.and_eq_true, Bool.and_eq_true, ite_true_true_eq_true_iff,
    ite_true_true_eq_true_iff, ite_true_true_eq_true_iff]

/-- The binomial tensor attached to an index. -/
noncomputable def binomTensor (c : BinCoord q) : Bq F q ⊗[F] Bq F q :=
  let a := c.1
  let t := c.2.1
  let r := c.2.2.1
  let s := subDeg t r
  if c.2.2.2 then
    p (shift a r.val) s.val ⊗ₜ[F] p a r.val - p a t.val ⊗ₜ[F] p a 0
  else
    p a r.val ⊗ₜ[F] p (shift a r.val) s.val - p a 0 ⊗ₜ[F] p a t.val

/-- The pivot coordinate of a binomial index. -/
def binomPivot (c : BinCoord q) : Coord q :=
  let a := c.1
  let t := c.2.1
  let r := c.2.2.1
  let s := subDeg t r
  if c.2.2.2 then (shift a r.val, s, a, r) else (a, r, shift a r.val, s)

/-- The reference coordinate of a binomial index. -/
def binomRef (c : BinCoord q) : Coord q :=
  let a := c.1
  let t := c.2.1
  if c.2.2.2 then (a, t, a, zeroDeg) else (a, zeroDeg, a, t)

lemma coordCoeff_single_coord_zeroRight (c' : Coord q) (i : Fin q) (r : Fin (q+1))
    (j : Fin q) :
    coordCoeff (F := F) (q := q) c' (p i r.val ⊗ₜ[F] p j 0) =
      if c' = (i, r, j, zeroDeg) then 1 else 0 := by
  simpa only [zeroDeg] using coordCoeff_single_coord (F := F) (q := q) c' i r j zeroDeg

lemma coordCoeff_single_coord_zeroLeft (c' : Coord q) (i : Fin q)
    (j : Fin q) (s : Fin (q+1)) :
    coordCoeff (F := F) (q := q) c' (p i 0 ⊗ₜ[F] p j s.val) =
      if c' = (i, zeroDeg, j, s) then 1 else 0 := by
  simpa only [zeroDeg] using coordCoeff_single_coord (F := F) (q := q) c' i zeroDeg j s

lemma binomTensor_coeff (c : BinCoord q) (c' : Coord q) :
    coordCoeff (F := F) (q := q) c' (binomTensor (F := F) (q := q) c) =
      (if c' = binomPivot c then (1 : F) else 0) -
        (if c' = binomRef c then (1 : F) else 0) := by
  cases hside : c.2.2.2 with
  | true =>
      simp only [binomTensor, binomPivot, binomRef, hside, if_true]
      rw [map_sub, coordCoeff_single_coord, coordCoeff_single_coord_zeroRight]
  | false =>
      simp only [binomTensor, binomPivot, binomRef, hside, Bool.false_eq_true, if_false]
      rw [map_sub, coordCoeff_single_coord_zeroLeft, coordCoeff_single_coord]


/-! ## The degree-`q` `C`/`S` zero pairs -/

/-- The first vector `x_{r,b}` of the degree-`q` zero pair. -/
noncomputable def xC (r b : Fin q) : Bq F q :=
  -((p (0 : Fin q) 0 : Bq F q) + p 0 r.val + p b (q - b.val) +
    p b (q - b.val + r.val))

/-- The second vector `y_{r,b}` of the degree-`q` zero pair. -/
noncomputable def yC (r b : Fin q) : Bq F q :=
  (p (0 : Fin q) b.val : Bq F q) - p 0 q - p r (b.val - r.val) +
    p r (q - r.val)

lemma shift_zero_start (r : Fin q) : shift (0 : Fin q) r.val = r := by
  ext
  simp only [shift_val, Fin.val_zero, zero_add]
  exact Nat.mod_eq_of_lt r.isLt

lemma fin_ne_zero_of_val_pos {i : Fin q} (hi : 0 < i.val) : i ≠ (0 : Fin q) := by
  intro h
  have hv := congrArg Fin.val h
  simp only [Fin.val_zero] at hv
  linarith

lemma shift_b_qsub_add (r b : Fin q) (hrb : r.val ≤ b.val) :
    shift b (q - b.val + r.val) = r := by
  rw [shift_eq_iff]
  have hsum : b.val + (q - b.val + r.val) = q + r.val := by
    rw [← Nat.add_assoc, Nat.add_comm b.val (q - b.val),
      Nat.sub_add_cancel (le_of_lt b.isLt)]
  rw [hsum]
  simpa only [Nat.one_mul] using
    Nat.mul_add_mod_of_lt (a := 1) (b := q) (c := r.val) r.isLt

lemma shift_r_sub_eq_b (r b : Fin q) (hrb : r.val ≤ b.val) :
    shift r (b.val - r.val) = b := by
  rw [shift_eq_iff]
  rw [Nat.add_sub_cancel' hrb, Nat.mod_eq_of_lt b.isLt]

lemma add_qsub_add_sub (r b : Fin q) (hrb : r.val ≤ b.val) (hbq : b.val < q) :
    (q - b.val + r.val) + (b.val - r.val) = q := by
  calc
    (q - b.val + r.val) + (b.val - r.val)
        = (q - b.val) + (r.val + (b.val - r.val)) := by rw [Nat.add_assoc]
    _ = (q - b.val) + b.val := by rw [Nat.add_sub_cancel' hrb]
    _ = q := Nat.sub_add_cancel (le_of_lt hbq)

lemma sub_add_sub_eq_sub (r b : Fin q) (hrb : r.val ≤ b.val) (hbq : b.val < q) :
    (b.val - r.val) + (q - b.val) = q - r.val := by
  rw [Nat.add_comm, Nat.sub_add_sub_cancel (le_of_lt hbq) hrb]

lemma xC_mul_yC (r b : Fin q) (hr1 : 1 ≤ r.val) (hrb : r.val ≤ b.val) :
    xC (F := F) r b * yC (F := F) r b = 0 := by
  have hbq : b.val < q := b.isLt
  have hrq : r.val < q := lt_of_le_of_lt hrb hbq
  have hrpos : 0 < r.val := by linarith
  have hbpos : 0 < b.val := lt_of_lt_of_le hrpos hrb
  have hshift0r : shift (0 : Fin q) r.val ≠ (0 : Fin q) :=
    shift_ne_self_of_pos_lt (0 : Fin q) hrpos hrq
  have hshift_bqsub : shift b (q - b.val) = 0 := by
    rw [shift_eq_iff]
    have hsum : b.val + (q - b.val) = q := Nat.add_sub_cancel' (le_of_lt hbq)
    rw [hsum]
    simpa only [Fin.val_zero] using Nat.mod_self q
  have hAE : (p (0 : Fin q) 0 : Bq F q) * p 0 b.val = p 0 b.val := by
    rw [p_mul_p_of (by rw [shift_zero]) (by rw [Nat.zero_add]; exact le_of_lt hbq)]
    rw [Nat.zero_add]
  have hAF : (p (0 : Fin q) 0 : Bq F q) * p 0 q = p 0 q := by
    rw [p_mul_p_of (by rw [shift_zero]) (by rw [Nat.zero_add])]
    rw [Nat.zero_add]
  have hAG : (p (0 : Fin q) 0 : Bq F q) * p r (b.val - r.val) = 0 := by
    apply p_mul_p_zero_of
    left
    rw [shift_zero]
    exact fin_ne_zero_of_val_pos hrpos
  have hAH : (p (0 : Fin q) 0 : Bq F q) * p r (q - r.val) = 0 := by
    apply p_mul_p_zero_of
    left
    rw [shift_zero]
    exact fin_ne_zero_of_val_pos hrpos
  have hBE : (p (0 : Fin q) r.val : Bq F q) * p 0 b.val = 0 := by
    apply p_mul_p_zero_of
    left
    exact fun h => hshift0r h.symm
  have hBF : (p (0 : Fin q) r.val : Bq F q) * p 0 q = 0 := by
    apply p_mul_p_zero_of
    left
    exact fun h => hshift0r h.symm
  have hBG : (p (0 : Fin q) r.val : Bq F q) * p r (b.val - r.val) = p 0 b.val := by
    rw [p_mul_p_of (by rw [shift_zero_start r])
      (by rw [Nat.add_sub_cancel' hrb]; exact le_of_lt hbq)]
    rw [Nat.add_sub_cancel' hrb]
  have hBH : (p (0 : Fin q) r.val : Bq F q) * p r (q - r.val) = p 0 q := by
    rw [p_mul_p_of (by rw [shift_zero_start r])
      (by rw [Nat.add_sub_cancel' (le_of_lt hrq)])]
    rw [Nat.add_sub_cancel' (le_of_lt hrq)]
  have hCE : (p b (q - b.val) : Bq F q) * p 0 b.val = p b q := by
    rw [p_mul_p_of (by rw [hshift_bqsub])
      (by rw [Nat.sub_add_cancel (le_of_lt hbq)])]
    rw [Nat.sub_add_cancel (le_of_lt hbq)]
  have hCF : (p b (q - b.val) : Bq F q) * p 0 q = 0 := by
    apply p_mul_p_zero_of
    right
    have hpos : 0 < q - b.val := Nat.sub_pos_of_lt hbq
    linarith
  have hCG : (p b (q - b.val) : Bq F q) * p r (b.val - r.val) = 0 := by
    apply p_mul_p_zero_of
    left
    rw [hshift_bqsub]
    exact fin_ne_zero_of_val_pos hrpos
  have hCH : (p b (q - b.val) : Bq F q) * p r (q - r.val) = 0 := by
    apply p_mul_p_zero_of
    left
    rw [hshift_bqsub]
    exact fin_ne_zero_of_val_pos hrpos
  have hDE : (p b (q - b.val + r.val) : Bq F q) * p 0 b.val = 0 := by
    apply p_mul_p_zero_of
    left
    rw [shift_b_qsub_add r b hrb]
    exact fun h => fin_ne_zero_of_val_pos hrpos h.symm
  have hDF : (p b (q - b.val + r.val) : Bq F q) * p 0 q = 0 := by
    apply p_mul_p_zero_of
    left
    rw [shift_b_qsub_add r b hrb]
    exact fun h => fin_ne_zero_of_val_pos hrpos h.symm
  have hDG : (p b (q - b.val + r.val) : Bq F q) * p r (b.val - r.val) = p b q := by
    rw [p_mul_p_of (by rw [shift_b_qsub_add r b hrb])
      (by rw [add_qsub_add_sub r b hrb hbq])]
    rw [add_qsub_add_sub r b hrb hbq]
  have hDH : (p b (q - b.val + r.val) : Bq F q) * p r (q - r.val) = 0 := by
    apply p_mul_p_zero_of
    right
    have hlen : (q - b.val + r.val) + (q - r.val) = (q - b.val) + q := by
      rw [Nat.add_assoc, Nat.add_sub_cancel' (le_of_lt hrq)]
    rw [hlen]
    have hpos : 0 < q - b.val := Nat.sub_pos_of_lt hbq
    linarith
  have hprod :
      ((p (0 : Fin q) 0 : Bq F q) + p 0 r.val + p b (q - b.val) +
        p b (q - b.val + r.val)) *
      ((p (0 : Fin q) b.val : Bq F q) - p 0 q - p r (b.val - r.val) +
        p r (q - r.val)) = 0 := by
    simp only [add_mul, mul_add, mul_sub, sub_mul]
    simp only [hAE, hAF, hAG, hAH, hBE, hBF, hBG, hBH, hCE, hCF, hCG, hCH,
      hDE, hDF, hDG, hDH]
    abel
  rw [xC, yC, neg_mul]
  exact neg_eq_zero.mpr hprod

lemma yC_mul_xC (r b : Fin q) (hr1 : 1 ≤ r.val) (hrb : r.val ≤ b.val) :
    yC (F := F) r b * xC (F := F) r b = 0 := by
  have hbq : b.val < q := b.isLt
  have hrq : r.val < q := lt_of_le_of_lt hrb hbq
  have hrpos : 0 < r.val := by linarith
  have hbpos : 0 < b.val := lt_of_lt_of_le hrpos hrb
  have hshift0b : shift (0 : Fin q) b.val ≠ (0 : Fin q) :=
    shift_ne_self_of_pos_lt (0 : Fin q) hbpos hbq
  have hshift_rqsub : shift r (q - r.val) = 0 := by
    rw [shift_eq_iff]
    have hsum : r.val + (q - r.val) = q := Nat.add_sub_cancel' (le_of_lt hrq)
    rw [hsum]
    simpa only [Fin.val_zero] using Nat.mod_self q
  have hEA : (p (0 : Fin q) b.val : Bq F q) * p 0 0 = 0 := by
    apply p_mul_p_zero_of
    left
    exact fun h => hshift0b h.symm
  have hEB : (p (0 : Fin q) b.val : Bq F q) * p 0 r.val = 0 := by
    apply p_mul_p_zero_of
    left
    exact fun h => hshift0b h.symm
  have hEC : (p (0 : Fin q) b.val : Bq F q) * p b (q - b.val) = p 0 q := by
    rw [p_mul_p_of (by rw [shift_zero_start b])
      (by rw [Nat.add_sub_cancel' (le_of_lt hbq)])]
    rw [Nat.add_sub_cancel' (le_of_lt hbq)]
  have hED : (p (0 : Fin q) b.val : Bq F q) * p b (q - b.val + r.val) = 0 := by
    apply p_mul_p_zero_of
    right
    have hlen : b.val + (q - b.val + r.val) = q + r.val := by
      rw [← Nat.add_assoc, Nat.add_comm b.val (q - b.val),
        Nat.sub_add_cancel (le_of_lt hbq)]
    rw [hlen]
    linarith
  have hFA : (p (0 : Fin q) q : Bq F q) * p 0 0 = p 0 q := by
    rw [p_mul_p_of (by rw [shift_q]) (by rw [Nat.add_zero])]
    rw [Nat.add_zero]
  have hFB : (p (0 : Fin q) q : Bq F q) * p 0 r.val = 0 := by
    apply p_mul_p_zero_of
    right
    linarith
  have hFC : (p (0 : Fin q) q : Bq F q) * p b (q - b.val) = 0 := by
    apply p_mul_p_zero_of
    left
    rw [shift_q]
    exact fin_ne_zero_of_val_pos hbpos
  have hFD : (p (0 : Fin q) q : Bq F q) * p b (q - b.val + r.val) = 0 := by
    apply p_mul_p_zero_of
    left
    rw [shift_q]
    exact fin_ne_zero_of_val_pos hbpos
  have hGA : (p r (b.val - r.val) : Bq F q) * p 0 0 = 0 := by
    apply p_mul_p_zero_of
    left
    rw [shift_r_sub_eq_b r b hrb]
    exact fun h => fin_ne_zero_of_val_pos hbpos h.symm
  have hGB : (p r (b.val - r.val) : Bq F q) * p 0 r.val = 0 := by
    apply p_mul_p_zero_of
    left
    rw [shift_r_sub_eq_b r b hrb]
    exact fun h => fin_ne_zero_of_val_pos hbpos h.symm
  have hGC : (p r (b.val - r.val) : Bq F q) * p b (q - b.val) = p r (q - r.val) := by
    have hlen := sub_add_sub_eq_sub r b hrb hbq
    rw [p_mul_p_of (by rw [shift_r_sub_eq_b r b hrb])
      (by rw [hlen]; exact Nat.sub_le q r.val)]
    rw [hlen]
  have hGD : (p r (b.val - r.val) : Bq F q) * p b (q - b.val + r.val) = p r q := by
    have hlen0 := sub_add_sub_eq_sub r b hrb hbq
    have hlen : (b.val - r.val) + (q - b.val + r.val) = q := by
      rw [← Nat.add_assoc, hlen0, Nat.sub_add_cancel (le_of_lt hrq)]
    rw [p_mul_p_of (by rw [shift_r_sub_eq_b r b hrb]) (by rw [hlen])]
    rw [hlen]
  have hHA : (p r (q - r.val) : Bq F q) * p 0 0 = p r (q - r.val) := by
    rw [p_mul_p_of (by rw [hshift_rqsub]) (by rw [Nat.add_zero]; exact Nat.sub_le q r.val)]
    rw [Nat.add_zero]
  have hHB : (p r (q - r.val) : Bq F q) * p 0 r.val = p r q := by
    rw [p_mul_p_of (by rw [hshift_rqsub])
      (by rw [Nat.sub_add_cancel (le_of_lt hrq)])]
    rw [Nat.sub_add_cancel (le_of_lt hrq)]
  have hHC : (p r (q - r.val) : Bq F q) * p b (q - b.val) = 0 := by
    apply p_mul_p_zero_of
    left
    rw [hshift_rqsub]
    exact fin_ne_zero_of_val_pos hbpos
  have hHD : (p r (q - r.val) : Bq F q) * p b (q - b.val + r.val) = 0 := by
    apply p_mul_p_zero_of
    left
    rw [hshift_rqsub]
    exact fin_ne_zero_of_val_pos hbpos
  have hprod :
      ((p (0 : Fin q) b.val : Bq F q) - p 0 q - p r (b.val - r.val) +
        p r (q - r.val)) *
      ((p (0 : Fin q) 0 : Bq F q) + p 0 r.val + p b (q - b.val) +
        p b (q - b.val + r.val)) = 0 := by
    simp only [add_mul, mul_add, mul_sub, sub_mul]
    simp only [hEA, hEB, hEC, hED, hFA, hFB, hFC, hFD, hGA, hGB, hGC, hGD,
      hHA, hHB, hHC, hHD]
    abel
  rw [yC, xC, mul_neg]
  exact neg_eq_zero.mpr hprod


/-! ## Membership and pivot structure of the binomial family -/

lemma subDeg_add_val (t r : Fin (q+1)) (h : r.val ≤ t.val) :
    r.val + (subDeg t r).val = t.val := by
  simp only [subDeg_val]
  exact Nat.add_sub_cancel' h

lemma isFreeB_self (a : Fin q) {r s : Fin (q+1)}
    (hr0 : 0 < r.val) (hrq : r.val < q)
    (hs0 : 0 < s.val) (hsq : s.val < q) :
    isFreeB q (a, r, a, s) = true := by
  rw [isFreeB_eq_true_iff]
  dsimp only
  have hshr : a.val ≠ (a.val + r.val) % q := by
    intro h
    have heq : shift a r.val = a := Fin.ext (by rw [shift_val]; exact h.symm)
    exact shift_ne_self_of_pos_lt a hr0 hrq heq
  have hshs : a.val ≠ (a.val + s.val) % q := by
    intro h
    have heq : shift a s.val = a := Fin.ext (by rw [shift_val]; exact h.symm)
    exact shift_ne_self_of_pos_lt a hs0 hsq heq
  by_cases hlt : r.val + s.val < q
  · refine Or.inr (Or.inl ⟨by linarith, hlt, hshr, hshs⟩)
  · by_cases heq : r.val + s.val = q
    · exact Or.inr (Or.inr (Or.inl ⟨heq, hshr⟩))
    · refine Or.inr (Or.inr (Or.inr ?_))
      have hle : q ≤ r.val + s.val := Nat.le_of_not_lt hlt
      exact lt_of_le_of_ne hle (fun h => heq h.symm)

lemma isFreeB_zero_right (a : Fin q) (r : Fin (q+1)) (s : Fin (q+1))
    (hr0 : 0 < r.val) (hrq : r.val < q) (hsum : r.val + s.val < q) :
    isFreeB q (a, zeroDeg, shift a r.val, s) = true := by
  rw [isFreeB_eq_true_iff]
  dsimp only
  have hshr : shift a r.val ≠ a := shift_ne_self_of_pos_lt a hr0 hrq
  have hsumpos : 0 < r.val + s.val := by linarith
  have hne_tot : shift a (r.val + s.val) ≠ a :=
    shift_ne_self_of_pos_lt a hsumpos hsum
  have hslt : s.val < q := by linarith
  have hshiftval : ((shift a r.val).val + s.val) % q =
      (shift a (r.val + s.val)).val := by
    rw [← shift_val (shift a r.val) s.val, shift_add]
  have hfirst : (shift a r.val).val ≠ (a.val + (zeroDeg : Fin (q+1)).val) % q := by
    simp only [zeroDeg, Fin.val_mk, Nat.add_zero, Nat.mod_eq_of_lt a.isLt]
    exact fun h => hshr (Fin.ext h)
  have hsecond : a.val ≠ ((shift a r.val).val + s.val) % q := by
    intro h
    have h2 : (shift a (r.val + s.val)).val = a.val := by
      rw [← hshiftval]
      exact h.symm
    exact hne_tot (Fin.ext h2)
  by_cases hs0 : s.val = 0
  · refine Or.inl ⟨?_, ?_⟩
    · simp only [zeroDeg, Fin.val_mk, hs0, Nat.zero_add]
    · exact fun h => hshr h.symm
  · have hsvalpos : 0 < s.val := Nat.pos_of_ne_zero hs0
    exact Or.inr (Or.inl ⟨by simpa only [zeroDeg, Fin.val_mk, Nat.zero_add] using hsvalpos,
      by simpa only [zeroDeg, Fin.val_mk, Nat.zero_add] using hslt, hfirst, hsecond⟩)

lemma isFreeB_zero_left (a : Fin q) (r : Fin (q+1)) (s : Fin (q+1))
    (hr0 : 0 < r.val) (hrq : r.val < q) (hsum : r.val + s.val < q) :
    isFreeB q (shift a r.val, s, a, zeroDeg) = true := by
  rw [isFreeB_eq_true_iff]
  dsimp only
  have hshr : shift a r.val ≠ a := shift_ne_self_of_pos_lt a hr0 hrq
  have hsumpos : 0 < r.val + s.val := by linarith
  have hne_tot : shift a (r.val + s.val) ≠ a :=
    shift_ne_self_of_pos_lt a hsumpos hsum
  have hslt : s.val < q := by linarith
  have hshiftval : ((shift a r.val).val + s.val) % q =
      (shift a (r.val + s.val)).val := by
    rw [← shift_val (shift a r.val) s.val, shift_add]
  have hfirst : a.val ≠ ((shift a r.val).val + s.val) % q := by
    intro h
    have h2 : (shift a (r.val + s.val)).val = a.val := by
      rw [← hshiftval]
      exact h.symm
    exact hne_tot (Fin.ext h2)
  have hsecond : (shift a r.val).val ≠ (a.val + (zeroDeg : Fin (q+1)).val) % q := by
    simp only [zeroDeg, Fin.val_mk, Nat.add_zero, Nat.mod_eq_of_lt a.isLt]
    exact fun h => hshr (Fin.ext h)
  by_cases hs0 : s.val = 0
  · refine Or.inl ⟨?_, ?_⟩
    · simp only [zeroDeg, Fin.val_mk, hs0, Nat.add_zero]
    · exact hshr
  · have hsvalpos : 0 < s.val := Nat.pos_of_ne_zero hs0
    exact Or.inr (Or.inl ⟨by simpa only [zeroDeg, Fin.val_mk, Nat.add_zero] using hsvalpos,
      by simpa only [zeroDeg, Fin.val_mk, Nat.add_zero] using hslt, hfirst, hsecond⟩)

lemma coordTensor_mem_W0_of_isFree {c : Coord q} (hc : isFreeB q c = true) :
    coordTensor (F := F) (q := q) c ∈ Zpd.Z2TwoSided (K := F) (A := Bq F q) :=
  freeTensor_mem_W0 (by rwa [mem_freeSet_iff])

lemma binomTensor_mem_W0 {c : BinCoord q} (hc : c ∈ binomSet q) :
    binomTensor (F := F) (q := q) c ∈ Zpd.Z2TwoSided (K := F) (A := Bq F q) := by
  rw [mem_binomSet_iff] at hc
  rcases hc with ⟨hr1, hrt, htq⟩
  rcases c with ⟨a, t, r, side⟩
  have hr0 : 0 < r.val := by linarith
  have hrq : r.val < q := lt_of_le_of_lt hrt htq
  have ht0 : 0 < t.val := lt_of_lt_of_le hr0 hrt
  have hsval : (subDeg t r).val = t.val - r.val := subDeg_val t r
  have hsq : (subDeg t r).val < q := by
    rw [hsval]
    exact lt_of_le_of_lt (Nat.sub_le t.val r.val) htq
  have hsum : r.val + (subDeg t r).val = t.val := subDeg_add_val t r hrt
  have hsumlt : r.val + (subDeg t r).val < q := by rw [hsum]; exact htq
  have hzero := binom_zeroPair_A (F := F) (q := q) a t r hr1 hrt htq
  dsimp only at hzero
  cases side with
  | false =>
      let x : Bq F q := p a r.val + p a (0 : ℕ)
      let y : Bq F q := p (shift a r.val) (subDeg t r).val - p a t.val
      have hzero_xy : x * y = 0 ∧ y * x = 0 := hzero
      have hdecomp : binomTensor (F := F) (q := q) (a, t, r, false) =
          x ⊗ₜ[F] y + coordTensor (F := F) (q := q) (a, r, a, t) -
            coordTensor (F := F) (q := q) (a, zeroDeg, shift a r.val, subDeg t r) := by
        have hxy : x ⊗ₜ[F] y =
            p a r.val ⊗ₜ[F] p (shift a r.val) (subDeg t r).val -
              p a r.val ⊗ₜ[F] p a t.val +
              p a 0 ⊗ₜ[F] p (shift a r.val) (subDeg t r).val -
              p a 0 ⊗ₜ[F] p a t.val := by
          dsimp only [x, y]
          rw [TensorProduct.add_tmul, TensorProduct.tmul_sub, TensorProduct.tmul_sub]
          abel
        rw [hxy]
        dsimp only [coordTensor, zeroDeg]
        change (p a r.val ⊗ₜ[F] p (shift a r.val) (subDeg t r).val -
            p a 0 ⊗ₜ[F] p a t.val) = _
        abel
      rw [hdecomp]
      refine Submodule.sub_mem _ (Submodule.add_mem _ ?_ ?_) ?_
      · exact Submodule.subset_span ⟨x, y, hzero_xy.1, hzero_xy.2, rfl⟩
      · exact coordTensor_mem_W0_of_isFree
          (isFreeB_self (q := q) a hr0 hrq ht0 htq)
      · exact coordTensor_mem_W0_of_isFree
          (isFreeB_zero_right (q := q) a r (subDeg t r) hr0 hrq hsumlt)
  | true =>
      let x : Bq F q := p a r.val + p a (0 : ℕ)
      let y : Bq F q := p (shift a r.val) (subDeg t r).val - p a t.val
      have hzero_xy : x * y = 0 ∧ y * x = 0 := hzero
      have hdecomp : binomTensor (F := F) (q := q) (a, t, r, true) =
          y ⊗ₜ[F] x - coordTensor (F := F) (q := q)
              (shift a r.val, subDeg t r, a, zeroDeg) +
            coordTensor (F := F) (q := q) (a, t, a, r) := by
        have hyx : y ⊗ₜ[F] x =
            p (shift a r.val) (subDeg t r).val ⊗ₜ[F] p a r.val +
              p (shift a r.val) (subDeg t r).val ⊗ₜ[F] p a 0 -
              p a t.val ⊗ₜ[F] p a r.val -
              p a t.val ⊗ₜ[F] p a 0 := by
          dsimp only [x, y]
          rw [TensorProduct.sub_tmul, TensorProduct.tmul_add, TensorProduct.tmul_add]
          abel
        rw [hyx]
        dsimp only [coordTensor, zeroDeg]
        change (p (shift a r.val) (subDeg t r).val ⊗ₜ[F] p a r.val -
            p a t.val ⊗ₜ[F] p a 0) = _
        abel
      rw [hdecomp]
      refine Submodule.add_mem _ (Submodule.sub_mem _ ?_ ?_) ?_
      · exact Submodule.subset_span ⟨y, x, hzero_xy.2, hzero_xy.1, rfl⟩
      · exact coordTensor_mem_W0_of_isFree
          (isFreeB_zero_left (q := q) a r (subDeg t r) hr0 hrq hsumlt)
      · exact coordTensor_mem_W0_of_isFree
          (isFreeB_self (q := q) a ht0 htq hr0 hrq)


lemma binomPivot_not_mem_free {c : BinCoord q} (hc : c ∈ binomSet q) :
    binomPivot c ∉ freeSet q := by
  rw [mem_binomSet_iff] at hc
  rcases hc with ⟨hr1, hrt, htq⟩
  rcases c with ⟨a, t, r, side⟩
  have hr0 : 0 < r.val := by linarith
  have ht0 : 0 < t.val := lt_of_lt_of_le hr0 hrt
  intro hmem
  rw [mem_freeSet_iff, isFreeB_eq_true_iff] at hmem
  cases side with
  | false =>
      simp only [binomPivot, Bool.false_eq_true, if_false, zeroDeg] at hmem
      have hsum := subDeg_add_val t r hrt
      rw [hsum] at hmem
      rcases hmem with h0 | hlt | hq | hgt
      · linarith
      · exact hlt.2.2.1 rfl
      · have htval : t.val = q := hq.1
        rw [htval] at htq
        exact Nat.lt_irrefl q htq
      · linarith
  | true =>
      simp only [binomPivot, if_true, zeroDeg] at hmem
      have hsum : (subDeg t r).val + r.val = t.val := by
        rw [Nat.add_comm]
        exact subDeg_add_val t r hrt
      rw [hsum] at hmem
      rcases hmem with h0 | hlt | hq | hgt
      · linarith
      · exact hlt.2.2.2 rfl
      · have htval : t.val = q := hq.1
        rw [htval] at htq
        exact Nat.lt_irrefl q htq
      · linarith

lemma binomRef_not_mem_free {c : BinCoord q} (hc : c ∈ binomSet q) :
    binomRef c ∉ freeSet q := by
  rw [mem_binomSet_iff] at hc
  rcases hc with ⟨hr1, hrt, htq⟩
  rcases c with ⟨a, t, r, side⟩
  have hr0 : 0 < r.val := by linarith
  have ht0 : 0 < t.val := lt_of_lt_of_le hr0 hrt
  intro hmem
  rw [mem_freeSet_iff, isFreeB_eq_true_iff] at hmem
  cases side with
  | false =>
      simp only [binomRef, Bool.false_eq_true, if_false, zeroDeg, Nat.zero_add] at hmem
      rcases hmem with h0 | hlt | hq | hgt
      · linarith
      · exact hlt.2.2.1 (by simp only [Nat.add_zero, Nat.mod_eq_of_lt a.isLt])
      · have htval : t.val = q := hq.1
        rw [htval] at htq
        exact Nat.lt_irrefl q htq
      · linarith
  | true =>
      simp only [binomRef, if_true, zeroDeg, Nat.add_zero] at hmem
      rcases hmem with h0 | hlt | hq | hgt
      · linarith
      · exact hlt.2.2.2 (by simp only [Nat.add_zero, Nat.mod_eq_of_lt a.isLt])
      · have htval : t.val = q := hq.1
        rw [htval] at htq
        exact Nat.lt_irrefl q htq
      · linarith

lemma binomPivot_inj {c c' : BinCoord q}
    (hc : c ∈ binomSet q) (hc' : c' ∈ binomSet q)
    (h : binomPivot c = binomPivot c') : c = c' := by
  rw [mem_binomSet_iff] at hc hc'
  rcases hc with ⟨hr1, hrt, htq⟩
  rcases hc' with ⟨hr1', hrt', htq'⟩
  rcases c with ⟨a, t, r, side⟩
  rcases c' with ⟨a', t', r', side'⟩
  cases side <;> cases side' <;>
    simp only [binomPivot, Bool.false_eq_true, if_true, if_false, Prod.mk.injEq] at h
  · rcases h with ⟨h1, h2, h3, h4⟩
    subst a'
    subst r'
    have hsubval := congrArg Fin.val h4
    simp only [subDeg_val] at hsubval
    have htval : t.val = t'.val := by
      rw [← Nat.add_sub_cancel' hrt, ← Nat.add_sub_cancel' hrt', hsubval]
    have ht : t = t' := Fin.ext htval
    subst t'
    rfl
  · rcases h with ⟨h1, h2, h3, h4⟩
    have hr0 : 0 < r.val := by linarith
    have hrq : r.val < q := lt_of_le_of_lt hrt htq
    have ht0 : 0 < t.val := lt_of_lt_of_le hr0 hrt
    have hsum : r.val + r'.val = t.val := by
      rw [← congrArg Fin.val h4]
      exact subDeg_add_val t r hrt
    have hne : shift a (r.val + r'.val) ≠ a := by
      rw [hsum]
      exact shift_ne_self_of_pos_lt a ht0 htq
    have heq : a = shift a (r.val + r'.val) := by
      calc
        a = shift a' r'.val := h1
        _ = shift (shift a r.val) r'.val := by rw [← h3]
        _ = shift a (r.val + r'.val) := by rw [shift_add]
    exfalso
    exact hne heq.symm
  · rcases h with ⟨h1, h2, h3, h4⟩
    have hr0 : 0 < r.val := by linarith
    have hrq : r.val < q := lt_of_le_of_lt hrt htq
    have ht0 : 0 < t.val := lt_of_lt_of_le hr0 hrt
    have hsum : r.val + r'.val = t.val := by
      rw [← congrArg Fin.val h2]
      exact subDeg_add_val t r hrt
    have hne : shift a (r.val + r'.val) ≠ a := by
      rw [hsum]
      exact shift_ne_self_of_pos_lt a ht0 htq
    have heq : a = shift a (r.val + r'.val) := by
      calc
        a = shift a' r'.val := h3
        _ = shift (shift a r.val) r'.val := by rw [← h1]
        _ = shift a (r.val + r'.val) := by rw [shift_add]
    exfalso
    exact hne heq.symm
  · rcases h with ⟨h1, h2, h3, h4⟩
    subst a'
    subst r'
    have hsubval := congrArg Fin.val h2
    simp only [subDeg_val] at hsubval
    have htval : t.val = t'.val := by
      rw [← Nat.add_sub_cancel' hrt, ← Nat.add_sub_cancel' hrt', hsubval]
    have ht : t = t' := Fin.ext htval
    subst t'
    rfl

lemma binomPivot_ne_ref {c c' : BinCoord q}
    (hc : c ∈ binomSet q) (hc' : c' ∈ binomSet q) :
    binomPivot c ≠ binomRef c' := by
  intro h
  rw [mem_binomSet_iff] at hc hc'
  rcases hc with ⟨hr1, hrt, htq⟩
  rcases hc' with ⟨hr1', hrt', htq'⟩
  rcases c with ⟨a, t, r, side⟩
  rcases c' with ⟨a', t', r', side'⟩
  cases side <;> cases side' <;>
    simp only [binomPivot, binomRef, Bool.false_eq_true, if_true, if_false,
      Prod.mk.injEq] at h
  · rcases h with ⟨h1, h2, h3, h4⟩
    have hv := congrArg Fin.val h2
    simp only [zeroDeg] at hv
    linarith
  · rcases h with ⟨h1, h2, h3, h4⟩
    have hr0 : 0 < r.val := by linarith
    have hrq : r.val < q := lt_of_le_of_lt hrt htq
    have hshift : shift a r.val = a := h3.trans h1.symm
    exact shift_ne_self_of_pos_lt a hr0 hrq hshift
  · rcases h with ⟨h1, h2, h3, h4⟩
    have hr0 : 0 < r.val := by linarith
    have hrq : r.val < q := lt_of_le_of_lt hrt htq
    have hshift : shift a r.val = a := h1.trans h3.symm
    exact shift_ne_self_of_pos_lt a hr0 hrq hshift
  · rcases h with ⟨h1, h2, h3, h4⟩
    have hv := congrArg Fin.val h4
    simp only [zeroDeg] at hv
    linarith

lemma coordCoeff_binomPivot_binomTensor {c c' : BinCoord q}
    (hc : c ∈ binomSet q) (hc' : c' ∈ binomSet q) :
    coordCoeff (F := F) (q := q) (binomPivot c) (binomTensor (F := F) (q := q) c') =
      if c' = c then (1 : F) else 0 := by
  rw [binomTensor_coeff]
  by_cases heq : c' = c
  · subst c'
    rw [if_pos rfl, if_neg (binomPivot_ne_ref (c := c) (c' := c) hc hc'), if_pos rfl]
    ring
  · have hpiv : binomPivot c ≠ binomPivot c' := by
      intro h
      exact heq (binomPivot_inj (c := c') (c' := c) hc' hc h.symm)
    rw [if_neg hpiv, if_neg (binomPivot_ne_ref (c := c) (c' := c') hc hc'), if_neg heq]
    ring


/-! ## The `C`/`S` family: index set, tensors, and coefficients -/

/-- Computable membership predicate for the degree-`q` `C`/`S` family. -/
def isCSB (q : ℕ) (c : Fin q × Fin q × Bool) : Bool :=
  let r := c.1
  let b := c.2.1
  (if 1 ≤ r.val then true else false) && (if r.val ≤ b.val then true else false)

/-- The index set of the `C`/`S` family. -/
def csSet (q : ℕ) : Finset (Fin q × Fin q × Bool) :=
  Finset.univ.filter (fun c => isCSB q c)

@[simp] lemma mem_csSet_iff (c : Fin q × Fin q × Bool) :
    c ∈ csSet q ↔ 1 ≤ c.1.val ∧ c.1.val ≤ c.2.1.val := by
  simp only [csSet, Finset.mem_filter, Finset.mem_univ, true_and]
  unfold isCSB
  rw [Bool.and_eq_true, ite_true_true_eq_true_iff, ite_true_true_eq_true_iff]

/-- The degree-`q` pivot length attached to a `C`/`S` pair. -/
def cPivotDeg (r b : Fin q) : Fin (q+1) :=
  ⟨min (q - b.val + r.val) q, Nat.lt_succ_of_le (Nat.min_le_right (q - b.val + r.val) q)⟩

/-- The degree-`q` pivot length for the swapped family member. -/
def sPivotDeg (r b : Fin q) : Fin (q+1) :=
  ⟨b.val - r.val,
    Nat.lt_succ_of_lt (lt_of_le_of_lt (Nat.sub_le b.val r.val) b.isLt)⟩

lemma cPivotDeg_val {r b : Fin q} (hrb : r.val ≤ b.val) :
    (cPivotDeg r b).val = q - b.val + r.val := by
  unfold cPivotDeg
  have hle : q - b.val + r.val ≤ q := by
    have h1 : q - b.val + r.val ≤ q - b.val + b.val :=
      Nat.add_le_add_left hrb (q - b.val)
    have h2 : q - b.val + b.val = q := Nat.sub_add_cancel (le_of_lt b.isLt)
    rw [h2] at h1
    exact h1
  simp only [Nat.min_eq_left hle]

@[simp] lemma sPivotDeg_val (r b : Fin q) :
    (sPivotDeg r b).val = b.val - r.val := rfl

/-- The aligned degree-`q` coordinate `(a,d),(a+d,q-d)`. -/
def edgeCoord (a : Fin q) (d : Fin (q+1)) : Coord q :=
  (a, d, shift a d.val, revLen d)

/-- The tensor attached to a `C`/`S` index. -/
noncomputable def csTensor (c : Fin q × Fin q × Bool) : Bq F q ⊗[F] Bq F q :=
  let r := c.1
  let b := c.2.1
  if c.2.2 then
    xC (F := F) r b ⊗ₜ[F] yC (F := F) r b
  else
    yC (F := F) r b ⊗ₜ[F] xC (F := F) r b

/-- The pivot coordinate attached to a `C`/`S` index. -/
def csPivot (c : Fin q × Fin q × Bool) : Coord q :=
  let r := c.1
  let b := c.2.1
  if c.2.2 then
    edgeCoord b (cPivotDeg r b)
  else
    edgeCoord r (sPivotDeg r b)

lemma csTensor_mem_W0 {c : Fin q × Fin q × Bool} (hc : c ∈ csSet q) :
    csTensor (F := F) (q := q) c ∈ Zpd.Z2TwoSided (K := F) (A := Bq F q) := by
  rw [mem_csSet_iff] at hc
  rcases hc with ⟨hr1, hrb⟩
  rcases c with ⟨r, b, side⟩
  have hxy := xC_mul_yC (F := F) (q := q) r b hr1 hrb
  have hyx := yC_mul_xC (F := F) (q := q) r b hr1 hrb
  cases side with
  | false =>
      have htensor : csTensor (F := F) (q := q) (r, b, false) =
          yC (F := F) r b ⊗ₜ[F] xC (F := F) r b := by
        simp only [csTensor, Bool.false_eq_true, if_false]
      rw [htensor]
      exact Submodule.subset_span ⟨yC (F := F) r b, xC (F := F) r b,
        hyx, hxy, rfl⟩
  | true =>
      have htensor : csTensor (F := F) (q := q) (r, b, true) =
          xC (F := F) r b ⊗ₜ[F] yC (F := F) r b := by
        simp only [csTensor, if_true]
      rw [htensor]
      exact Submodule.subset_span ⟨xC (F := F) r b, yC (F := F) r b,
        hxy, hyx, rfl⟩

lemma coeff_xC_eq (r b : Fin q) (i : Fin q) (s : Fin (q+1)) :
    (xC (F := F) r b).coeff i s =
      -((if i = (0 : Fin q) ∧ s.val = 0 then (1 : F) else 0) +
        (if i = 0 ∧ s.val = r.val then 1 else 0) +
        (if i = b ∧ s.val = q - b.val then 1 else 0) +
        (if i = b ∧ s.val = q - b.val + r.val then 1 else 0)) := by
  rw [xC]
  simp only [coeff_neg, coeff_add, coeff_p]

lemma coeff_yC_eq (r b : Fin q) (i : Fin q) (s : Fin (q+1)) :
    (yC (F := F) r b).coeff i s =
      (if i = (0 : Fin q) ∧ s.val = b.val then (1 : F) else 0) -
        (if i = 0 ∧ s.val = q then 1 else 0) -
        (if i = r ∧ s.val = b.val - r.val then 1 else 0) +
        (if i = r ∧ s.val = q - r.val then 1 else 0) := by
  rw [yC]
  simp only [coeff_add, coeff_sub, coeff_p]

lemma coeff_xC_zero_of_ne (r b : Fin q) (i : Fin q) (s : Fin (q+1))
    (hi0 : i ≠ (0 : Fin q)) (hib : i ≠ b) :
    (xC (F := F) r b).coeff i s = 0 := by
  rw [coeff_xC_eq]
  have h1 : ¬ (i = (0 : Fin q) ∧ s.val = 0) := fun h => hi0 h.1
  have h2 : ¬ (i = (0 : Fin q) ∧ s.val = r.val) := fun h => hi0 h.1
  have h3 : ¬ (i = b ∧ s.val = q - b.val) := fun h => hib h.1
  have h4 : ¬ (i = b ∧ s.val = q - b.val + r.val) := fun h => hib h.1
  rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4]
  ring


lemma coeff_xC_at_b (r b : Fin q) (s : Fin (q+1)) (hb0 : b ≠ (0 : Fin q)) :
    (xC (F := F) r b).coeff b s =
      -((if s.val = q - b.val then (1 : F) else 0) +
        (if s.val = q - b.val + r.val then 1 else 0)) := by
  rw [coeff_xC_eq]
  have h1 : ¬ (b = (0 : Fin q) ∧ s.val = 0) := fun h => hb0 h.1
  have h2 : ¬ (b = (0 : Fin q) ∧ s.val = r.val) := fun h => hb0 h.1
  rw [if_neg h1, if_neg h2]
  simp only [eq_self_iff_true, true_and]
  ring

lemma coeff_yC_zero_of_ne (r b : Fin q) (i : Fin q) (s : Fin (q+1))
    (hi0 : i ≠ (0 : Fin q)) (hir : i ≠ r) :
    (yC (F := F) r b).coeff i s = 0 := by
  rw [coeff_yC_eq]
  have h1 : ¬ (i = (0 : Fin q) ∧ s.val = b.val) := fun h => hi0 h.1
  have h2 : ¬ (i = (0 : Fin q) ∧ s.val = q) := fun h => hi0 h.1
  have h3 : ¬ (i = r ∧ s.val = b.val - r.val) := fun h => hir h.1
  have h4 : ¬ (i = r ∧ s.val = q - r.val) := fun h => hir h.1
  rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4]
  ring

lemma coeff_yC_at_r (r b : Fin q) (s : Fin (q+1)) (hr0 : r ≠ (0 : Fin q)) :
    (yC (F := F) r b).coeff r s =
      -(if s.val = b.val - r.val then (1 : F) else 0) +
        (if s.val = q - r.val then 1 else 0) := by
  rw [coeff_yC_eq]
  have h1 : ¬ (r = (0 : Fin q) ∧ s.val = b.val) := fun h => hr0 h.1
  have h2 : ¬ (r = (0 : Fin q) ∧ s.val = q) := fun h => hr0 h.1
  rw [if_neg h1, if_neg h2]
  simp only [eq_self_iff_true, true_and]
  ring


/-! ## Pivot degrees and coefficient evaluations for the `C`/`S` family -/

lemma csPivot_C_eq (r b : Fin q) :
    csPivot (r, b, true) = edgeCoord b (cPivotDeg r b) := by
  simp only [csPivot, if_true]

lemma csPivot_S_eq (r b : Fin q) :
    csPivot (r, b, false) = edgeCoord r (sPivotDeg r b) := by
  simp only [csPivot, Bool.false_eq_true, if_false]

lemma edgeCoord_total (a : Fin q) (d : Fin (q+1)) :
    (edgeCoord a d).2.1.val + (edgeCoord a d).2.2.2.val = q := by
  dsimp only [edgeCoord]
  rw [revLen_val]
  exact Nat.add_sub_cancel' (Nat.le_of_lt_succ d.isLt)

lemma edgeCoord_not_mem_free (a : Fin q) (d : Fin (q+1)) :
    edgeCoord a d ∉ freeSet q := by
  rw [mem_freeSet_iff, isFreeB_eq_true_iff]
  dsimp only [edgeCoord]
  have htot : d.val + (revLen d).val = q := by
    rw [revLen_val]
    exact Nat.add_sub_cancel' (Nat.le_of_lt_succ d.isLt)
  intro h
  rcases h with h0 | hlt | hq | hgt
  · have hzero : q = 0 := by
      rw [← htot]
      exact h0.1
    exact (NeZero.ne q) hzero
  · have hlt' : d.val + (revLen d).val < q := hlt.2.1
    rw [htot] at hlt'
    exact Nat.lt_irrefl q hlt'
  · exact hq.2 rfl
  · have hgt' : q < d.val + (revLen d).val := hgt
    rw [htot] at hgt'
    exact Nat.lt_irrefl q hgt'

lemma csPivot_not_mem_free (c : Fin q × Fin q × Bool) :
    csPivot c ∉ freeSet q := by
  rcases c with ⟨r, b, side⟩
  cases side with
  | false =>
      rw [csPivot_S_eq]
      exact edgeCoord_not_mem_free r (sPivotDeg r b)
  | true =>
      rw [csPivot_C_eq]
      exact edgeCoord_not_mem_free b (cPivotDeg r b)

lemma csPivot_total {c : Fin q × Fin q × Bool} (_hc : c ∈ csSet q) :
    (csPivot c).2.1.val + (csPivot c).2.2.2.val = q := by
  rcases c with ⟨r, b, side⟩
  cases side with
  | false =>
      rw [csPivot_S_eq]
      exact edgeCoord_total r (sPivotDeg r b)
  | true =>
      rw [csPivot_C_eq]
      exact edgeCoord_total b (cPivotDeg r b)

lemma binomPivot_total {c : BinCoord q} (hc : c ∈ binomSet q) :
    (binomPivot c).2.1.val + (binomPivot c).2.2.2.val = c.2.1.val := by
  rw [mem_binomSet_iff] at hc
  rcases hc with ⟨hr1, hrt, htq⟩
  rcases c with ⟨a, t, r, side⟩
  cases side with
  | false =>
      simp only [binomPivot, Bool.false_eq_true, if_false]
      exact subDeg_add_val t r hrt
  | true =>
      simp only [binomPivot, if_true]
      rw [Nat.add_comm]
      exact subDeg_add_val t r hrt

lemma binomRef_total {c : BinCoord q} (hc : c ∈ binomSet q) :
    (binomRef c).2.1.val + (binomRef c).2.2.2.val = c.2.1.val := by
  rw [mem_binomSet_iff] at hc
  rcases hc with ⟨hr1, hrt, htq⟩
  rcases c with ⟨a, t, r, side⟩
  cases side with
  | false =>
      simp only [binomRef, Bool.false_eq_true, if_false, zeroDeg, Fin.val_mk,
        Nat.zero_add]
  | true =>
      simp only [binomRef, if_true, zeroDeg, Fin.val_mk, Nat.add_zero]

lemma revLen_cPivotDeg {r b : Fin q} (hrb : r.val ≤ b.val) :
    revLen (cPivotDeg r b) = sPivotDeg r b := by
  apply Fin.ext
  simp only [revLen_val, cPivotDeg_val hrb, sPivotDeg_val]
  have h1 : q - (q - b.val + r.val) = q - (q - b.val) - r.val := by
    rw [Nat.sub_sub]
  rw [h1, Nat.sub_sub_self (le_of_lt b.isLt)]

lemma revLen_sPivotDeg {r b : Fin q} (hrb : r.val ≤ b.val) :
    revLen (sPivotDeg r b) = cPivotDeg r b := by
  apply Fin.ext
  simp only [revLen_val, sPivotDeg_val, cPivotDeg_val hrb]
  have hsum : q = (q - b.val + r.val) + (b.val - r.val) := by
    exact (add_qsub_add_sub r b hrb b.isLt).symm
  exact Nat.sub_eq_of_eq_add hsum

lemma coeff_xC_at_C (r b rp bp : Fin q)
    (hrp1 : 1 ≤ rp.val) (hrpbp : rp.val ≤ bp.val) :
    (xC (F := F) r b).coeff bp (cPivotDeg rp bp) =
      -(if bp = b ∧ rp = r then (1 : F) else 0) := by
  have hbp0 : bp ≠ (0 : Fin q) := by
    intro h
    have hv := congrArg Fin.val h
    simp only [Fin.val_zero] at hv
    linarith
  by_cases hbb : bp = b
  · subst b
    rw [coeff_xC_at_b r bp (cPivotDeg rp bp) hbp0]
    rw [cPivotDeg_val hrpbp]
    have hfirst : q - bp.val + rp.val ≠ q - bp.val := by
      intro h
      have heq : (q - bp.val) + rp.val = (q - bp.val) + 0 := by
        simpa only [Nat.add_zero] using h
      have hv := Nat.add_left_cancel heq
      linarith
    by_cases hrpr : rp = r
    · subst rp
      have hsecond : q - bp.val + r.val = q - bp.val + r.val := rfl
      rw [if_neg hfirst, if_pos hsecond, if_pos ⟨rfl, rfl⟩]
      ring
    · have hsecond : q - bp.val + rp.val ≠ q - bp.val + r.val := by
        intro h
        apply hrpr
        apply Fin.ext
        exact Nat.add_left_cancel h
      rw [if_neg hfirst, if_neg hsecond, if_neg (fun h => hrpr h.2)]
      ring
  · have hzero := coeff_xC_zero_of_ne (F := F) (q := q) r b bp (cPivotDeg rp bp) hbp0 hbb
    rw [hzero, if_neg (fun h => hbb h.1)]
    ring

lemma coeff_yC_at_sPivot (r b rp bp : Fin q)
    (hr1 : 1 ≤ r.val) (hrb : r.val ≤ b.val)
    (hrp1 : 1 ≤ rp.val) (hrpbp : rp.val ≤ bp.val) :
    (yC (F := F) r b).coeff rp (sPivotDeg rp bp) =
      -(if rp = r ∧ bp = b then (1 : F) else 0) := by
  have hrp0 : rp ≠ (0 : Fin q) := by
    intro h
    have hv := congrArg Fin.val h
    simp only [Fin.val_zero] at hv
    linarith
  by_cases hrr : rp = r
  · subst rp
    have hr0 : r ≠ (0 : Fin q) := by
      intro h
      have hv := congrArg Fin.val h
      simp only [Fin.val_zero] at hv
      linarith
    rw [coeff_yC_at_r r b (sPivotDeg r bp) hr0]
    have hsecond : (sPivotDeg r bp).val ≠ q - r.val := by
      rw [sPivotDeg_val]
      have hlt : bp.val - r.val < q - r.val :=
        Nat.sub_lt_sub_right hrpbp bp.isLt
      linarith
    by_cases hbpb : bp = b
    · subst bp
      have hfirst : (sPivotDeg r b).val = b.val - r.val := sPivotDeg_val r b
      rw [if_pos hfirst, if_neg hsecond, if_pos ⟨rfl, rfl⟩]
      ring
    · have hfirst : (sPivotDeg r bp).val ≠ b.val - r.val := by
        rw [sPivotDeg_val]
        intro h
        apply hbpb
        apply Fin.ext
        have h1 := congrArg (fun x => x + r.val) h
        rw [Nat.sub_add_cancel hrpbp, Nat.sub_add_cancel hrb] at h1
        exact h1
      rw [if_neg hfirst, if_neg hsecond, if_neg (fun h => hbpb h.2)]
      ring
  · have hzero := coeff_yC_zero_of_ne (F := F) (q := q) r b rp (sPivotDeg rp bp) hrp0 hrr
    rw [hzero, if_neg (fun h => hrr h.1)]
    ring

lemma coeff_xC_at_sPivot_zero (r b rp bp : Fin q)
    (hr1 : 1 ≤ r.val) (hrp1 : 1 ≤ rp.val) (hrpbp : rp.val ≤ bp.val) :
    (xC (F := F) r b).coeff rp (sPivotDeg rp bp) = 0 := by
  have hrp0 : rp ≠ (0 : Fin q) := by
    intro h
    have hv := congrArg Fin.val h
    simp only [Fin.val_zero] at hv
    linarith
  by_cases hrbp : rp = b
  · subst b
    have hb0 : rp ≠ (0 : Fin q) := hrp0
    rw [coeff_xC_at_b r rp (sPivotDeg rp bp) hb0]
    have hfirst : (sPivotDeg rp bp).val ≠ q - rp.val := by
      rw [sPivotDeg_val]
      have hlt : bp.val - rp.val < q - rp.val :=
        Nat.sub_lt_sub_right hrpbp bp.isLt
      linarith
    have hsecond : (sPivotDeg rp bp).val ≠ q - rp.val + r.val := by
      rw [sPivotDeg_val]
      have hlt : bp.val - rp.val < q - rp.val :=
        Nat.sub_lt_sub_right hrpbp bp.isLt
      have hpos : 0 < r.val := by linarith
      linarith
    rw [if_neg hfirst, if_neg hsecond]
    ring
  · rw [coeff_xC_zero_of_ne r b rp (sPivotDeg rp bp) hrp0 hrbp]

lemma coeff_yC_at_C_zero (r b rp bp : Fin q)
    (hr1 : 1 ≤ r.val) (hrb : r.val ≤ b.val)
    (hrp1 : 1 ≤ rp.val) (hrpbp : rp.val ≤ bp.val) :
    (yC (F := F) r b).coeff bp (cPivotDeg rp bp) = 0 := by
  have hbp0 : bp ≠ (0 : Fin q) := by
    intro h
    have hv := congrArg Fin.val h
    simp only [Fin.val_zero] at hv
    linarith
  by_cases hbpr : bp = r
  · subst bp
    have hr0 : r ≠ (0 : Fin q) := by
      intro h
      have hv := congrArg Fin.val h
      simp only [Fin.val_zero] at hv
      linarith
    rw [coeff_yC_at_r r b (cPivotDeg rp r) hr0]
    rw [cPivotDeg_val hrpbp]
    have hsecond : q - r.val + rp.val ≠ q - r.val := by
      intro h
      have heq : (q - r.val) + rp.val = (q - r.val) + 0 := by
        simpa only [Nat.add_zero] using h
      have hv := Nat.add_left_cancel heq
      linarith
    have hfirst : q - r.val + rp.val ≠ b.val - r.val := by
      have hlt : b.val - r.val < q - r.val :=
        Nat.sub_lt_sub_right hrb b.isLt
      have hpos : 0 < rp.val := by linarith
      linarith
    rw [if_neg hfirst, if_neg hsecond]
    ring
  · rw [coeff_yC_zero_of_ne r b bp (cPivotDeg rp bp) hbp0 hbpr]


lemma coordCoeff_csPivot_C_csTensor_C (r b rp bp : Fin q)
    (hr1 : 1 ≤ r.val) (hrb : r.val ≤ b.val)
    (hrp1 : 1 ≤ rp.val) (hrpbp : rp.val ≤ bp.val) :
    coordCoeff (F := F) (q := q) (csPivot (rp, bp, true))
        (csTensor (F := F) (q := q) (r, b, true)) =
      if bp = b ∧ rp = r then (1 : F) else 0 := by
  rw [csPivot_C_eq]
  have htensor : csTensor (F := F) (q := q) (r, b, true) =
      xC (F := F) r b ⊗ₜ[F] yC (F := F) r b := by
    simp only [csTensor, if_true]
  rw [htensor]
  dsimp only [edgeCoord]
  rw [coordCoeff_tmul]
  have hshift : shift bp (cPivotDeg rp bp).val = rp := by
    rw [cPivotDeg_val hrpbp]
    exact shift_b_qsub_add rp bp hrpbp
  have hrev : revLen (cPivotDeg rp bp) = sPivotDeg rp bp := revLen_cPivotDeg hrpbp
  rw [hshift, hrev]
  rw [coeff_xC_at_C (F := F) (q := q) r b rp bp hrp1 hrpbp,
    coeff_yC_at_sPivot (F := F) (q := q) r b rp bp hr1 hrb hrp1 hrpbp]
  by_cases hpair : bp = b ∧ rp = r
  · obtain ⟨hb, hr⟩ := hpair
    rw [if_pos ⟨hb, hr⟩, if_pos ⟨hr, hb⟩]
    ring
  · have hnot1 : ¬ (bp = b ∧ rp = r) := hpair
    have hnot2 : ¬ (rp = r ∧ bp = b) := fun h => hpair ⟨h.2, h.1⟩
    rw [if_neg hnot1, if_neg hnot2]
    ring

lemma coordCoeff_csPivot_S_csTensor_S (r b rp bp : Fin q)
    (hr1 : 1 ≤ r.val) (hrb : r.val ≤ b.val)
    (hrp1 : 1 ≤ rp.val) (hrpbp : rp.val ≤ bp.val) :
    coordCoeff (F := F) (q := q) (csPivot (rp, bp, false))
        (csTensor (F := F) (q := q) (r, b, false)) =
      if bp = b ∧ rp = r then (1 : F) else 0 := by
  rw [csPivot_S_eq]
  have htensor : csTensor (F := F) (q := q) (r, b, false) =
      yC (F := F) r b ⊗ₜ[F] xC (F := F) r b := by
    simp only [csTensor, Bool.false_eq_true, if_false]
  rw [htensor]
  dsimp only [edgeCoord]
  rw [coordCoeff_tmul]
  have hshift : shift rp (sPivotDeg rp bp).val = bp := by
    rw [sPivotDeg_val]
    exact shift_r_sub_eq_b rp bp hrpbp
  have hrev : revLen (sPivotDeg rp bp) = cPivotDeg rp bp := revLen_sPivotDeg hrpbp
  rw [hshift, hrev]
  rw [coeff_yC_at_sPivot (F := F) (q := q) r b rp bp hr1 hrb hrp1 hrpbp,
    coeff_xC_at_C (F := F) (q := q) r b rp bp hrp1 hrpbp]
  by_cases hpair : bp = b ∧ rp = r
  · obtain ⟨hb, hr⟩ := hpair
    rw [if_pos ⟨hr, hb⟩, if_pos ⟨hb, hr⟩]
    ring
  · have hnot1 : ¬ (rp = r ∧ bp = b) := fun h => hpair ⟨h.2, h.1⟩
    have hnot2 : ¬ (bp = b ∧ rp = r) := hpair
    rw [if_neg hnot1, if_neg hnot2]
    ring

lemma coordCoeff_csPivot_S_csTensor_C (r b rp bp : Fin q)
    (hr1 : 1 ≤ r.val) (hrb : r.val ≤ b.val)
    (hrp1 : 1 ≤ rp.val) (hrpbp : rp.val ≤ bp.val) :
    coordCoeff (F := F) (q := q) (csPivot (rp, bp, false))
        (csTensor (F := F) (q := q) (r, b, true)) = 0 := by
  rw [csPivot_S_eq]
  have htensor : csTensor (F := F) (q := q) (r, b, true) =
      xC (F := F) r b ⊗ₜ[F] yC (F := F) r b := by
    simp only [csTensor, if_true]
  rw [htensor]
  dsimp only [edgeCoord]
  rw [coordCoeff_tmul]
  have hshadow := coeff_xC_at_sPivot_zero (F := F) (q := q) r b rp bp hr1 hrp1 hrpbp
  rw [hshadow, zero_mul]

lemma coordCoeff_csPivot_C_csTensor_S (r b rp bp : Fin q)
    (hr1 : 1 ≤ r.val) (hrb : r.val ≤ b.val)
    (hrp1 : 1 ≤ rp.val) (hrpbp : rp.val ≤ bp.val) :
    coordCoeff (F := F) (q := q) (csPivot (rp, bp, true))
        (csTensor (F := F) (q := q) (r, b, false)) = 0 := by
  rw [csPivot_C_eq]
  have htensor : csTensor (F := F) (q := q) (r, b, false) =
      yC (F := F) r b ⊗ₜ[F] xC (F := F) r b := by
    simp only [csTensor, Bool.false_eq_true, if_false]
  rw [htensor]
  dsimp only [edgeCoord]
  rw [coordCoeff_tmul]
  have hzero := coeff_yC_at_C_zero (F := F) (q := q) r b rp bp hr1 hrb hrp1 hrpbp
  rw [hzero, zero_mul]


lemma coordCoeff_csPivot_csTensor {c c' : Fin q × Fin q × Bool}
    (hc : c ∈ csSet q) (hc' : c' ∈ csSet q) :
    coordCoeff (F := F) (q := q) (csPivot c) (csTensor (F := F) (q := q) c') =
      if c' = c then (1 : F) else 0 := by
  rw [mem_csSet_iff] at hc hc'
  rcases hc with ⟨hr1, hrb⟩
  rcases hc' with ⟨hrp1, hrpbp⟩
  rcases c with ⟨r, b, side⟩
  rcases c' with ⟨rp, bp, side'⟩
  cases side <;> cases side'
  · -- pivot false, tensor false
      have hmain := coordCoeff_csPivot_S_csTensor_S (F := F) (q := q) rp bp r b
        hrp1 hrpbp hr1 hrb
      rw [hmain]
      by_cases hpair : b = bp ∧ r = rp
      · obtain ⟨hb, hr⟩ := hpair
        rw [if_pos ⟨hb, hr⟩]
        have hceq : (rp, bp, false) = (r, b, false) := by
          cases hr
          cases hb
          rfl
        rw [if_pos hceq]
      · have hceq : ¬ (rp, bp, false) = (r, b, false) := by
          intro h
          have hr' : rp = r := congrArg Prod.fst h
          have hb' : bp = b := congrArg (fun x : Fin q × Fin q × Bool => x.2.1) h
          exact hpair ⟨hb'.symm, hr'.symm⟩
        rw [if_neg hpair, if_neg hceq]
  · -- pivot false, tensor true
      have hmain := coordCoeff_csPivot_S_csTensor_C (F := F) (q := q) rp bp r b
        hrp1 hrpbp hr1 hrb
      rw [hmain]
      have hceq : ¬ (rp, bp, true) = (r, b, false) := by
        intro h
        have hs : true = false :=
          congrArg (fun x : Fin q × Fin q × Bool => x.2.2) h
        exact Bool.noConfusion hs
      rw [if_neg hceq]
  · -- pivot true, tensor false
      have hmain := coordCoeff_csPivot_C_csTensor_S (F := F) (q := q) rp bp r b
        hrp1 hrpbp hr1 hrb
      rw [hmain]
      have hceq : ¬ (rp, bp, false) = (r, b, true) := by
        intro h
        have hs : false = true :=
          congrArg (fun x : Fin q × Fin q × Bool => x.2.2) h
        exact Bool.noConfusion hs
      rw [if_neg hceq]
  · -- pivot true, tensor true
      have hmain := coordCoeff_csPivot_C_csTensor_C (F := F) (q := q) rp bp r b
        hrp1 hrpbp hr1 hrb
      rw [hmain]
      by_cases hpair : b = bp ∧ r = rp
      · obtain ⟨hb, hr⟩ := hpair
        rw [if_pos ⟨hb, hr⟩]
        have hceq : (rp, bp, true) = (r, b, true) := by
          cases hr
          cases hb
          rfl
        rw [if_pos hceq]
      · have hceq : ¬ (rp, bp, true) = (r, b, true) := by
          intro h
          have hr' : rp = r := congrArg Prod.fst h
          have hb' : bp = b := congrArg (fun x : Fin q × Fin q × Bool => x.2.1) h
          exact hpair ⟨hb'.symm, hr'.symm⟩
        rw [if_neg hpair, if_neg hceq]

lemma coordCoeff_binomPivot_freeTensor {cf : Coord q} {cb : BinCoord q}
    (hf : cf ∈ freeSet q) (hb : cb ∈ binomSet q) :
    coordCoeff (F := F) (q := q) (binomPivot cb)
        (coordTensor (F := F) (q := q) cf) = 0 := by
  apply coordTensor_eq_zero_of_free_bound (F := F) (q := q) hf
  intro h
  have hmem : binomPivot cb ∈ freeSet q := by
    rw [h]
    exact hf
  exact binomPivot_not_mem_free (q := q) hb hmem

lemma coordCoeff_csPivot_freeTensor {cf : Coord q} {ccs : Fin q × Fin q × Bool}
    (hf : cf ∈ freeSet q) (_hcs : ccs ∈ csSet q) :
    coordCoeff (F := F) (q := q) (csPivot ccs)
        (coordTensor (F := F) (q := q) cf) = 0 := by
  apply coordTensor_eq_zero_of_free_bound (F := F) (q := q) hf
  intro h
  have hmem : csPivot ccs ∈ freeSet q := by
    rw [h]
    exact hf
  exact csPivot_not_mem_free (q := q) ccs hmem

lemma coordCoeff_csPivot_binomTensor {ccs : Fin q × Fin q × Bool} {cb : BinCoord q}
    (hcs : ccs ∈ csSet q) (hb : cb ∈ binomSet q) :
    coordCoeff (F := F) (q := q) (csPivot ccs)
        (binomTensor (F := F) (q := q) cb) = 0 := by
  rw [binomTensor_coeff]
  have hb' := hb
  rw [mem_binomSet_iff] at hb'
  rcases hb' with ⟨hr1, hrt, htq⟩
  have hneq1 : csPivot ccs ≠ binomPivot cb := by
    intro h
    have htot := congrArg (fun x : Coord q => x.2.1.val + x.2.2.2.val) h
    rw [csPivot_total (q := q) hcs, binomPivot_total (q := q) hb] at htot
    linarith
  have hneq2 : csPivot ccs ≠ binomRef cb := by
    intro h
    have htot := congrArg (fun x : Coord q => x.2.1.val + x.2.2.2.val) h
    rw [csPivot_total (q := q) hcs, binomRef_total (q := q) hb] at htot
    linarith
  rw [if_neg hneq1, if_neg hneq2]
  ring


/-! ## Adding a pivot family to a submodule -/

lemma finrank_span_union_of_pivots {ι M : Type*} [AddCommGroup M] [Module F M]
    [Module.Finite F M] (S : Submodule F M) :
    ∀ (s : Finset ι) (v : ι → M) (φ : ι → M →ₗ[F] F),
      (∀ i ∈ s, φ i (v i) = 1) →
      (∀ i ∈ s, ∀ j ∈ s, i ≠ j → φ i (v j) = 0) →
      (∀ i ∈ s, ∀ x ∈ S, φ i x = 0) →
      Module.finrank F (Submodule.span F ((S : Set M) ∪ (v '' (s : Set ι)))) =
        Module.finrank F S + s.card := by
  classical
  intro s
  induction s using Finset.induction_on with
  | empty =>
      intro v φ hdiag hoff hS
      have hspan : Submodule.span F ((S : Set M) ∪
          (v '' ((∅ : Finset ι) : Set ι))) = S := by
        rw [Finset.coe_empty, Set.image_empty, Set.union_empty, Submodule.span_eq]
      rw [hspan, Finset.card_empty, add_zero]
  | @insert i s hi ih =>
      intro v φ hdiag hoff hS
      let S' : Submodule F M :=
        Submodule.span F ((S : Set M) ∪ (v '' (s : Set ι)))
      have hvan : ∀ x ∈ S', φ i x = 0 := by
        intro x hx
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
        · intro y hy
          rcases hy with hyS | ⟨j, hj, rfl⟩
          · exact hS i (Finset.mem_insert_self i s) y hyS
          · have hij : i ≠ j := by
              intro h
              exact hi (h ▸ hj)
            exact hoff i (Finset.mem_insert_self i s) j (Finset.mem_insert_of_mem hj) hij
        · exact map_zero _
        · intro x y _ _ hx hy
          rw [map_add, hx, hy, add_zero]
        · intro c x _ hx
          rw [map_smul, hx, smul_zero]
      have hvi_not : v i ∉ S' := by
        intro hmem
        have h0 := hvan (v i) hmem
        have h1 := hdiag i (Finset.mem_insert_self i s)
        rw [h1] at h0
        exact one_ne_zero h0
      have hspan_eq :
          Submodule.span F ((S : Set M) ∪ (v '' ((insert i s : Finset ι) : Set ι))) =
            S' ⊔ Submodule.span F {v i} := by
        rw [Finset.coe_insert, Set.image_insert_eq]
        have h1 : (S : Set M) ∪ (insert (v i) (v '' (s : Set ι))) =
            ((S : Set M) ∪ (v '' (s : Set ι))) ∪ {v i} := by
          ext x
          simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
          constructor
          · rintro (hSx | hxi | hxV)
            · exact Or.inl (Or.inl hSx)
            · exact Or.inr hxi
            · exact Or.inl (Or.inr hxV)
          · rintro ((hSx | hxV) | hxi)
            · exact Or.inl hSx
            · exact Or.inr (Or.inr hxV)
            · exact Or.inr (Or.inl hxi)
        rw [h1, Submodule.span_union]
      have hdiag_s : ∀ j ∈ s, φ j (v j) = 1 :=
        fun j hj => hdiag j (Finset.mem_insert_of_mem hj)
      have hoff_s : ∀ j ∈ s, ∀ k ∈ s, j ≠ k → φ j (v k) = 0 :=
        fun j hj k hk hjk => hoff j (Finset.mem_insert_of_mem hj)
          k (Finset.mem_insert_of_mem hk) hjk
      have hS_s : ∀ j ∈ s, ∀ x ∈ S, φ j x = 0 :=
        fun j hj => hS j (Finset.mem_insert_of_mem hj)
      have ihs := ih v φ hdiag_s hoff_s hS_s
      rw [hspan_eq, Submodule.finrank_sup_span_singleton hvi_not, ihs,
        Finset.card_insert_of_notMem hi, Nat.add_assoc]


lemma linearMap_apply_eq_zero_of_mem_span
    {M : Type*} [AddCommGroup M] [Module F M]
    (φ : M →ₗ[F] F) {A : Set M} (h : ∀ x ∈ A, φ x = 0)
    {x : M} (hx : x ∈ Submodule.span F A) : φ x = 0 := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
  · intro y hy
    exact h y hy
  · exact map_zero _
  · intro u v _ _ hu hv
    rw [map_add, hu, hv, add_zero]
  · intro c u _ hu
    rw [map_smul, hu, smul_zero]

lemma finrank_free_binom_span :
    Module.finrank F (Submodule.span F
      ((coordTensor (F := F) (q := q) '' ((freeSet q : Finset (Coord q)) : Set (Coord q))) ∪
        (binomTensor (F := F) (q := q) '' ((binomSet q : Finset (BinCoord q)) : Set (BinCoord q))))) =
      (freeSet q).card + (binomSet q).card := by
  classical
  let A : Set (Bq F q ⊗[F] Bq F q) :=
    coordTensor (F := F) (q := q) '' ((freeSet q : Finset (Coord q)) : Set (Coord q))
  let B : Set (Bq F q ⊗[F] Bq F q) :=
    binomTensor (F := F) (q := q) '' ((binomSet q : Finset (BinCoord q)) : Set (BinCoord q))
  let S0 : Submodule F (Bq F q ⊗[F] Bq F q) := Submodule.span F A
  have h := finrank_span_union_of_pivots (F := F) S0 (binomSet q)
    (binomTensor (F := F) (q := q))
    (fun cb => coordCoeff (F := F) (q := q) (binomPivot cb))
    ?hdiag ?hoff ?hS
  · have hspan_eq : Submodule.span F ((S0 : Set (Bq F q ⊗[F] Bq F q)) ∪ B) =
        Submodule.span F (A ∪ B) := by
      rw [Submodule.span_union, Submodule.span_union, Submodule.span_eq]
    rw [← hspan_eq, h]
    dsimp only [S0]
    rw [finrank_free_span]
  · intro cb hcb
    rw [coordCoeff_binomPivot_binomTensor (F := F) (q := q) hcb hcb]
    exact if_pos rfl
  · intro cb hcb cb' hcb' hne
    have hval := coordCoeff_binomPivot_binomTensor (F := F) (q := q) hcb hcb'
    rw [if_neg (fun h => hne h.symm)] at hval
    exact hval
  · intro cb hcb x hx
    exact linearMap_apply_eq_zero_of_mem_span (F := F)
      (φ := coordCoeff (F := F) (q := q) (binomPivot cb)) (A := A)
      (fun y hy => by
        rcases hy with ⟨cf, hcf, rfl⟩
        exact coordCoeff_binomPivot_freeTensor (F := F) (q := q) hcf hcb) hx

lemma finrank_cs_extension_span :
    Module.finrank F (Submodule.span F
      ((Submodule.span F
          ((coordTensor (F := F) (q := q) '' ((freeSet q : Finset (Coord q)) : Set (Coord q))) ∪
            (binomTensor (F := F) (q := q) '' ((binomSet q : Finset (BinCoord q)) : Set (BinCoord q))))
        : Set (Bq F q ⊗[F] Bq F q)) ∪
        (csTensor (F := F) (q := q) '' ((csSet q : Finset (Fin q × Fin q × Bool)) :
          Set (Fin q × Fin q × Bool))))) =
      ((freeSet q).card + (binomSet q).card) + (csSet q).card := by
  classical
  let A : Set (Bq F q ⊗[F] Bq F q) :=
    coordTensor (F := F) (q := q) '' ((freeSet q : Finset (Coord q)) : Set (Coord q))
  let B : Set (Bq F q ⊗[F] Bq F q) :=
    binomTensor (F := F) (q := q) '' ((binomSet q : Finset (BinCoord q)) : Set (BinCoord q))
  let C : Set (Bq F q ⊗[F] Bq F q) :=
    csTensor (F := F) (q := q) '' ((csSet q : Finset (Fin q × Fin q × Bool)) :
      Set (Fin q × Fin q × Bool))
  let S1 : Submodule F (Bq F q ⊗[F] Bq F q) := Submodule.span F (A ∪ B)
  have h1 : Module.finrank F S1 = (freeSet q).card + (binomSet q).card := by
    change Module.finrank F (Submodule.span F (A ∪ B)) = _
    exact finrank_free_binom_span (F := F) (q := q)
  have h2 := finrank_span_union_of_pivots (F := F) S1 (csSet q)
    (csTensor (F := F) (q := q))
    (fun c => coordCoeff (F := F) (q := q) (csPivot c))
    ?hdiag ?hoff ?hS
  · change Module.finrank F (Submodule.span F ((S1 : Set (Bq F q ⊗[F] Bq F q)) ∪ C)) =
      ((freeSet q).card + (binomSet q).card) + (csSet q).card
    rw [h2, h1]
  · intro c hc
    rw [coordCoeff_csPivot_csTensor (F := F) (q := q) hc hc]
    exact if_pos rfl
  · intro c hc c' hc' hne
    have hval := coordCoeff_csPivot_csTensor (F := F) (q := q) hc hc'
    rw [if_neg (fun h => hne h.symm)] at hval
    exact hval
  · intro c hc x hx
    exact linearMap_apply_eq_zero_of_mem_span (F := F)
      (φ := coordCoeff (F := F) (q := q) (csPivot c)) (A := A ∪ B)
      (fun y hy => by
        rcases hy with hyA | hyB
        · rcases hyA with ⟨cf, hcf, rfl⟩
          exact coordCoeff_csPivot_freeTensor (F := F) (q := q) hcf hc
        · rcases hyB with ⟨cb, hcb, rfl⟩
          exact coordCoeff_csPivot_binomTensor (F := F) (q := q) hc hcb) hx


lemma finrank_Z2TwoSided_ge :
    (freeSet q).card + (binomSet q).card + (csSet q).card ≤
      Module.finrank F (Zpd.Z2TwoSided (K := F) (A := Bq F q)) := by
  classical
  let A : Set (Bq F q ⊗[F] Bq F q) :=
    coordTensor (F := F) (q := q) '' ((freeSet q : Finset (Coord q)) : Set (Coord q))
  let B : Set (Bq F q ⊗[F] Bq F q) :=
    binomTensor (F := F) (q := q) '' ((binomSet q : Finset (BinCoord q)) : Set (BinCoord q))
  let C : Set (Bq F q ⊗[F] Bq F q) :=
    csTensor (F := F) (q := q) '' ((csSet q : Finset (Fin q × Fin q × Bool)) :
      Set (Fin q × Fin q × Bool))
  let S1 : Submodule F (Bq F q ⊗[F] Bq F q) := Submodule.span F (A ∪ B)
  let W := Zpd.Z2TwoSided (K := F) (A := Bq F q)
  have hS1_le : S1 ≤ W := by
    change Submodule.span F (A ∪ B) ≤ W
    rw [Submodule.span_le]
    intro y hy
    rcases hy with hyA | hyB
    · rcases hyA with ⟨cf, hcf, rfl⟩
      exact freeTensor_mem_W0 (F := F) (q := q) hcf
    · rcases hyB with ⟨cb, hcb, rfl⟩
      exact binomTensor_mem_W0 (F := F) (q := q) hcb
  have hle : Submodule.span F ((S1 : Set (Bq F q ⊗[F] Bq F q)) ∪ C) ≤ W := by
    rw [Submodule.span_le]
    intro y hy
    rcases hy with hyS | hyC
    · exact hS1_le hyS
    · rcases hyC with ⟨c, hc, rfl⟩
      exact csTensor_mem_W0 (F := F) (q := q) hc
  have hmono := Submodule.finrank_mono hle
  have hfin := finrank_cs_extension_span (F := F) (q := q)
  change Module.finrank F (Submodule.span F ((S1 : Set (Bq F q ⊗[F] Bq F q)) ∪ C))
      ≤ Module.finrank F W at hmono
  rw [hfin] at hmono
  exact hmono


/-! ## Cardinalities of the three families for `q = 2,3,4,5,6` -/

lemma freeSet_card_2 : (freeSet 2).card = 20 := by rfl
lemma freeSet_card_3 : (freeSet 3).card = 99 := by rfl
lemma freeSet_card_4 : (freeSet 4).card = 304 := by rfl
lemma freeSet_card_5 : (freeSet 5).card = 725 := by rfl
lemma freeSet_card_6 : (freeSet 6).card = 1476 := by rfl

lemma binomSet_card_2 : (binomSet 2).card = 4 := by rfl
lemma binomSet_card_3 : (binomSet 3).card = 18 := by rfl
lemma binomSet_card_4 : (binomSet 4).card = 48 := by rfl
lemma binomSet_card_5 : (binomSet 5).card = 100 := by rfl
lemma binomSet_card_6 : (binomSet 6).card = 180 := by rfl

lemma csSet_card_2 : (csSet 2).card = 2 := by rfl
lemma csSet_card_3 : (csSet 3).card = 6 := by rfl
lemma csSet_card_4 : (csSet 4).card = 12 := by rfl
lemma csSet_card_5 : (csSet 5).card = 20 := by rfl
lemma csSet_card_6 : (csSet 6).card = 30 := by rfl

lemma counts_for_small_q (hq : q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 ∨ q = 6) :
    (freeSet q).card + (binomSet q).card + (csSet q).card =
      (q * (q + 1)) ^ 2 - (q + 1) * (2 * q - 1) - 1 := by
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · rw [freeSet_card_2, binomSet_card_2, csSet_card_2]
    norm_num
  · rw [freeSet_card_3, binomSet_card_3, csSet_card_3]
    norm_num
  · rw [freeSet_card_4, binomSet_card_4, csSet_card_4]
    norm_num
  · rw [freeSet_card_5, binomSet_card_5, csSet_card_5]
    norm_num
  · rw [freeSet_card_6, binomSet_card_6, csSet_card_6]
    norm_num

theorem thm_exact_ranks (hq : q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 ∨ q = 6) :
    Module.finrank F (Zpd.Z2TwoSided (K := F) (A := Bq F q)) =
      Module.finrank F (LinearMap.ker
        (Zpd.twoSidedMulMap (K := F) (A := Bq F q))) - 1 := by
  have hq2 : 2 ≤ q := by
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hupper := prop_w0_bound (F := F) (q := q) hq2
  have hlower := finrank_Z2TwoSided_ge (F := F) (q := q)
  have hcount := counts_for_small_q (q := q) hq
  have hrank := (prop_rank_t (F := F) (q := q) hq2).2
  rw [hrank] at hupper
  rw [← hcount] at hupper
  rw [hrank, ← hcount]
  exact le_antisymm hupper hlower

end Bq
end TruncatedCycle
