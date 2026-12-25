import Research.Zpd.Dim7Exact

/-!
# Upper bounds for the Type B and Type C kernel normal forms

This module proves `lem:reciprocal`, the codimension-three exclusion for
`K_B` (`thm:typeB`) and the codimension-two exclusion for `K_C`
(`thm:typeC`) from `papers/zpd-affine-rank-dim7.tex`, completing the
exact-value theorems of the paper.
-/

open Matrix
open scoped Matrix

namespace ZpdDim7Exact

variable {K : Type*} [Field K]

/-! ## The allowed positions for the Type B normal form -/

/-- The five forbidden top-left positions of `K_B`, expressed on `Fin 7`:
a position `(i,j)` is allowed unless it is one of
`(0,0),(1,1),(1,2),(2,1),(2,2)`. -/
def AllowedB (i j : Fin 7) : Prop :=
  ¬ ((i.val = 0 ∧ j.val = 0) ∨ (i.val = 1 ∧ j.val = 1) ∨
    (i.val = 1 ∧ j.val = 2) ∨ (i.val = 2 ∧ j.val = 1) ∨
    (i.val = 2 ∧ j.val = 2))

lemma AllowedB_of_left_ext {i j : Fin 7} (h : 3 ≤ i.val) : AllowedB i j := by
  unfold AllowedB
  intro hbad
  rcases hbad with ⟨h0, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h2, _⟩ | ⟨h2, _⟩ <;> linarith

lemma AllowedB_of_right_ext {i j : Fin 7} (h : 3 ≤ j.val) : AllowedB i j := by
  unfold AllowedB
  intro hbad
  rcases hbad with ⟨_, h0⟩ | ⟨_, h1⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ <;> linarith

lemma AllowedB_comm (i j : Fin 7) : AllowedB i j ↔ AllowedB j i := by
  unfold AllowedB
  simp only [and_comm, or_assoc, or_left_comm, or_comm]

/-- For internal positions (both indices below 3), the allowed positions are
exactly `(0,1),(0,2),(1,0),(2,0)`. -/
lemma allowedB_internal_iff {i j : Fin 7} (hi : i.val < 3) (hj : j.val < 3) :
    AllowedB i j ↔
      (i.val = 0 ∧ (j.val = 1 ∨ j.val = 2)) ∨
        ((i.val = 1 ∨ i.val = 2) ∧ j.val = 0) := by
  unfold AllowedB
  interval_cases i.val <;> interval_cases j.val <;>
    simp only [Fin.val_one, Fin.val_two, true_and, and_true, and_false, or_true,
      or_false, true_or, false_or, not_true_eq_false, not_false_eq_true,
      eq_self_iff_true, iff_self, iff_true, iff_false, Fin.mk_one, Fin.reduceEq]
  all_goals norm_num

/-- The forbidden internal positions are `(0,0)` and the four positions with
both coordinates in `{1,2}`. -/
lemma not_allowedB_internal_iff {i j : Fin 7} (hi : i.val < 3) (hj : j.val < 3) :
    ¬ AllowedB i j ↔
      (i.val = 0 ∧ j.val = 0) ∨
        ((i.val = 1 ∨ i.val = 2) ∧ (j.val = 1 ∨ j.val = 2)) := by
  unfold AllowedB
  interval_cases i.val <;> interval_cases j.val <;>
    simp only [Fin.val_one, Fin.val_two, true_and, and_true, and_false, or_true,
      or_false, true_or, false_or, not_true_eq_false, not_false_eq_true,
      eq_self_iff_true, iff_self, iff_true, iff_false, Fin.mk_one, Fin.reduceEq]
  all_goals norm_num

/-! ## The reciprocal-pair lemma `lem:reciprocal` -/

/-- The two indices of `Fin 3` different from `a`. -/
def otherPair (a : Fin 3) : Fin 3 × Fin 3 :=
  if a = 0 then (1, 2) else if a = 1 then (0, 2) else (0, 1)

lemma otherPair_fst_ne (a : Fin 3) : (otherPair a).1 ≠ a := by
  fin_cases a <;> norm_num [otherPair]

lemma otherPair_snd_ne (a : Fin 3) : (otherPair a).2 ≠ a := by
  fin_cases a <;> norm_num [otherPair]

lemma otherPair_fst_ne_snd (a : Fin 3) : (otherPair a).1 ≠ (otherPair a).2 := by
  fin_cases a <;> norm_num [otherPair]

lemma mem_otherPair {a s : Fin 3} (hs : s ≠ a) :
    s = (otherPair a).1 ∨ s = (otherPair a).2 := by
  fin_cases a <;> fin_cases s <;> simp only [otherPair] at hs ⊢
  all_goals try contradiction
  all_goals try exact Or.inl rfl
  all_goals try exact Or.inr rfl
  all_goals contradiction

/-- The third index different from two distinct indices `a` and `b`. -/
def thirdIndex (a b : Fin 3) : Fin 3 :=
  if a = 0 then (if b = 1 then 2 else 1)
  else if a = 1 then (if b = 0 then 2 else 0)
  else (if b = 0 then 1 else 0)

lemma thirdIndex_ne_left {a b : Fin 3} (hab : a ≠ b) : thirdIndex a b ≠ a := by
  fin_cases a <;> fin_cases b <;> simp only [thirdIndex] at hab ⊢
  all_goals try contradiction
  all_goals norm_num

lemma thirdIndex_ne_right {a b : Fin 3} (hab : a ≠ b) : thirdIndex a b ≠ b := by
  fin_cases a <;> fin_cases b <;> simp only [thirdIndex] at hab ⊢
  all_goals try contradiction
  all_goals norm_num

lemma val_lt_three_ne_zero {v : ℕ} (hv : v < 3) (h0 : v ≠ 0) : v = 1 ∨ v = 2 := by
  interval_cases v <;> simp_all

private lemma no_ext_contradiction (r c : Fin 3 → Fin 7)
    (hr : Function.Injective r) (hc : Function.Injective c)
    (hdiag : ∀ t, AllowedB (r t) (c t))
    (hR : ∀ t, (r t).val < 3) (hC : ∀ t, (c t).val < 3) : False := by
  have hc_zero : ∀ t, (r t).val ≠ 0 → (c t).val = 0 := by
    intro t ht
    have h := (allowedB_internal_iff (hR t) (hC t)).mp (hdiag t)
    rcases h with ⟨hr0, _⟩ | ⟨_, hc0⟩
    · exact absurd hr0 ht
    · exact hc0
  have hne12 : (1 : Fin 3) ≠ 2 := by
    intro h
    have hv := congrArg Fin.val h
    norm_num at hv
  have hne02 : (0 : Fin 3) ≠ 2 := by
    intro h
    have hv := congrArg Fin.val h
    norm_num at hv
  have hne01 : (0 : Fin 3) ≠ 1 := by
    intro h
    have hv := congrArg Fin.val h
    norm_num at hv
  by_cases h0 : (r 0).val = 0
  · have h1 : (r 1).val ≠ 0 := by
      intro h1
      have heq : r 1 = r 0 := Fin.ext (by rw [h1, h0])
      exact hne01 (hr heq).symm
    have h2 : (r 2).val ≠ 0 := by
      intro h2
      have heq : r 2 = r 0 := Fin.ext (by rw [h2, h0])
      exact hne02 (hr heq).symm
    have hc1 : (c 1).val = 0 := hc_zero 1 h1
    have hc2 : (c 2).val = 0 := hc_zero 2 h2
    have heq : c 1 = c 2 := Fin.ext (by rw [hc1, hc2])
    exact hne12 (hc heq)
  · have hc0 : (c 0).val = 0 := hc_zero 0 h0
    by_cases h1 : (r 1).val = 0
    · have h2 : (r 2).val ≠ 0 := by
        intro h2
        have heq : r 1 = r 2 := Fin.ext (by rw [h1, h2])
        exact hne12 (hr heq)
      have hc2 : (c 2).val = 0 := hc_zero 2 h2
      have heq : c 0 = c 2 := Fin.ext (by rw [hc0, hc2])
      exact hne02 (hc heq)
    · have hc1 : (c 1).val = 0 := hc_zero 1 h1
      have heq : c 0 = c 1 := Fin.ext (by rw [hc0, hc1])
      exact hne01 (hc heq)

private lemma one_ext_row_contradiction (r c : Fin 3 → Fin 7)
    (hr : Function.Injective r) (hc : Function.Injective c)
    (hdiag : ∀ t, AllowedB (r t) (c t))
    (hno' : ∀ a b : Fin 3, a ≠ b →
      ¬ (AllowedB (r a) (c b) ∧ AllowedB (r b) (c a)))
    (a : Fin 3) (ha : 3 ≤ (r a).val)
    (hR : ∀ t, t ≠ a → (r t).val < 3)
    (hC : ∀ t, (c t).val < 3) : False := by
  have hforb : ∀ s, s ≠ a → ¬ AllowedB (r s) (c a) := by
    intro s hs hAllowed
    exact hno' a s (Ne.symm hs) ⟨AllowedB_of_left_ext ha, hAllowed⟩
  let b := (otherPair a).1
  let d := (otherPair a).2
  have hbne : b ≠ a := otherPair_fst_ne a
  have hdne : d ≠ a := otherPair_snd_ne a
  have hbd : b ≠ d := otherPair_fst_ne_snd a
  have hba := (not_allowedB_internal_iff (hR b hbne) (hC a)).mp (hforb b hbne)
  have hda := (not_allowedB_internal_iff (hR d hdne) (hC a)).mp (hforb d hdne)
  by_cases hca : (c a).val = 0
  · have hrb : (r b).val = 0 := by
      rcases hba with ⟨hr0, _⟩ | ⟨_, hc12⟩
      · exact hr0
      · exfalso
        rcases hc12 with h1 | h2 <;> linarith
    have hrd : (r d).val = 0 := by
      rcases hda with ⟨hr0, _⟩ | ⟨_, hc12⟩
      · exact hr0
      · exfalso
        rcases hc12 with h1 | h2 <;> linarith
    have heq : r b = r d := Fin.ext (by rw [hrb, hrd])
    exact hbd (hr heq)
  · have hca12 : (c a).val = 1 ∨ (c a).val = 2 :=
      val_lt_three_ne_zero (hC a) hca
    have hrb12 : (r b).val = 1 ∨ (r b).val = 2 := by
      rcases hba with ⟨hr0, hc0⟩ | ⟨hr12, _⟩
      · exact absurd hc0 hca
      · exact hr12
    have hrd12 : (r d).val = 1 ∨ (r d).val = 2 := by
      rcases hda with ⟨hr0, hc0⟩ | ⟨hr12, _⟩
      · exact absurd hc0 hca
      · exact hr12
    have hcb : (c b).val = 0 := by
      have h := (allowedB_internal_iff (hR b hbne) (hC b)).mp (hdiag b)
      rcases h with ⟨hr0, _⟩ | ⟨_, hc0⟩
      · exfalso; rcases hrb12 with h1 | h2 <;> linarith
      · exact hc0
    have hcd : (c d).val = 0 := by
      have h := (allowedB_internal_iff (hR d hdne) (hC d)).mp (hdiag d)
      rcases h with ⟨hr0, _⟩ | ⟨_, hc0⟩
      · exfalso; rcases hrd12 with h1 | h2 <;> linarith
      · exact hc0
    have heq : c b = c d := Fin.ext (by rw [hcb, hcd])
    exact hbd (hc heq)

/-- Lemma `lem:reciprocal`: for three distinct rows and three distinct columns
whose diagonal positions are allowed for `K_B`, some reciprocal pair of cross
positions is also allowed. -/
theorem reciprocal_lemma (r c : Fin 3 → Fin 7)
    (hr : Function.Injective r) (hc : Function.Injective c)
    (hdiag : ∀ t, AllowedB (r t) (c t)) :
    ∃ a b : Fin 3, a ≠ b ∧ AllowedB (r a) (c b) ∧ AllowedB (r b) (c a) := by
  by_contra hno
  have hno' : ∀ a b : Fin 3, a ≠ b →
      ¬ (AllowedB (r a) (c b) ∧ AllowedB (r b) (c a)) := by
    intro a b hab hpair
    exact hno ⟨a, b, hab, hpair.1, hpair.2⟩
  -- No index has both its row and its column external.
  have hno_both : ∀ a : Fin 3, ¬ (3 ≤ (r a).val ∧ 3 ≤ (c a).val) := by
    intro a ⟨hra, hca⟩
    have hs : (otherPair a).1 ≠ a := otherPair_fst_ne a
    exact hno' a (otherPair a).1 (Ne.symm hs)
      ⟨AllowedB_of_left_ext hra, AllowedB_of_right_ext hca⟩
  -- At most one external row and at most one external column.
  have hatmostR : ∀ a b : Fin 3, a ≠ b →
      ¬ (3 ≤ (r a).val ∧ 3 ≤ (r b).val) := by
    intro a b hab ⟨hra, hrb⟩
    exact hno' a b hab
      ⟨AllowedB_of_left_ext hra, AllowedB_of_left_ext hrb⟩
  have hatmostC : ∀ a b : Fin 3, a ≠ b →
      ¬ (3 ≤ (c a).val ∧ 3 ≤ (c b).val) := by
    intro a b hab ⟨hca, hcb⟩
    exact hno' a b hab
      ⟨AllowedB_of_right_ext hcb, AllowedB_of_right_ext hca⟩
  by_cases hER : ∃ a : Fin 3, 3 ≤ (r a).val
  · by_cases hEC : ∃ b : Fin 3, 3 ≤ (c b).val
    · -- Both an external row and an external column occur.
      rcases hER with ⟨a, haR⟩
      rcases hEC with ⟨b, hbC⟩
      have hab : a ≠ b := by
        intro hab
        subst hab
        exact hno_both a ⟨haR, hbC⟩
      let e := thirdIndex a b
      have hea : e ≠ a := thirdIndex_ne_left hab
      have heb : e ≠ b := thirdIndex_ne_right hab
      have hRb : (r b).val < 3 := by
        by_contra hge
        exact hatmostR b a (Ne.symm hab) ⟨Nat.le_of_not_gt hge, haR⟩
      have hRe : (r e).val < 3 := by
        by_contra hge
        exact hatmostR e a hea ⟨Nat.le_of_not_gt hge, haR⟩
      have hCa : (c a).val < 3 := by
        by_contra hge
        exact hatmostC a b hab ⟨Nat.le_of_not_gt hge, hbC⟩
      have hCe : (c e).val < 3 := by
        by_contra hge
        exact hatmostC e b heb ⟨Nat.le_of_not_gt hge, hbC⟩
      have h_ba : ¬ AllowedB (r b) (c a) := by
        intro h
        exact hno' a b hab ⟨AllowedB_of_left_ext haR, h⟩
      have h_ea : ¬ AllowedB (r e) (c a) := by
        intro h
        exact hno' a e (Ne.symm hea) ⟨AllowedB_of_left_ext haR, h⟩
      have h_be : ¬ AllowedB (r b) (c e) := by
        intro h
        exact hno' e b heb
          ⟨AllowedB_of_right_ext hbC, h⟩
      have D_ba := (not_allowedB_internal_iff hRb hCa).mp h_ba
      have D_ea := (not_allowedB_internal_iff hRe hCa).mp h_ea
      have D_be := (not_allowedB_internal_iff hRb hCe).mp h_be
      have De := (allowedB_internal_iff hRe hCe).mp (hdiag e)
      rcases De with ⟨hre0, hce12⟩ | ⟨hre12, hce0⟩
      · -- `r e = 0` and `c e ∈ {1,2}`.
        have hca0 : (c a).val = 0 := by
          rcases D_ea with ⟨_, hc0⟩ | ⟨hre12', _⟩
          · exact hc0
          · exfalso
            rcases hre12' with h1 | h2 <;> linarith
        have hrb0 : (r b).val = 0 := by
          rcases D_ba with ⟨hr0, _⟩ | ⟨_, hca12⟩
          · exact hr0
          · exfalso
            rcases hca12 with h1 | h2 <;> linarith
        have heq : r b = r e := Fin.ext (by rw [hrb0, hre0])
        exact heb (hr heq).symm
      · -- `r e ∈ {1,2}` and `c e = 0`.
        have hca12 : (c a).val = 1 ∨ (c a).val = 2 := by
          rcases D_ea with ⟨hre0, _⟩ | ⟨_, hca12⟩
          · exfalso
            rcases hre12 with h1 | h2 <;> linarith
          · exact hca12
        have hrb12 : (r b).val = 1 ∨ (r b).val = 2 := by
          rcases D_ba with ⟨_, hca0⟩ | ⟨hrb12, _⟩
          · exfalso
            rcases hca12 with h1 | h2 <;> linarith
          · exact hrb12
        have hce12' : (c e).val = 1 ∨ (c e).val = 2 := by
          rcases D_be with ⟨hrb0, _⟩ | ⟨_, hce12⟩
          · exfalso
            rcases hrb12 with h1 | h2 <;> linarith
          · exact hce12
        exfalso
        rcases hce12' with h1 | h2 <;> linarith
    · -- Exactly one external row and no external column.
      rcases hER with ⟨a, haR⟩
      have hCint : ∀ t, (c t).val < 3 := fun t =>
        Nat.lt_of_not_ge (fun h => hEC ⟨t, h⟩)
      have hRother : ∀ t, t ≠ a → (r t).val < 3 := by
        intro t ht
        by_contra hge
        exact hatmostR t a ht ⟨Nat.le_of_not_gt hge, haR⟩
      exact one_ext_row_contradiction r c hr hc hdiag hno' a haR hRother hCint
  · -- Exactly one external column (or none) and no external row.
    by_cases hEC : ∃ b : Fin 3, 3 ≤ (c b).val
    · rcases hEC with ⟨b, hbC⟩
      have hRint : ∀ t, (r t).val < 3 := fun t =>
        Nat.lt_of_not_ge (fun h => hER ⟨t, h⟩)
      have hCother : ∀ t, t ≠ b → (c t).val < 3 := by
        intro t ht
        by_contra hge
        exact hatmostC t b ht ⟨Nat.le_of_not_gt hge, hbC⟩
      have hdiagS : ∀ t, AllowedB (c t) (r t) :=
        fun t => (AllowedB_comm (r t) (c t)).mp (hdiag t)
      have hnoS : ∀ a b : Fin 3, a ≠ b →
          ¬ (AllowedB (c a) (r b) ∧ AllowedB (c b) (r a)) := by
        intro a b hab hpair
        exact hno' b a (Ne.symm hab)
          ⟨(AllowedB_comm (r b) (c a)).mpr hpair.1,
            (AllowedB_comm (r a) (c b)).mpr hpair.2⟩
      exact one_ext_row_contradiction c r hc hr hdiagS hnoS b hbC hCother hRint
    · -- No external row and no external column.
      have hRint : ∀ t, (r t).val < 3 := fun t =>
        Nat.lt_of_not_ge (fun h => hER ⟨t, h⟩)
      have hCint : ∀ t, (c t).val < 3 := fun t =>
        Nat.lt_of_not_ge (fun h => hEC ⟨t, h⟩)
      exact no_ext_contradiction r c hr hc hdiag hRint hCint


end ZpdDim7Exact
