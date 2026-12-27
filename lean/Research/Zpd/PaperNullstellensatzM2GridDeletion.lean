import Mathlib

/-!
# Finite grid deletion lemma for staircase partitions

This module proves the finite-dimensional hyperplane-tensor spanning lemma
underlying the P106 row-space deletion theorem in the special case where all
immediate lower faces are used.

Main result `eq_zero_of_pushZero`: let `C` be a finite set with `|C| < s`, and
let `A : (C → Fin (s + 1)) → F` be a scalar function on gap grids.  If for
every `r : Fin s` the push-forward of `A` under the coordinatewise collapse
of gap values `r` and `r + 1` is zero, then `A = 0`.

The proof uses the explicit spanning family of `Fin (s + 1) → F` consisting of
the constant function `1` and the step functions `1_{k > j}` (`j : Fin s`).
Any product of at most `|C| < s` such functions omits one step direction, hence
factors through one of the collapses.  Therefore the pull-back functions from
all collapses span all functions on `C → Fin (s + 1)`.
-/

open scoped BigOperators
open Classical

namespace Zpd.PaperM2.Deletion

variable {F : Type*} [Field F]

/-! ## Gap collapse and the explicit spanning family -/

/-- Collapse the two adjacent gap values `r` and `r + 1` among `Fin (s + 1)`
to the single value `r : Fin s`. -/
def gapCollapse (s : ℕ) (r : Fin s) (k : Fin (s + 1)) : Fin s :=
  if hk : k.val ≤ r.val then
    ⟨k.val, Nat.lt_of_le_of_lt hk r.isLt⟩
  else
    ⟨k.val - 1, by have hklt := k.isLt; have hr := r.isLt; omega⟩

lemma gapCollapse_val (s : ℕ) (r : Fin s) (k : Fin (s + 1)) :
    (gapCollapse s r k).val =
      if k.val ≤ r.val then k.val else k.val - 1 := by
  unfold gapCollapse
  split_ifs with hk <;> rfl

lemma gapCollapse_surjective (s : ℕ) (r : Fin s) :
    Function.Surjective (gapCollapse s r) := by
  intro q
  by_cases h : q.val ≤ r.val
  · refine ⟨⟨q.val, Nat.lt_succ_of_lt q.isLt⟩, ?_⟩
    apply Fin.ext
    rw [gapCollapse_val]
    simp only [h, if_true]
  · refine ⟨⟨q.val + 1, Nat.succ_lt_succ q.isLt⟩, ?_⟩
    apply Fin.ext
    have h' : ¬ (q.val + 1 ≤ r.val) := by omega
    rw [gapCollapse_val]
    simp only [h', if_false]
    exact Nat.add_sub_cancel q.val 1

/-- Constant basis vector on `Fin (s + 1)`. -/
def betaConst (F : Type*) [Field F] (s : ℕ) : Fin (s + 1) → F := fun _ => 1

/-- Step basis vector `1_{k > j}` on `Fin (s + 1)`. -/
def betaStep (F : Type*) [Field F] (s : ℕ) (j : Fin s) : Fin (s + 1) → F :=
  fun k => if j.val < k.val then (1 : F) else 0

/-- The `(s + 1)`-element spanning family, indexed by `Option (Fin s)`. -/
def beta (F : Type*) [Field F] (s : ℕ) : Option (Fin s) → Fin (s + 1) → F
  | none => betaConst F s
  | some j => betaStep F s j

lemma beta_const_on_collapse (s : ℕ) (r : Fin s) (o : Option (Fin s))
    (ho : ∀ j : Fin s, o = some j → j ≠ r) :
    ∀ k k' : Fin (s + 1), gapCollapse s r k = gapCollapse s r k' →
      beta F s o k = beta F s o k' := by
  cases o with
  | none =>
      intro k k' _
      rfl
  | some j =>
      intro k k' h
      have hjr : j ≠ r := ho j rfl
      have hjrval : j.val ≠ r.val := fun hh => hjr (Fin.ext hh)
      have hval : (gapCollapse s r k).val = (gapCollapse s r k').val :=
        congrArg Fin.val h
      rw [gapCollapse_val, gapCollapse_val] at hval
      have hcomp : (j.val < k.val) ↔ (j.val < k'.val) := by
        by_cases hk : k.val ≤ r.val <;> by_cases hk' : k'.val ≤ r.val
        · simp only [hk, hk', if_true] at hval
          constructor <;> intro hlt <;> omega
        · simp only [hk, hk', if_true, if_false] at hval
          constructor <;> intro hlt <;> omega
        · simp only [hk, hk', if_false, if_true] at hval
          constructor <;> intro hlt <;> omega
        · simp only [hk, hk', if_false] at hval
          constructor <;> intro hlt <;> omega
      simp only [beta, betaStep]
      by_cases h1 : j.val < k.val
      · have h2 : j.val < k'.val := hcomp.mp h1
        rw [if_pos h1, if_pos h2]
      · have h2 : ¬ j.val < k'.val := fun h2 => h1 (hcomp.mpr h2)
        rw [if_neg h1, if_neg h2]

lemma beta_factors_collapse (s : ℕ) (r : Fin s) (o : Option (Fin s))
    (ho : ∀ j : Fin s, o = some j → j ≠ r) :
    ∃ h' : Fin s → F, ∀ k : Fin (s + 1), h' (gapCollapse s r k) = beta F s o k := by
  have hsurj := gapCollapse_surjective s r
  have hconst := beta_const_on_collapse (F := F) s r o ho
  refine ⟨fun q => beta F s o (Function.surjInv hsurj q), ?_⟩
  intro k
  apply hconst
  exact Function.surjInv_eq hsurj (gapCollapse s r k)

/-! ## Spanning of `Fin (s + 1) → F` by `beta` -/

/-- Sum of the step functions over an adjacent index increase. -/
lemma sum_betaStep_succ (s : ℕ) (c : Fin s → F) (j : Fin s) :
    (∑ i : Fin s, c i * betaStep F s i j.succ) =
      (∑ i : Fin s, c i * betaStep F s i j.castSucc) + c j := by
  have hwj_s : betaStep F s j j.succ = 1 := by
    unfold betaStep
    simp only [Fin.val_succ, Nat.lt_succ_self, if_true]
  have hwj_c : betaStep F s j j.castSucc = 0 := by
    unfold betaStep
    simp only [Fin.val_castSucc, lt_irrefl, if_false]
  have hwi : ∀ i : Fin s, i ≠ j → betaStep F s i j.succ = betaStep F s i j.castSucc := by
    intro i hij
    have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
    unfold betaStep
    simp only [Fin.val_succ, Fin.val_castSucc]
    have hcomp : (i.val < j.val) ↔ (i.val < j.val + 1) := by
      constructor <;> intro h <;> omega
    by_cases h1 : i.val < j.val
    · have h2 : i.val < j.val + 1 := hcomp.mp h1
      rw [if_pos h2, if_pos h1]
    · have h2 : ¬ i.val < j.val + 1 := fun h => h1 (hcomp.mpr h)
      rw [if_neg h2, if_neg h1]
  have h1 := Finset.add_sum_erase (s := Finset.univ)
    (f := fun i : Fin s => c i * betaStep F s i j.succ) (Finset.mem_univ j)
  have h2 := Finset.add_sum_erase (s := Finset.univ)
    (f := fun i : Fin s => c i * betaStep F s i j.castSucc) (Finset.mem_univ j)
  rw [← h1, ← h2]
  rw [hwj_s, hwj_c]
  have hsum : (∑ i ∈ Finset.univ.erase j, c i * betaStep F s i j.succ) =
      ∑ i ∈ Finset.univ.erase j, c i * betaStep F s i j.castSucc := by
    apply Finset.sum_congr rfl
    intro i hi
    have hij : i ≠ j := (Finset.mem_erase.mp hi).1
    rw [hwi i hij]
  rw [hsum]
  ring

/-- Explicit expansion of a function on `Fin (s + 1)` in the `beta` family. -/
lemma fin_expansion (s : ℕ) (f : Fin (s + 1) → F) :
    f = f (0 : Fin (s + 1)) • betaConst F s +
      ∑ j : Fin s, (f j.succ - f j.castSucc) • betaStep F s j := by
  funext k
  simp only [Pi.add_apply, Pi.smul_apply, Fintype.sum_apply, smul_eq_mul, betaConst]
  induction k using Fin.induction with
  | zero =>
      have hz : (∑ j : Fin s, (f j.succ - f j.castSucc) * betaStep F s j
          (0 : Fin (s + 1))) = 0 := by
        apply Finset.sum_eq_zero
        intro j _
        have hbeta : betaStep F s j (0 : Fin (s + 1)) = 0 := by
          unfold betaStep
          simp only [Fin.val_zero, Nat.not_lt_zero, if_false]
        rw [hbeta, mul_zero]
      rw [hz, add_zero]
      ring
  | succ j ih =>
      have hstep := sum_betaStep_succ s
        (fun i : Fin s => f i.succ - f i.castSucc) j
      change f j.succ = f (0 : Fin (s + 1)) * 1 +
        ∑ i : Fin s, (f i.succ - f i.castSucc) * betaStep F s i j.succ
      rw [hstep]
      have ih' : f j.castSucc = f (0 : Fin (s + 1)) * 1 +
          ∑ i : Fin s, (f i.succ - f i.castSucc) * betaStep F s i j.castSucc := ih
      rw [← add_assoc, ← ih']
      ring

/-- Every scalar function on `Fin (s + 1)` is a linear combination of `beta`. -/
lemma beta_span_fin (s : ℕ) (f : Fin (s + 1) → F) :
    ∃ c : Option (Fin s) → F, f = ∑ o : Option (Fin s), c o • beta F s o := by
  refine ⟨fun o => match o with
    | none => f (0 : Fin (s + 1))
    | some j => f j.succ - f j.castSucc, ?_⟩
  conv_lhs => rw [fin_expansion s f]
  simp only [Fintype.sum_option, beta]

/-! ## Product spanning and push-forward annihilation -/

/-- Coefficients of a delta function at one point in the `beta` family. -/
noncomputable def deltaCoeff (F : Type*) [Field F] (s : ℕ) (a : Fin (s + 1)) : Option (Fin s) → F :=
  Classical.choose (beta_span_fin (F := F) s (fun k => if k = a then (1 : F) else 0))

lemma deltaCoeff_spec (s : ℕ) (a : Fin (s + 1)) :
    (fun k : Fin (s + 1) => if k = a then (1 : F) else 0) =
      ∑ o : Option (Fin s), deltaCoeff F s a o • beta F s o :=
  Classical.choose_spec (beta_span_fin (F := F) s (fun k => if k = a then (1 : F) else 0))

/-- Expansion of a point indicator on `C → Fin (s + 1)` into basis products. -/
lemma delta_eq_sum_beta_products {C : Type*} [Fintype C] [DecidableEq C]
    (s : ℕ) (a : C → Fin (s + 1)) :
    (fun g : C → Fin (s + 1) => if g = a then (1 : F) else 0) =
      ∑ f : C → Option (Fin s),
        (∏ c : C, deltaCoeff F s (a c) (f c)) •
          (fun g : C → Fin (s + 1) => ∏ c : C, beta F s (f c) (g c)) := by
  funext g
  have hterm : ∀ c : C,
      (∑ o : Option (Fin s), deltaCoeff F s (a c) o * beta F s o (g c)) =
        if g c = a c then (1 : F) else 0 := by
    intro c
    have hspec := congrFun (deltaCoeff_spec (F := F) s (a c)) (g c)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hspec
    exact hspec.symm
  have hprod_indicator : (∏ c : C, (if g c = a c then (1 : F) else 0)) =
      if g = a then (1 : F) else 0 := by
    by_cases hg : g = a
    · rw [if_pos hg]
      subst hg
      apply Finset.prod_eq_one
      intro c _
      rw [if_pos rfl]
    · rw [if_neg hg]
      obtain ⟨c0, hc0⟩ : ∃ c : C, g c ≠ a c := by
        by_contra h
        push_neg at h
        exact hg (funext h)
      exact Finset.prod_eq_zero (Finset.mem_univ c0) (by rw [if_neg hc0])
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  calc
    (if g = a then (1 : F) else 0)
        = ∏ c : C, (if g c = a c then (1 : F) else 0) := hprod_indicator.symm
    _ = ∏ c : C, (∑ o : Option (Fin s), deltaCoeff F s (a c) o * beta F s o (g c)) := by
          apply Finset.prod_congr rfl
          intro c _
          exact (hterm c).symm
    _ = ∑ f : C → Option (Fin s),
          ∏ c : C, deltaCoeff F s (a c) (f c) * beta F s (f c) (g c) :=
          Fintype.prod_sum _
    _ = ∑ f : C → Option (Fin s),
          (∏ c : C, deltaCoeff F s (a c) (f c)) *
            (∏ c : C, beta F s (f c) (g c)) := by
          apply Finset.sum_congr rfl
          intro f _
          exact Finset.prod_mul_distrib

/-- Orthogonality to a pull-back function when all push-forward sums vanish. -/
lemma sum_mul_of_pushZero {C : Type*} [Fintype C] [DecidableEq C]
    {s : ℕ} {A : (C → Fin (s + 1)) → F}
    (hA : ∀ (r : Fin s) (y : C → Fin s),
      ∑ g ∈ Finset.univ.filter
        (fun g : C → Fin (s + 1) =>
          (fun c : C => gapCollapse s r (g c)) = y), A g = 0)
    (r : Fin s) (φ : (C → Fin s) → F) :
    ∑ g : C → Fin (s + 1), A g * φ (fun c => gapCollapse s r (g c)) = 0 := by
  let Q : (C → Fin (s + 1)) → (C → Fin s) :=
    fun g c => gapCollapse s r (g c)
  have hfib := Finset.sum_fiberwise_of_maps_to
    (s := Finset.univ) (t := Finset.univ) (g := Q)
    (f := fun g => A g * φ (Q g)) (fun _ _ => Finset.mem_univ _)
  rw [← hfib]
  apply Finset.sum_eq_zero
  intro y _
  have hinside :
      (∑ g ∈ Finset.univ.filter (fun g => Q g = y), A g * φ (Q g)) =
        (∑ g ∈ Finset.univ.filter (fun g => Q g = y), A g) * φ y := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro g hg
    have hgy : Q g = y := (Finset.mem_filter.mp hg).2
    rw [hgy]
  rw [hinside]
  have hzero : (∑ g ∈ Finset.univ.filter (fun g => Q g = y), A g) = 0 := hA r y
  rw [hzero, zero_mul]

/-- Main grid deletion lemma: a function on gap grids whose every collapsed
push-forward vanishes is zero, provided the number of coordinates is strictly
less than the number `s` of merge directions. -/
theorem eq_zero_of_pushZero {C : Type*} [Fintype C] [DecidableEq C]
    {s : ℕ} (hcs : Fintype.card C < s)
    {A : (C → Fin (s + 1)) → F}
    (hA : ∀ (r : Fin s) (y : C → Fin s),
      ∑ g ∈ Finset.univ.filter
        (fun g : C → Fin (s + 1) =>
          (fun c : C => gapCollapse s r (g c)) = y), A g = 0) :
    A = 0 := by
  funext g0
  have horth : ∀ f : C → Option (Fin s),
      ∑ g : C → Fin (s + 1),
        A g * (∏ c : C, beta F s (f c) (g c)) = 0 := by
    intro f
    have hs : 0 < s := Nat.lt_of_le_of_lt (Nat.zero_le _) hcs
    let r0 : Fin s := ⟨0, hs⟩
    let usedFun : C → Fin s := fun c => (f c).getD r0
    let img : Finset (Fin s) := Finset.univ.image usedFun
    have hcard : img.card < (Finset.univ : Finset (Fin s)).card := by
      have himg : img.card ≤ Fintype.card C := by
        simpa [img] using Finset.card_image_le (s := Finset.univ) (f := usedFun)
      have huniv : (Finset.univ : Finset (Fin s)).card = s := by
        simp only [Finset.card_univ, Fintype.card_fin]
      rw [huniv]
      exact Nat.lt_of_le_of_lt himg hcs
    have hex : ∃ r : Fin s, r ∉ img := by
      by_contra h
      push_neg at h
      have hu : img = Finset.univ := Finset.eq_univ_of_forall h
      rw [hu] at hcard
      exact lt_irrefl _ hcard
    obtain ⟨r, hr⟩ := hex
    have hnot : ∀ c : C, ∀ j : Fin s, f c = some j → j ≠ r := by
      intro c j hfj hj
      apply hr
      rw [← hj]
      apply Finset.mem_image.mpr
      refine ⟨c, Finset.mem_univ c, ?_⟩
      simp only [usedFun, hfj, Option.getD_some]
    choose hquot hquot_spec using fun c : C =>
      beta_factors_collapse (F := F) s r (f c) (hnot c)
    let φ : (C → Fin s) → F := fun y => ∏ c : C, hquot c (y c)
    have hP : (fun g : C → Fin (s + 1) => ∏ c : C, beta F s (f c) (g c)) =
        fun g : C → Fin (s + 1) => φ (fun c => gapCollapse s r (g c)) := by
      funext g
      simp only [φ]
      apply Finset.prod_congr rfl
      intro c _
      exact (hquot_spec c (g c)).symm
    calc
      (∑ g : C → Fin (s + 1), A g * (∏ c : C, beta F s (f c) (g c))) =
          ∑ g : C → Fin (s + 1), A g * φ (fun c => gapCollapse s r (g c)) := by
        apply Finset.sum_congr rfl
        intro g _
        rw [congrFun hP g]
      _ = 0 := sum_mul_of_pushZero hA r φ
  have hDelta := delta_eq_sum_beta_products (F := F) (C := C) s g0
  have hAg0 : A g0 =
      ∑ g : C → Fin (s + 1), A g * (if g = g0 then (1 : F) else 0) := by
    rw [Finset.sum_eq_single g0]
    · simp only [if_true, mul_one]
    · intro g _ hg
      simp only [if_neg hg, mul_zero]
    · intro h
      exact absurd (Finset.mem_univ g0) h
  rw [hAg0]
  have hfun : (fun g : C → Fin (s + 1) => A g * (if g = g0 then (1 : F) else 0)) =
      fun g : C → Fin (s + 1) => A g *
        (∑ f : C → Option (Fin s),
          (∏ c : C, deltaCoeff F s (g0 c) (f c)) *
            (∏ c : C, beta F s (f c) (g c))) := by
    funext g
    have hd := congrFun hDelta g
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hd
    rw [hd]
  rw [hfun]
  calc
    (∑ g : C → Fin (s + 1), A g *
        (∑ f : C → Option (Fin s),
          (∏ c : C, deltaCoeff F s (g0 c) (f c)) *
            (∏ c : C, beta F s (f c) (g c))))
        = ∑ g : C → Fin (s + 1), ∑ f : C → Option (Fin s),
            A g * ((∏ c : C, deltaCoeff F s (g0 c) (f c)) *
              (∏ c : C, beta F s (f c) (g c))) := by
          apply Finset.sum_congr rfl
          intro g _
          rw [Finset.mul_sum]
    _ = ∑ f : C → Option (Fin s), ∑ g : C → Fin (s + 1),
            A g * ((∏ c : C, deltaCoeff F s (g0 c) (f c)) *
              (∏ c : C, beta F s (f c) (g c))) := Finset.sum_comm
    _ = ∑ f : C → Option (Fin s),
            (∏ c : C, deltaCoeff F s (g0 c) (f c)) *
              (∑ g : C → Fin (s + 1), A g * (∏ c : C, beta F s (f c) (g c))) := by
          apply Finset.sum_congr rfl
          intro f _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro g _
          ring
    _ = 0 := by
          apply Finset.sum_eq_zero
          intro f _
          rw [horth f, mul_zero]

end Zpd.PaperM2.Deletion
