import Research.Zpd.PaperNullstellensatzM2GridDeletion

/-!
# Grid deletion with a retained family of merge directions

The P111 draft `GridDeletion.lean` (repaired and rebuilt in this member
directory) proves the all-directions grid lemma.  This module proves the
stronger retained-family form needed for the row-space deletion theorem:
only collapses indexed by `I` are assumed to have zero push-forward, under
the hypothesis `Fintype.card C < I.card`.
-/

open scoped BigOperators
open Classical

namespace Zpd.PaperM2.Deletion

variable {F : Type*} [Field F]

/-- Orthogonality to a pull-back through one fixed collapse, assuming only
that this collapse has zero push-forward on every fibre. -/
lemma sum_mul_of_pushZero_at {C : Type*} [Fintype C] [DecidableEq C]
    {s : ℕ} {A : (C → Fin (s + 1)) → F} (r : Fin s)
    (hA : ∀ (y : C → Fin s),
      ∑ g ∈ Finset.univ.filter
        (fun g : C → Fin (s + 1) =>
          (fun c : C => gapCollapse s r (g c)) = y), A g = 0)
    (φ : (C → Fin s) → F) :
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
  have hzero : (∑ g ∈ Finset.univ.filter (fun g => Q g = y), A g) = 0 := hA y
  rw [hzero, zero_mul]

/-- Retained-family grid deletion.  If fewer coordinates than retained merge
directions are present and every retained collapsed push-forward vanishes,
then the grid function itself vanishes.  The proof expands point indicators
in the constant/step basis.  A basis product uses at most `Fintype.card C`
step directions, so some `r ∈ I` is unused and the product factors through
the `r`-collapse. -/
theorem eq_zero_of_pushZero_retained {C : Type*} [Fintype C] [DecidableEq C]
    {s : ℕ} (I : Finset (Fin s)) (hcs : Fintype.card C < I.card)
    {A : (C → Fin (s + 1)) → F}
    (hA : ∀ (r : Fin s), r ∈ I → ∀ (y : C → Fin s),
      ∑ g ∈ Finset.univ.filter
        (fun g : C → Fin (s + 1) =>
          (fun c : C => gapCollapse s r (g c)) = y), A g = 0) :
    A = 0 := by
  have hIpos : 0 < I.card := lt_of_le_of_lt (Nat.zero_le _) hcs
  obtain ⟨r0, _hr0I⟩ := Finset.card_pos.mp hIpos
  funext g0
  have horth : ∀ f : C → Option (Fin s),
      ∑ g : C → Fin (s + 1),
        A g * (∏ c : C, beta F s (f c) (g c)) = 0 := by
    intro f
    let usedFun : C → Fin s := fun c => (f c).getD r0
    let img : Finset (Fin s) := Finset.univ.image usedFun
    have himg : img.card ≤ Fintype.card C := by
      simpa [img] using Finset.card_image_le (s := Finset.univ) (f := usedFun)
    have hcard : img.card < I.card := lt_of_le_of_lt himg hcs
    have hex : ∃ r ∈ I, r ∉ img := by
      by_contra h
      have hsub : I ⊆ img := by
        intro r hrI
        by_contra hrimg
        exact h ⟨r, hrI, hrimg⟩
      have hle := Finset.card_le_card hsub
      exact (not_lt_of_ge hle) hcard
    obtain ⟨r, hrI, hr⟩ := hex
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
      _ = 0 := sum_mul_of_pushZero_at r (hA r hrI) φ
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

/-- Contrapositive of retained deletion: a nonzero grid function has a
nonzero collapsed push-forward in at least one retained direction. -/
theorem exists_pushNonzero_of_ne_zero_retained {C : Type*} [Fintype C]
    [DecidableEq C] {s : ℕ} (I : Finset (Fin s))
    (hcs : Fintype.card C < I.card) {A : (C → Fin (s + 1)) → F}
    (hA0 : A ≠ 0) :
    ∃ r ∈ I, ∃ y : C → Fin s,
      ∑ g ∈ Finset.univ.filter
        (fun g : C → Fin (s + 1) =>
          (fun c : C => gapCollapse s r (g c)) = y), A g ≠ 0 := by
  by_contra h
  apply hA0
  apply eq_zero_of_pushZero_retained I hcs
  intro r hrI y
  by_contra hne
  exact h ⟨r, hrI, y, hne⟩

/-- The retained theorem specializes to the original all-directions grid
lemma when `I = Finset.univ`. -/
theorem eq_zero_of_pushZero_retained_univ {C : Type*} [Fintype C]
    [DecidableEq C] {s : ℕ} (hcs : Fintype.card C < s)
    {A : (C → Fin (s + 1)) → F}
    (hA : ∀ (r : Fin s) (y : C → Fin s),
      ∑ g ∈ Finset.univ.filter
        (fun g : C → Fin (s + 1) =>
          (fun c : C => gapCollapse s r (g c)) = y), A g = 0) :
    A = 0 := by
  apply eq_zero_of_pushZero_retained (Finset.univ : Finset (Fin s))
    (by simpa using hcs)
  intro r _hr y
  exact hA r y

end Zpd.PaperM2.Deletion
