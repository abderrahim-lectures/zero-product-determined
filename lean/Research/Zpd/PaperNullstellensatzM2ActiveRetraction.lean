import Research.Zpd.PaperNullstellensatzM2Coarsening

/-!
# Retraction of active detected graphs

A two-label tail lift has a projection on staircase label sets.  This module
isolates the general graph fact used by that lift.  A detected active path in
the larger coefficient vector retracts to an active path in the smaller one:
project every vertex, enlarge its old part to the prescribed size, and use
monotonicity of detection.  No matrix or field-specific argument is needed.
-/

open scoped BigOperators
open Classical

namespace Zpd.PaperM2.PartitionKernel

variable {m n u : ℕ} {F : Type*} [Field F]
variable {α : Equiv.Perm (Fin m) → F} {β : Equiv.Perm (Fin n) → F}

/-- The set-level interface for retracting detected active graphs.  `lift` is
used only for the two endpoints; `proj` is applied to every path vertex. -/
structure ActiveRetraction (α : Equiv.Perm (Fin m) → F)
    (β : Equiv.Perm (Fin n) → F) (u : ℕ) where
  /-- Project a set of new labels to old labels. -/
  proj : Finset (Fin n) → Finset (Fin m)
  /-- Lift an old set, with one extra label, for the path endpoints. -/
  lift : Finset (Fin m) → Finset (Fin n)
  /-- Projection preserves inclusions. -/
  proj_mono : ∀ A B : Finset (Fin n), A ⊆ B → proj A ⊆ proj B
  /-- Projection undoes endpoint lifting. -/
  proj_lift : ∀ T : Finset (Fin m), proj (lift T) = T
  /-- Lifting adds exactly one label to a `u`-set. -/
  card_lift : ∀ T : Finset (Fin m), T.card = u → (lift T).card = u + 1
  /-- Detection of an old set lifts to detection of its endpoint lift. -/
  detected_lift : ∀ T : Finset (Fin m), Detected α T → Detected β (lift T)
  /-- Every detected new set has detected old projection. -/
  detected_proj : ∀ W : Finset (Fin n), Detected β W → Detected α (proj W)
  /-- Projection of a `(u+1)`-set has at most `u` old labels. -/
  card_proj_le : ∀ W : Finset (Fin n), W.card = u + 1 → (proj W).card ≤ u

/-- Choose a `u`-set enlarging every projected set, and retract an active path.
The enlargement is harmless: an old projected edge intersection remains a
detected subset of the intersection of the two enlarged sets. -/
theorem activeConnected_of_retraction (hu : u ≤ m)
    (R : ActiveRetraction α β u) (hconn : ActiveConnected β (u + 1)) :
    ActiveConnected α u := by
  have hex : ∀ W : Finset (Fin n), (R.proj W).card ≤ u →
      ∃ X : Finset (Fin m), R.proj W ⊆ X ∧ X.card = u := by
    intro W hW
    obtain ⟨X, hWX, _hXuniv, hXcard⟩ :=
      Finset.exists_subsuperset_card_eq (s := R.proj W) (t := Finset.univ) (n := u)
        (Finset.subset_univ _) hW (by simpa using hu)
    exact ⟨X, hWX, hXcard⟩
  let enlarge : Finset (Fin n) → Finset (Fin m) := fun W =>
    if h : (R.proj W).card ≤ u then Classical.choose (hex W h) else R.proj W
  have henlarge : ∀ W : Finset (Fin n), (R.proj W).card ≤ u →
      R.proj W ⊆ enlarge W ∧ (enlarge W).card = u := by
    intro W hW
    simp only [enlarge, dif_pos hW]
    exact Classical.choose_spec (hex W hW)
  have hstep : ∀ W V : Finset (Fin n), ActiveStep β (u + 1) W V →
      ActiveStep α u (enlarge W) (enlarge V) := by
    intro W V hWV
    have hWle : (R.proj W).card ≤ u := R.card_proj_le W hWV.card_source
    have hVle : (R.proj V).card ≤ u := R.card_proj_le V hWV.card_target
    obtain ⟨hWsub, hWcard⟩ := henlarge W hWle
    obtain ⟨hVsub, hVcard⟩ := henlarge V hVle
    have hIdet : Detected α (R.proj (W ∩ V)) :=
      R.detected_proj (W ∩ V) hWV.detected_inter
    have hIsub : R.proj (W ∩ V) ⊆ enlarge W ∩ enlarge V := by
      apply Finset.subset_inter
      · exact (R.proj_mono (W ∩ V) W Finset.inter_subset_left).trans hWsub
      · exact (R.proj_mono (W ∩ V) V Finset.inter_subset_right).trans hVsub
    exact
      { card_source := hWcard
        card_target := hVcard
        detected_source := Detected.mono hWsub (R.detected_proj W hWV.detected_source)
        detected_target := Detected.mono hVsub (R.detected_proj V hWV.detected_target)
        detected_inter := Detected.mono hIsub hIdet }
  have hmap : ∀ W V : Finset (Fin n),
      Relation.ReflTransGen (ActiveStep β (u + 1)) W V →
      Relation.ReflTransGen (ActiveStep α u) (enlarge W) (enlarge V) := by
    intro W V hpath
    induction hpath using Relation.ReflTransGen.head_induction_on with
    | refl => exact Relation.ReflTransGen.refl
    | @head A C hAC hCV ih =>
        exact (Relation.ReflTransGen.single (hstep A C hAC)).trans ih
  intro T V hTcard hVcard hTdet hVdet
  have hpath := hconn (R.lift T) (R.lift V) (R.card_lift T hTcard)
    (R.card_lift V hVcard) (R.detected_lift T hTdet) (R.detected_lift V hVdet)
  have hmapped := hmap (R.lift T) (R.lift V) hpath
  have hTeq : enlarge (R.lift T) = T := by
    obtain ⟨hsub, hcard⟩ := henlarge (R.lift T) (by rw [R.proj_lift, hTcard])
    rw [R.proj_lift] at hsub
    exact (Finset.eq_of_subset_of_card_le hsub (by rw [hTcard, hcard])).symm
  have hVeq : enlarge (R.lift V) = V := by
    obtain ⟨hsub, hcard⟩ := henlarge (R.lift V) (by rw [R.proj_lift, hVcard])
    rw [R.proj_lift] at hsub
    exact (Finset.eq_of_subset_of_card_le hsub (by rw [hVcard, hcard])).symm
  rwa [hTeq, hVeq] at hmapped

end Zpd.PaperM2.PartitionKernel
