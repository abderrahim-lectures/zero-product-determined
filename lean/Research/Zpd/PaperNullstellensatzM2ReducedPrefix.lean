import Research.Zpd.PaperNullstellensatzM2SupportSurgery
import Research.Zpd.PaperNullstellensatzM2SupportedParityPath

/-!
# Singleton prefix separators for support-reduced vectors

A staircase block relation holds on a retained set exactly when its singleton
block relations hold at every retained label.  Since detection is upward
closed, every balanced undetected separator therefore supplies an undetected
singleton separator.  This file records the resulting exact consequence of
`MiddleSupportReduced`.
-/

open scoped BigOperators
open Classical

namespace Zpd.PaperM2.SupportSurgery

open Zpd.PaperM2.PartitionKernel

variable {m q : ℕ} {F : Type*} [Field F]

/-- The `U`-block relation is the conjunction of the singleton block
relations at the labels in `U`. -/
lemma sameBlock_iff_forall_singleton {U : Finset (Fin m)}
    {σ τ : Equiv.Perm (Fin m)} :
    SameBlock U σ τ ↔ ∀ x ∈ U, SameBlock {x} σ τ := by
  constructor
  · intro h x hx
    exact sameBlock_of_subset (Finset.singleton_subset_iff.mpr hx) h
  · intro h
    apply sameBlock_iff_blockKey.mpr
    funext j
    unfold before
    congr 1
    ext x
    simp only [Finset.mem_filter]
    by_cases hx : x ∈ U
    · have hb := congrFun (sameBlock_iff_blockKey.mp (h x hx)) j
      rw [before_singleton, before_singleton] at hb
      have hcmp : (σ.symm x).val < (σ.symm j).val ↔
          (τ.symm x).val < (τ.symm j).val := by
        by_cases hσ : (σ.symm x).val < (σ.symm j).val
        · have hτ : (τ.symm x).val < (τ.symm j).val := by
            by_contra hτ
            simp only [hσ, hτ, ite_true, ite_false, one_ne_zero] at hb
          exact iff_of_true hσ hτ
        · have hτ : ¬ (τ.symm x).val < (τ.symm j).val := by
            intro hτ
            simp only [hσ, hτ, ite_false, ite_true, zero_ne_one] at hb
          exact iff_of_false hσ hτ
      simp only [hx, true_and, hcmp]
    · simp only [hx, false_and]

/-- An undetected set contains an undetected singleton separator whenever it
separates the two given words. -/
lemma exists_undetected_singleton_of_not_sameBlock
    {f : Equiv.Perm (Fin m) → F} {U : Finset (Fin m)}
    {σ τ : Equiv.Perm (Fin m)}
    (hU : ¬ Detected f U) (hsep : ¬ SameBlock U σ τ) :
    ∃ x ∈ U, ¬ Detected f {x} ∧ ¬ SameBlock {x} σ τ := by
  have hnot : ¬ ∀ x ∈ U, SameBlock {x} σ τ := by
    intro hall
    exact hsep (sameBlock_iff_forall_singleton.mpr hall)
  push Not at hnot
  obtain ⟨x, hxU, hxsep⟩ := hnot
  refine ⟨x, hxU, ?_, hxsep⟩
  intro hxdet
  exact hU (Detected.mono (Finset.singleton_subset_iff.mpr hxU) hxdet)

/-- Every two distinct words in the support of a middle-support-reduced
vector have an undetected singleton separator lying in an undetected balanced
set. -/
theorem exists_undetected_singleton_of_middleSupportReduced
    {f : Equiv.Perm (Fin (2 * q)) → F}
    (hred : MiddleSupportReduced f q) {σ τ : Equiv.Perm (Fin (2 * q))}
    (hσ : f σ ≠ 0) (hτ : f τ ≠ 0) (hστ : σ ≠ τ) :
    ∃ x : Fin (2 * q), ¬ Detected f {x} ∧ ¬ SameBlock {x} σ τ ∧
      ∃ U : Finset (Fin (2 * q)), U.card = q ∧ ¬ Detected f U ∧ x ∈ U := by
  obtain ⟨U, hUcard, hUdet, hsep⟩ := hred σ τ hσ hτ hστ
  obtain ⟨x, hxU, hxdet, hxsep⟩ :=
    exists_undetected_singleton_of_not_sameBlock hUdet hsep
  exact ⟨x, hxdet, hxsep, U, hUcard, hUdet, hxU⟩


/-- If every middle set containing a fixed label is detected, then the middle
graph is connected.  Each detected vertex first inserts the label by one
exchange, and the vertices containing the label form a connected Johnson
graph. -/
theorem middleConnected_of_detected_of_mem
    {f : Equiv.Perm (Fin m) → F} (x : Fin m) (hq : 1 ≤ q)
    (hdet : ∀ U : Finset (Fin m), U.card = q → x ∈ U → Detected f U) :
    MiddleConnected f q (q + 1) := by
  have toHub : ∀ T : Finset (Fin m), T.card = q → Detected f T →
      ∃ S : Finset (Fin m), S.card = q ∧ x ∈ S ∧
        Relation.ReflTransGen (MiddleStep f q (q + 1)) T S := by
    intro T hTcard hTdet
    by_cases hxT : x ∈ T
    · exact ⟨T, hTcard, hxT, Relation.ReflTransGen.refl⟩
    · have hqpos : 0 < q := by omega
      have hTpos : 0 < T.card := by omega
      obtain ⟨a, haT⟩ := Finset.card_pos.mp hTpos
      let S := insert x (T.erase a)
      have hcard : CardStep q (q + 1) T S :=
        cardStep_erase_insert haT hxT hTcard (Nat.le_refl (q + 1))
      have hxS : x ∈ S := Finset.mem_insert_self x (T.erase a)
      have hSdet : Detected f S := hdet S hcard.2.1 hxS
      have hstep : MiddleStep f q (q + 1) T S :=
        ⟨hTcard, hcard.2.1, hTdet, hSdet, hcard.2.2⟩
      exact ⟨S, hcard.2.1, hxS, Relation.ReflTransGen.single hstep⟩
  intro T V hTcard hVcard hTdet hVdet
  obtain ⟨S, hScard, hxS, hTS⟩ := toHub T hTcard hTdet
  obtain ⟨R, hRcard, hxR, hVR⟩ := toHub V hVcard hVdet
  have hcommon : Relation.ReflTransGen (CommonStep {x} q (q + 1)) S R :=
    johnsonConnected_common {x} S R (Nat.le_refl (q + 1))
      (Finset.singleton_subset_iff.mpr hxS) (Finset.singleton_subset_iff.mpr hxR)
      hScard hRcard
  have hhub : Relation.ReflTransGen (MiddleStep f q (q + 1)) S R := by
    exact Relation.ReflTransGen.mono
      (fun A B hstep => by
        rcases hstep with ⟨⟨hAcard, hBcard, hunion⟩, hxA, hxB⟩
        exact ⟨hAcard, hBcard,
          hdet A hAcard (Finset.singleton_subset_iff.mp hxA),
          hdet B hBcard (Finset.singleton_subset_iff.mp hxB), hunion⟩)
      S R hcommon
  exact hTS.trans (hhub.trans (reflTransGen_middleStep_symm hVR))

/-- At a positive middle level, every disconnected vector is middle-support
reduced.  Indeed, disconnectedness supplies an undetected middle set through
every label, while any two distinct words have a singleton separator. -/
theorem middleSupportReduced_of_not_middleConnected
    {f : Equiv.Perm (Fin m) → F} (hq : 1 ≤ q)
    (hconn : ¬ MiddleConnected f q (q + 1)) : MiddleSupportReduced f q := by
  intro σ τ _hσ _hτ hστ
  have hsingle : ∃ x : Fin m, ¬ SameBlock {x} σ τ := by
    by_contra hno
    push Not at hno
    exact hστ (perm_eq_of_all_singleton_sameBlock hno)
  obtain ⟨x, hxsep⟩ := hsingle
  have hundet : ∃ U : Finset (Fin m), U.card = q ∧ x ∈ U ∧ ¬ Detected f U := by
    by_contra hno
    push Not at hno
    apply hconn
    exact middleConnected_of_detected_of_mem x hq hno
  obtain ⟨U, hUcard, hxU, hUdet⟩ := hundet
  refine ⟨U, hUcard, hUdet, ?_⟩
  intro hblock
  exact hxsep (sameBlock_iff_forall_singleton.mp hblock x hxU)

/-- The reduced zero-total connectivity predicate is not a stronger structural
restriction on a possible counterexample: any zero-total counterexample is
already reduced. -/
theorem middleConnected_of_reducedZeroTotal
    {f : Equiv.Perm (Fin (2 * q)) → F} (hq : 1 ≤ q)
    (hred : ReducedZeroTotalMiddleConnected F q) (_hsum : (∑ σ, f σ) = 0) :
    MiddleConnected f q (q + 1) := by
  by_contra hconn
  exact hconn (hred f _hsum (middleSupportReduced_of_not_middleConnected hq hconn))

/-- Support reduction does not weaken the zero-total middle-connectivity
problem at a positive level. -/
theorem reducedZeroTotalMiddleConnected_iff (hq : 1 ≤ q) :
    ReducedZeroTotalMiddleConnected F q ↔
      ∀ f : Equiv.Perm (Fin (2 * q)) → F, (∑ σ, f σ) = 0 →
        MiddleConnected f q (q + 1) := by
  constructor
  · intro hred f hsum
    exact middleConnected_of_reducedZeroTotal hq hred hsum
  · intro hall f hsum _hred
    exact hall f hsum

end Zpd.PaperM2.SupportSurgery
