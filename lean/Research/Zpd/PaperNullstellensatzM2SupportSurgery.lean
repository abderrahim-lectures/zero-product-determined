import Research.Zpd.PaperNullstellensatzM2EvenBoundaryEquivalence
import Research.Zpd.PaperNullstellensatzM2SparseSupport
import Research.Zpd.PaperNullstellensatzM2MatchingCompletion
import Research.Zpd.PaperNullstellensatzM2Suspension

/-!
# Detection-hereditary summands and support surgery

This module isolates a purely linear gluing mechanism for middle graphs.  If
`f = p + h`, and every middle detection of either summand is inherited by `f`,
then every middle detection of `f` occurs in one of the two summands.  Hence a
common detected middle set joins the two connected detected graphs.

At the even boundary, a detected set of cardinality at most two in `p` is
especially useful.  Either it remains detected in `f`, in which case the
canonical small-detected theorem applies, or it is detected in `h`; in the
latter case all of its middle supersets are common detected vertices.

For a two-word summand this gives a support-surgery criterion.  If no
undetected middle partition of `f` separates the two words, subtracting the
corresponding two-word vector preserves the heredity hypotheses.  Thus a
support-minimal disconnected zero-total counterexample must have every pair of
support words separated by an undetected middle partition.
-/

open scoped BigOperators
open Classical

namespace Zpd.PaperM2.SupportSurgery

open Zpd.PaperM2.PartitionKernel

variable {m q u : ℕ} {F : Type*} [Field F]

/-- A summand `p` is middle-hereditary in `f` at level `q` when detection of
any `q`-set by `p` implies its detection by `f`. -/
def MiddleHereditary
    (p f : Equiv.Perm (Fin m) → F) (q : ℕ) : Prop :=
  ∀ U : Finset (Fin m), U.card = q → Detected p U → Detected f U

/-- Subtraction acts pointwise on staircase block sums. -/
lemma partSum_sub (p h : Equiv.Perm (Fin m) → F)
    (U : Finset (Fin m)) (σ : Equiv.Perm (Fin m)) :
    partSum (p - h) U σ = partSum p U σ - partSum h U σ := by
  unfold partSum
  simp only [Pi.sub_apply]
  rw [Finset.sum_sub_distrib]

/-- Detection of a sum at any partition splits between the two summands. -/
lemma detected_add_cases {p h : Equiv.Perm (Fin m) → F}
    {U : Finset (Fin m)} (hdet : Detected (p + h) U) :
    Detected p U ∨ Detected h U := by
  obtain ⟨σ, hσ⟩ := hdet
  rw [PartitionKernel.partSum_add] at hσ
  by_cases hp : Detected p U
  · exact Or.inl hp
  · right
    refine ⟨σ, ?_⟩
    intro hhzero
    have hpzero : partSum p U σ = 0 := by
      by_contra hpne
      exact hp ⟨σ, hpne⟩
    exact hσ (by rw [hpzero, hhzero, add_zero])

/-- A middle step for a summand is a middle step for every vector that
inherits its middle detections. -/
lemma middleStep_mono {p f : Equiv.Perm (Fin m) → F}
    (hp : MiddleHereditary p f q) {T V : Finset (Fin m)}
    (hstep : MiddleStep p q u T V) : MiddleStep f q u T V := by
  rcases hstep with ⟨hTcard, hVcard, hTdet, hVdet, hunion⟩
  exact ⟨hTcard, hVcard, hp T hTcard hTdet, hp V hVcard hVdet, hunion⟩

/-- Two connected hereditary summands with a common detected middle vertex
have connected sum. -/
theorem middleConnected_add_of_common
    {p h : Equiv.Perm (Fin m) → F}
    (hp : MiddleHereditary p (p + h) q)
    (hh : MiddleHereditary h (p + h) q)
    (hpconn : MiddleConnected p q u) (hhconn : MiddleConnected h q u)
    (W : Finset (Fin m)) (hWcard : W.card = q)
    (hWp : Detected p W) (hWh : Detected h W) :
    MiddleConnected (p + h) q u := by
  have pathP : ∀ {T V : Finset (Fin m)},
      Relation.ReflTransGen (MiddleStep p q u) T V →
      Relation.ReflTransGen (MiddleStep (p + h) q u) T V := by
    intro T V hpath
    exact Relation.ReflTransGen.mono
      (fun _ _ hstep => middleStep_mono hp hstep) T V hpath
  have pathH : ∀ {T V : Finset (Fin m)},
      Relation.ReflTransGen (MiddleStep h q u) T V →
      Relation.ReflTransGen (MiddleStep (p + h) q u) T V := by
    intro T V hpath
    exact Relation.ReflTransGen.mono
      (fun _ _ hstep => middleStep_mono hh hstep) T V hpath
  intro T V hTcard hVcard hTdet hVdet
  rcases detected_add_cases hTdet with hTp | hTh
  · rcases detected_add_cases hVdet with hVp | hVh
    · exact pathP (hpconn T V hTcard hVcard hTp hVp)
    · have hWV : Relation.ReflTransGen (MiddleStep (p + h) q u) W V := by
        exact pathH (hhconn W V hWcard hVcard hWh hVh)
      exact (pathP (hpconn T W hTcard hWcard hTp hWp)).trans hWV
  · rcases detected_add_cases hVdet with hVp | hVh
    · have hWV : Relation.ReflTransGen (MiddleStep (p + h) q u) W V := by
        exact pathP (hpconn W V hWcard hVcard hWp hVp)
      exact (pathH (hhconn T W hTcard hWcard hTh hWh)).trans hWV
    · exact pathH (hhconn T V hTcard hVcard hTh hVh)

/-- At the even boundary, a small detected hub in one connected hereditary
summand suffices to glue it to the other summand. -/
theorem middleConnected_add_of_detected_card_le_two
    {q : ℕ} {p h : Equiv.Perm (Fin (2 * q)) → F}
    (hp : MiddleHereditary p (p + h) q)
    (hh : MiddleHereditary h (p + h) q)
    (hpconn : MiddleConnected p q (q + 1))
    (hhconn : MiddleConnected h q (q + 1))
    {H : Finset (Fin (2 * q))} (hHdet : Detected p H)
    (hHcard : H.card ≤ 2) (hHq : H.card ≤ q) :
    MiddleConnected (p + h) q (q + 1) := by
  by_cases hfH : Detected (p + h) H
  · exact middleConnected_of_detected_card_le_two_even hfH hHcard
  · have hhH : Detected h H := by
      obtain ⟨σ, hσ⟩ := hHdet
      refine ⟨σ, ?_⟩
      intro hhzero
      have hfzero : partSum (p + h) H σ = 0 := by
        by_contra hfne
        exact hfH ⟨σ, hfne⟩
      have hsum := PartitionKernel.partSum_add p h H σ
      rw [hfzero, hhzero, add_zero] at hsum
      exact hσ hsum.symm
    have hq2q : q ≤ 2 * q := by omega
    have hqcard : q ≤ (Finset.univ : Finset (Fin (2 * q))).card := by
      simpa only [Finset.card_univ, Fintype.card_fin] using hq2q
    obtain ⟨W, hHW, _hWuniv, hWcard⟩ :=
      Finset.exists_subsuperset_card_eq
        (s := H) (t := (Finset.univ : Finset (Fin (2 * q)))) (n := q)
        (Finset.subset_univ H) hHq hqcard
    exact middleConnected_add_of_common hp hh hpconn hhconn W hWcard
      (Detected.mono hHW hHdet) (Detected.mono hHW hhH)

/-- Two-word support surgery preserves middle heredity.  The hypothesis says
exactly that no undetected `q`-partition of `f` separates `σ` from `τ`. -/
lemma twoWord_hereditary_sub
    {q : ℕ} {f : Equiv.Perm (Fin (2 * q)) → F}
    {σ τ : Equiv.Perm (Fin (2 * q))} (c : F)
    (hsep : ∀ U : Finset (Fin (2 * q)), U.card = q → ¬ Detected f U →
      SameBlock U σ τ) :
    let p := twoWord σ τ c
    MiddleHereditary p f q ∧ MiddleHereditary (f - p) f q := by
  dsimp only
  have hpzero : ∀ U : Finset (Fin (2 * q)), U.card = q → ¬ Detected f U →
      ∀ ρ : Equiv.Perm (Fin (2 * q)), partSum (twoWord σ τ c) U ρ = 0 := by
    intro U hUcard hUundet ρ
    rw [PartitionKernel.partSum_twoWord]
    have hστ : SameBlock U σ τ := hsep U hUcard hUundet
    by_cases hρσ : SameBlock U ρ σ
    · have hρτ : SameBlock U ρ τ := sameBlock_trans hρσ hστ
      rw [ite_eq_left hρσ, ite_eq_left hρτ]
      exact add_neg_cancel c
    · have hρτ : ¬ SameBlock U ρ τ := by
        intro hρτ
        exact hρσ (sameBlock_trans hρτ (sameBlock_symm hστ))
      rw [ite_eq_right hρσ, ite_eq_right hρτ]
      exact add_zero 0
  have hp : MiddleHereditary (twoWord σ τ c) f q := by
    intro U hUcard hpdet
    by_contra hfundet
    obtain ⟨ρ, hρ⟩ := hpdet
    exact hρ (hpzero U hUcard hfundet ρ)
  have hh : MiddleHereditary (f - twoWord σ τ c) f q := by
    intro U hUcard hhdet
    by_contra hfundet
    obtain ⟨ρ, hρ⟩ := hhdet
    have hpz : partSum (twoWord σ τ c) U ρ = 0 :=
      hpzero U hUcard hfundet ρ
    have hfz : partSum f U ρ = 0 := by
      by_contra hfne
      exact hfundet ⟨ρ, hfne⟩
    rw [partSum_sub, hfz, hpz, sub_zero] at hρ
    exact hρ rfl
  exact ⟨hp, hh⟩

/-- If a two-word subtraction leaves a connected vector and no undetected
middle partition separates its words, then the original vector is connected
at the even boundary. -/
theorem middleConnected_of_twoWord_sub
    {q : ℕ} (hq : 1 ≤ q) {f : Equiv.Perm (Fin (2 * q)) → F}
    {σ τ : Equiv.Perm (Fin (2 * q))} (hστ : σ ≠ τ)
    (hσ : f σ ≠ 0)
    (hsep : ∀ U : Finset (Fin (2 * q)), U.card = q → ¬ Detected f U →
      SameBlock U σ τ)
    (hconn : MiddleConnected (f - twoWord σ τ (f σ)) q (q + 1)) :
    MiddleConnected f q (q + 1) := by
  let p : Equiv.Perm (Fin (2 * q)) → F := twoWord σ τ (f σ)
  let h : Equiv.Perm (Fin (2 * q)) → F := f - p
  have hfp : f = p + h := by
    dsimp only [p, h]
    abel
  obtain ⟨hp, hh⟩ := twoWord_hereditary_sub (f := f) (σ := σ) (τ := τ) (f σ) hsep
  have hd : 2 ≤ q + 2 := by omega
  have hm : 1 ≤ 2 * q := by omega
  have hsource : 2 * q < 2 * (q + 2) - 3 := by omega
  have hraw := middleConnected_twoWord_of_source
    (m := 2 * q) (d := q + 2) hd hm hsource hσ hστ
  have hmq : 2 * q / 2 = q := by omega
  have hmin : min (q + 2 - 1) (2 * q) = q + 1 := by omega
  have hpconn : MiddleConnected p q (q + 1) := by
    dsimp only [p]
    simpa only [hmq, hmin] using hraw
  obtain ⟨x, hx⟩ := exists_detected_singleton_twoWord hσ hστ
  have hHq : ({x} : Finset (Fin (2 * q))).card ≤ q := by
    rw [Finset.card_singleton]
    exact hq
  have hHcard : ({x} : Finset (Fin (2 * q))).card ≤ 2 := by
    rw [Finset.card_singleton]
    exact Nat.succ_le_succ (Nat.zero_le 1)
  have hp' : MiddleHereditary p (p + h) q := by
    rw [← hfp]
    exact hp
  have hh' : MiddleHereditary h (p + h) q := by
    rw [← hfp]
    exact hh
  have hhconn : MiddleConnected h q (q + 1) := by
    dsimp only [h, p]
    exact hconn
  have hx' : Detected p {x} := by
    dsimp only [p]
    exact hx
  have hres : MiddleConnected (p + h) q (q + 1) :=
    middleConnected_add_of_detected_card_le_two hp' hh' hpconn hhconn hx'
      hHcard hHq
  rw [← hfp] at hres
  exact hres

/-- Subtracting a two-word vector supported inside `f` removes `σ` and adds no
new support word. -/
lemma wordSupport_twoWord_sub_subset_erase
    {m : ℕ} {f : Equiv.Perm (Fin m) → F}
    {σ τ : Equiv.Perm (Fin m)} (hστ : σ ≠ τ) (hτ : f τ ≠ 0) :
    wordSupport (f - twoWord σ τ (f σ)) ⊆ (wordSupport f).erase σ := by
  intro ρ hρ
  have hne : (f - twoWord σ τ (f σ)) ρ ≠ 0 := mem_wordSupport.mp hρ
  have hρσ : ρ ≠ σ := by
    intro hEq
    subst ρ
    apply hne
    simp only [twoWord, singleWord, Pi.sub_apply, Pi.add_apply, hστ,
      ↓reduceIte, add_zero, sub_self]
  by_cases hρτ : ρ = τ
  · subst ρ
    exact Finset.mem_erase.mpr ⟨hρσ, mem_wordSupport.mpr hτ⟩
  · have hfρ : f ρ ≠ 0 := by
      intro hfzero
      apply hne
      simp only [twoWord, singleWord, Pi.sub_apply, Pi.add_apply, hfzero,
        hρσ, hρτ, ↓reduceIte, add_zero, sub_self]
    exact Finset.mem_erase.mpr ⟨hρσ, mem_wordSupport.mpr hfρ⟩

/-- The support cardinality strictly decreases under the preceding surgery. -/
lemma card_wordSupport_twoWord_sub_lt
    {m : ℕ} {f : Equiv.Perm (Fin m) → F}
    {σ τ : Equiv.Perm (Fin m)} (hστ : σ ≠ τ)
    (hσ : f σ ≠ 0) (hτ : f τ ≠ 0) :
    (wordSupport (f - twoWord σ τ (f σ))).card < (wordSupport f).card := by
  have hsub := wordSupport_twoWord_sub_subset_erase (f := f) hστ hτ
  have hσmem : σ ∈ wordSupport f := mem_wordSupport.mpr hσ
  exact (Finset.card_le_card hsub).trans_lt (Finset.card_erase_lt_of_mem hσmem)

/-- The zero coefficient vector has no detected set, hence its middle graph is
vacuously connected. -/
lemma middleConnected_zero {m q u : ℕ} :
    MiddleConnected (0 : Equiv.Perm (Fin m) → F) q u := by
  intro T V _hTcard _hVcard hTdet _hVdet
  obtain ⟨σ, hσ⟩ := hTdet
  rw [partSum_zero] at hσ
  exact (hσ rfl).elim

/-- A vector is middle-support-reduced when every two distinct support words
are separated by some undetected middle partition.  This is exactly the class
that survives every support-reducing two-word surgery. -/
def MiddleSupportReduced {m : ℕ} (f : Equiv.Perm (Fin m) → F) (q : ℕ) : Prop :=
  ∀ σ τ : Equiv.Perm (Fin m), f σ ≠ 0 → f τ ≠ 0 → σ ≠ τ →
    ∃ U : Finset (Fin m), U.card = q ∧ ¬ Detected f U ∧ ¬ SameBlock U σ τ

/-- Strong support induction reduces even-boundary connectivity for every
zero-total vector to the middle-support-reduced zero-total vectors.  Supports
of cardinality at most three use the canonical sparse-support theorem. -/
theorem middleConnected_of_reduced_zeroTotal
    {q : ℕ} (hq : 1 ≤ q)
    (hred : ∀ f : Equiv.Perm (Fin (2 * q)) → F,
      (∑ σ, f σ) = 0 → MiddleSupportReduced f q →
        MiddleConnected f q (q + 1)) :
    ∀ n : ℕ, ∀ f : Equiv.Perm (Fin (2 * q)) → F,
      (wordSupport f).card = n → (∑ σ, f σ) = 0 →
        MiddleConnected f q (q + 1) := by
  have hd : 2 ≤ q + 2 := by omega
  have hm : 1 ≤ 2 * q := by omega
  have hsource : 2 * q < 2 * (q + 2) - 3 := by omega
  have hmq : 2 * q / 2 = q := by omega
  have hmin : min (q + 2 - 1) (2 * q) = q + 1 := by omega
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      intro f hcard hsum
      by_cases hsmall : (wordSupport f).card ≤ 3
      · by_cases hfzero : f = 0
        · rw [hfzero]
          exact middleConnected_zero
        · have hraw := middleConnected_of_sum_eq_zero_of_support_card_le_three
            hd hm hsource hsum hfzero hsmall
          simpa only [hmq, hmin] using hraw
      · by_cases hfred : MiddleSupportReduced f q
        · exact hred f hsum hfred
        · have hex : ∃ σ τ : Equiv.Perm (Fin (2 * q)),
              f σ ≠ 0 ∧ f τ ≠ 0 ∧ σ ≠ τ ∧
                ∀ U : Finset (Fin (2 * q)), U.card = q → ¬ Detected f U →
                  SameBlock U σ τ := by
            by_contra hn
            apply hfred
            intro σ τ hσ hτ hστ
            by_contra hno
            apply hn
            refine ⟨σ, τ, hσ, hτ, hστ, ?_⟩
            intro U hUcard hUundet
            by_contra hblock
            exact hno ⟨U, hUcard, hUundet, hblock⟩
          obtain ⟨σ, τ, hσ, hτ, hστ, hsep⟩ := hex
          let h : Equiv.Perm (Fin (2 * q)) → F := f - twoWord σ τ (f σ)
          have hsumh : (∑ ρ, h ρ) = 0 := by
            dsimp only [h]
            simp only [Pi.sub_apply]
            rw [Finset.sum_sub_distrib, hsum, sum_twoWord, sub_zero]
          have hcardlt : (wordSupport h).card < n := by
            rw [← hcard]
            exact card_wordSupport_twoWord_sub_lt hστ hσ hτ
          have hhconn : MiddleConnected h q (q + 1) :=
            ih (wordSupport h).card hcardlt h rfl hsumh
          apply middleConnected_of_twoWord_sub hq hστ hσ hsep
          exact hhconn

/-- The remaining zero-total connectivity problem after support surgery. -/
def ReducedZeroTotalMiddleConnected (F : Type*) [Field F] (q : ℕ) : Prop :=
  ∀ f : Equiv.Perm (Fin (2 * q)) → F, (∑ σ, f σ) = 0 →
    MiddleSupportReduced f q → MiddleConnected f q (q + 1)

/-- The reduced zero-total predicate at level `q` implies the full even
boundary at `d = q + 2`, without any sparseness hypothesis on the input. -/
theorem evenBoundaryMiddleConnected_of_reduced
    {q : ℕ} (hq : 1 ≤ q)
    (hred : ReducedZeroTotalMiddleConnected F q) :
    Zpd.PaperM2.Suspension.EvenBoundaryMiddleConnected F (q + 2) := by
  intro _hd _hm _hsource f hsum
  have hconn := middleConnected_of_reduced_zeroTotal hq hred
    (wordSupport f).card f rfl hsum
  have hm2 : 2 * (q + 2) - 4 = 2 * q := by omega
  have hmq : 2 * q / 2 = q := by omega
  have hmin : min (q + 2 - 1) (2 * q) = q + 1 := by omega
  simpa only [hm2, hmq, hmin] using hconn

/-- A matching-family characterization of precisely the reduced zero-total
class.  P118 proves every such characterization sufficient for connectivity. -/
def ReducedMatchingFamilyProperty (F : Type*) [Field F] (q : ℕ) : Prop :=
  ∀ f : Equiv.Perm (Fin (2 * q)) → F, (∑ σ, f σ) = 0 →
    MiddleSupportReduced f q →
      ∃ Ms : Finset (Finset (Finset (Fin (2 * q)))),
        (∀ P ∈ Ms, PairMatching P) ∧ MatchingFamilyDetected f Ms

/-- Matching-family detection is one explicit sufficient route to the reduced
zero-total predicate. -/
theorem reducedZeroTotalMiddleConnected_of_matching
    {q : ℕ} (hmatch : ReducedMatchingFamilyProperty F q) :
    ReducedZeroTotalMiddleConnected F q := by
  intro f hsum hfred
  obtain ⟨Ms, hMs, hdet⟩ := hmatch f hsum hfred
  exact middleConnected_of_pairMatchingFamilyDetected hMs hdet

/-- The matching-family characterization would close the corresponding full
even boundary after the support-surgery induction. -/
theorem evenBoundaryMiddleConnected_of_reducedMatching
    {q : ℕ} (hq : 1 ≤ q) (hmatch : ReducedMatchingFamilyProperty F q) :
    Zpd.PaperM2.Suspension.EvenBoundaryMiddleConnected F (q + 2) := by
  exact evenBoundaryMiddleConnected_of_reduced hq
    (reducedZeroTotalMiddleConnected_of_matching hmatch)

end Zpd.PaperM2.SupportSurgery
