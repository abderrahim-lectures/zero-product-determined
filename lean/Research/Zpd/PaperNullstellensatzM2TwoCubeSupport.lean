import Research.Zpd.PaperNullstellensatzM2TopStratum
import Research.Zpd.PaperNullstellensatzM2EvenExchange
import Research.Zpd.PaperNullstellensatzM2BlockScalar
import Research.Zpd.PaperNullstellensatzM2RepresentationMarginals
import Research.Zpd.PaperNullstellensatzM2CubeBlockSign

/-!
# Support lemmas for two-cube cancellation

This module collects the verified support components used by the two-cube
middle-connectivity theorem: local comparison and orientation lemmas, the
forcing-label hub criterion, and block-cancellation/coverage interfaces.  They
were originally developed in separate noncanonical P122 member workspaces and
are consolidated here without changing their statements.
-/


/-!
# Position and comparison lemmas for two-cube cancellation

An adjacent transposition changes only the comparison of its two swapped
labels.  Conversely, two orientations of one pair with different positions for
a retained label reverse that pair's comparison.  These are the local facts
used to exclude cancellation between distinct label matchings.
-/

open scoped BigOperators
open Classical

namespace Zpd.PaperM2.TwoCubePosition

open Zpd.PaperM2.PartitionKernel
open Zpd.PaperM2.CubeFiltration

/-- Across two adjacent positions, every other position is on the same side of
both endpoints. -/
lemma lt_adjacent_iff_of_ne {m : ℕ} {i j k : Fin m}
    (hj : j.val = i.val + 1) (hki : k ≠ i) (hkj : k ≠ j) :
    (i.val < k.val ↔ j.val < k.val) := by
  have hki' : k.val ≠ i.val := fun h => hki (Fin.ext h)
  have hkj' : k.val ≠ j.val := fun h => hkj (Fin.ext h)
  exact by omega

/-- Flipping an adjacent pair preserves its comparison with every unrelated
label. -/
lemma lt_mul_edgePerm_iff_of_ne {m : ℕ} {w : Equiv.Perm (Fin m)} {e : Edge m}
    {a b : Fin m} (ha : a = w e.pos ∨ a = w e.succ)
    (hbpos : b ≠ w e.pos) (hbsucc : b ≠ w e.succ) :
    ((w.symm a).val < (w.symm b).val ↔
      ((w * edgePerm e).symm a).val < ((w * edgePerm e).symm b).val) := by
  have hbpos' : w.symm b ≠ e.pos := by
    intro h
    apply hbpos
    simpa using congrArg w h
  have hbsucc' : w.symm b ≠ e.succ := by
    intro h
    apply hbsucc
    simpa using congrArg w h
  have hb : (w * edgePerm e).symm b = w.symm b := by
    change edgePerm e (w.symm b) = w.symm b
    exact edgePerm_apply_of_ne e hbpos' hbsucc'
  have hadj : e.succ.val = e.pos.val + 1 := rfl
  rcases ha with rfl | rfl
  · have ha' : (w * edgePerm e).symm (w e.pos) = w.symm (w e.succ) := by
      apply (w * edgePerm e).injective
      simp only [Equiv.apply_symm_apply, Equiv.symm_apply_apply,
        Equiv.Perm.mul_apply, edgePerm_apply_succ]
    rw [ha', hb]
    simp only [Equiv.symm_apply_apply]
    exact lt_adjacent_iff_of_ne hadj hbpos' hbsucc'
  · have ha' : (w * edgePerm e).symm (w e.succ) = w.symm (w e.pos) := by
      apply (w * edgePerm e).injective
      simp only [Equiv.apply_symm_apply, Equiv.symm_apply_apply,
        Equiv.Perm.mul_apply, edgePerm_apply_pos]
    rw [ha', hb]
    simp only [Equiv.symm_apply_apply]
    exact (lt_adjacent_iff_of_ne hadj hbpos' hbsucc').symm

/-- If two words orient one adjacent pair and give its first label different
positions, then their comparisons of the two labels are opposite. -/
lemma lt_pairOrientation_iff_not_of_pos_ne {m : ℕ}
    {ρ τ : Equiv.Perm (Fin m)} {i j a b : Fin m}
    (hj : j.val = i.val + 1)
    (hρ : (ρ i = a ∧ ρ j = b) ∨ (ρ i = b ∧ ρ j = a))
    (hτ : (τ i = a ∧ τ j = b) ∨ (τ i = b ∧ τ j = a))
    (hne : ρ.symm a ≠ τ.symm a) :
    ((ρ.symm a).val < (ρ.symm b).val ↔
      ¬ ((τ.symm a).val < (τ.symm b).val)) := by
  rcases hρ with ⟨hρi, hρj⟩ | ⟨hρi, hρj⟩ <;>
    rcases hτ with ⟨hτi, hτj⟩ | ⟨hτi, hτj⟩
  · have hρa : ρ.symm a = i := by
      rw [← hρi]
      exact Equiv.symm_apply_apply ρ i
    have hτa : τ.symm a = i := by
      rw [← hτi]
      exact Equiv.symm_apply_apply τ i
    rw [hρa, hτa] at hne
    exact (hne rfl).elim
  · have hρa : ρ.symm a = i := by
      rw [← hρi]
      exact Equiv.symm_apply_apply ρ i
    have hρb : ρ.symm b = j := by
      rw [← hρj]
      exact Equiv.symm_apply_apply ρ j
    have hτa : τ.symm a = j := by
      rw [← hτj]
      exact Equiv.symm_apply_apply τ j
    have hτb : τ.symm b = i := by
      rw [← hτi]
      exact Equiv.symm_apply_apply τ i
    rw [hρa, hρb, hτa, hτb]
    exact by omega
  · have hρa : ρ.symm a = j := by
      rw [← hρj]
      exact Equiv.symm_apply_apply ρ j
    have hρb : ρ.symm b = i := by
      rw [← hρi]
      exact Equiv.symm_apply_apply ρ i
    have hτa : τ.symm a = i := by
      rw [← hτi]
      exact Equiv.symm_apply_apply τ i
    have hτb : τ.symm b = j := by
      rw [← hτj]
      exact Equiv.symm_apply_apply τ j
    rw [hρa, hρb, hτa, hτb]
    exact by omega
  · have hρa : ρ.symm a = j := by
      rw [← hρj]
      exact Equiv.symm_apply_apply ρ j
    have hτa : τ.symm a = j := by
      rw [← hτj]
      exact Equiv.symm_apply_apply τ j
    rw [hρa, hτa] at hne
    exact (hne rfl).elim


/-- A retained label at an edge changes position when that edge is flipped. -/
lemma symm_mul_edgePerm_ne_of_mem {m : ℕ} {w : Equiv.Perm (Fin m)} {e : Edge m}
    {a : Fin m} (ha : a = w e.pos ∨ a = w e.succ) :
    (w * edgePerm e).symm a ≠ w.symm a := by
  rcases ha with rfl | rfl
  · have hnew : (w * edgePerm e).symm (w e.pos) = w.symm (w e.succ) := by
      apply (w * edgePerm e).injective
      simp only [Equiv.apply_symm_apply, Equiv.symm_apply_apply,
        Equiv.Perm.mul_apply, edgePerm_apply_succ]
    rw [hnew]
    simp only [Equiv.symm_apply_apply]
    exact (Edge.pos_ne_succ e).symm
  · have hnew : (w * edgePerm e).symm (w e.succ) = w.symm (w e.pos) := by
      apply (w * edgePerm e).injective
      simp only [Equiv.apply_symm_apply, Equiv.symm_apply_apply,
        Equiv.Perm.mul_apply, edgePerm_apply_pos]
    rw [hnew]
    simp only [Equiv.symm_apply_apply]
    exact Edge.pos_ne_succ e

/-- An edge-label pair determines the two possible base orientations. -/
lemma base_orientation_of_edgeLabelPair_eq {m : ℕ}
    {w : Equiv.Perm (Fin m)} {e : Edge m} {a b : Fin m}
    (hpair : edgeLabelPair w e = {a, b}) (hab : a ≠ b) :
    (w e.pos = a ∧ w e.succ = b) ∨ (w e.pos = b ∧ w e.succ = a) := by
  have hpos : w e.pos ∈ ({a, b} : Finset (Fin m)) := by
    rw [← hpair, edgeLabelPair_eq_pair]
    exact Finset.mem_insert_self (w e.pos) {w e.succ}
  have hsucc : w e.succ ∈ ({a, b} : Finset (Fin m)) := by
    rw [← hpair, edgeLabelPair_eq_pair]
    exact Finset.mem_insert_of_mem (Finset.mem_singleton_self (w e.succ))
  simp only [Finset.mem_insert, Finset.mem_singleton] at hpos hsucc
  rcases hpos with hpos | hpos <;> rcases hsucc with hsucc | hsucc
  · have heq : e.pos = e.succ := w.injective (hpos.trans hsucc.symm)
    exact (Edge.pos_ne_succ e heq).elim
  · exact Or.inl ⟨hpos, hsucc⟩
  · exact Or.inr ⟨hpos, hsucc⟩
  · have heq : e.pos = e.succ := w.injective (hpos.trans hsucc.symm)
    exact (Edge.pos_ne_succ e heq).elim

/-- Transport the two orientations of an edge-label pair to a support word. -/
lemma pairOrientation_of_edgeLabelPair_eq {m : ℕ}
    {w ρ : Equiv.Perm (Fin m)} {e : Edge m} {a b : Fin m}
    (hor : PairOrientation w ρ e) (hpair : edgeLabelPair w e = {a, b})
    (hab : a ≠ b) :
    (ρ e.pos = a ∧ ρ e.succ = b) ∨ (ρ e.pos = b ∧ ρ e.succ = a) := by
  obtain hbase | hbase := base_orientation_of_edgeLabelPair_eq hpair hab
  · rcases hor with h | h
    · left
      rw [hbase.1, hbase.2] at h
      exact h
    · right
      rw [hbase.1, hbase.2] at h
      exact h
  · rcases hor with h | h
    · right
      rw [hbase.1, hbase.2] at h
      exact h
    · left
      rw [hbase.1, hbase.2] at h
      exact h

end Zpd.PaperM2.TwoCubePosition


/-!
# A forcing-label criterion for middle connectivity

Suppose all detected middle sets are covers of one pair matching, and some
label `r` forces every cover containing it to be detected.  Covers containing
`r` are connected by targeted exchange which never removes `r`.  Canonical
even exchange attaches every other detected middle set to this hub family.
-/

open scoped BigOperators
open Classical

namespace Zpd.PaperM2.TwoCubeHub

open Zpd.PaperM2.PartitionKernel

variable {q : ℕ} {F : Type*} [Field F]
variable {α : Equiv.Perm (Fin (2 * q)) → F}

/-- Two covers containing a forcing label are joined by detected middle steps.
The induction is the matching targeted-exchange argument with the additional
invariant that `r` is never removed. -/
lemma middlePath_of_pairCover_of_forcing_mem
    {P : Finset (Finset (Fin (2 * q)))} {r : Fin (2 * q)}
    (hP : PairMatching P)
    (hrdet : ∀ U : Finset (Fin (2 * q)), U.card = q →
      PairCover P U → r ∈ U → Detected α U)
    {T V : Finset (Fin (2 * q))}
    (hTcard : T.card = q) (hVcard : V.card = q)
    (hTcover : PairCover P T) (hVcover : PairCover P V)
    (hrT : r ∈ T) (hrV : r ∈ V) :
    Relation.ReflTransGen (MiddleStep α q (q + 1)) T V := by
  suffices Main : ∀ n : ℕ, ∀ A B : Finset (Fin (2 * q)),
      (A \ B).card = n → A.card = q → B.card = q →
      PairCover P A → PairCover P B → r ∈ A → r ∈ B →
      Relation.ReflTransGen (MiddleStep α q (q + 1)) A B by
    exact Main (T \ V).card T V rfl hTcard hVcard hTcover hVcover hrT hrV
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      intro A B hdist hAcard hBcard hAcover hBcover hrA hrB
      by_cases hEq : A = B
      · subst B
        exact Relation.ReflTransGen.refl
      have hnotSub : ¬ A ⊆ B := by
        intro hsub
        apply hEq
        exact Finset.eq_of_subset_of_card_le hsub (by rw [hAcard, hBcard])
      obtain ⟨a, haA, haB⟩ := Finset.not_subset.mp hnotSub
      have har : a ≠ r := by
        intro har
        subst a
        exact haB hrB
      obtain ⟨b, hbB, hbA, hcover⟩ :=
        pairCover_targetedExchange hP hAcard hBcard hAcover hBcover haA haB
      let A' := insert b (A.erase a)
      have hstepCard : CardStep q (q + 1) A A' :=
        cardStep_erase_insert haA hbA hAcard (Nat.le_refl (q + 1))
      have hA'card : A'.card = q := hstepCard.2.1
      have hrA' : r ∈ A' := by
        apply Finset.mem_insert_of_mem
        exact Finset.mem_erase.mpr ⟨har.symm, hrA⟩
      have hAdet : Detected α A := hrdet A hAcard hAcover hrA
      have hA'det : Detected α A' := hrdet A' hA'card hcover hrA'
      have hstep : MiddleStep α q (q + 1) A A' :=
        ⟨hAcard, hA'card, hAdet, hA'det, hstepCard.2.2⟩
      have hcloseSub : A' \ B ⊆ A \ B := by
        intro x hx
        have hxA' := (Finset.mem_sdiff.mp hx).1
        have hxNotB := (Finset.mem_sdiff.mp hx).2
        rcases Finset.mem_insert.mp hxA' with rfl | hxErase
        · exact (hxNotB hbB).elim
        · exact Finset.mem_sdiff.mpr ⟨Finset.mem_of_mem_erase hxErase, hxNotB⟩
      have haA' : a ∉ A' := by
        intro ha
        rcases Finset.mem_insert.mp ha with hba | haErase
        · apply hbA
          rw [← hba]
          exact haA
        · exact (Finset.mem_erase.mp haErase).1 rfl
      have haDiff : a ∈ A \ B := Finset.mem_sdiff.mpr ⟨haA, haB⟩
      have haNotDiff : a ∉ A' \ B := fun h => haA' (Finset.mem_sdiff.mp h).1
      have hstrict : A' \ B ⊂ A \ B :=
        Finset.ssubset_iff_subset_ne.mpr ⟨hcloseSub, by
          intro heq
          apply haNotDiff
          rw [heq]
          exact haDiff⟩
      have hcloser : (A' \ B).card < (A \ B).card :=
        Finset.card_lt_card hstrict
      have hrec : Relation.ReflTransGen (MiddleStep α q (q + 1)) A' B := by
        apply ih (A' \ B).card ?_ A' B rfl hA'card hBcard hcover hBcover hrA' hrB
        rw [← hdist]
        exact hcloser
      exact (Relation.ReflTransGen.single hstep).trans hrec

/-- Every detected middle set has a detected path to a cover containing the
forcing label.  If the label is absent, insert it by canonical even exchange. -/
lemma exists_middlePath_to_pairCover_forcing_mem
    {P : Finset (Finset (Fin (2 * q)))} (r : Fin (2 * q))
    (hsub : ∀ U : Finset (Fin (2 * q)), U.card = q →
      Detected α U → PairCover P U)
    {T : Finset (Fin (2 * q))} (hTcard : T.card = q) (hTdet : Detected α T) :
    ∃ T' : Finset (Fin (2 * q)),
      Relation.ReflTransGen (MiddleStep α q (q + 1)) T T' ∧
      T'.card = q ∧ PairCover P T' ∧ r ∈ T' := by
  by_cases hrT : r ∈ T
  · exact ⟨T, Relation.ReflTransGen.refl, hTcard, hsub T hTcard hTdet, hrT⟩
  · obtain ⟨a, haT, hdet'⟩ :=
      Zpd.PaperM2.EvenBoundary.exists_detected_exchange_even
        α T hTcard hTdet r hrT
    let T' := insert r (T.erase a)
    have hstepCard : CardStep q (q + 1) T T' :=
      cardStep_erase_insert haT hrT hTcard (Nat.le_refl (q + 1))
    have hT'card : T'.card = q := hstepCard.2.1
    have hstep : MiddleStep α q (q + 1) T T' :=
      ⟨hTcard, hT'card, hTdet, hdet', hstepCard.2.2⟩
    exact ⟨T', Relation.ReflTransGen.single hstep, hT'card,
      hsub T' hT'card hdet', Finset.mem_insert_self r (T.erase a)⟩

/-- A forcing label for one matching-cover family implies middle connectivity.
No exact detection characterization away from the hub is needed: detected sets
need only be contained in the cover family. -/
theorem middleConnected_of_pairCover_forcing_label
    {P : Finset (Finset (Fin (2 * q)))} (hP : PairMatching P)
    (hsub : ∀ U : Finset (Fin (2 * q)), U.card = q →
      Detected α U → PairCover P U)
    (r : Fin (2 * q))
    (hrdet : ∀ U : Finset (Fin (2 * q)), U.card = q →
      PairCover P U → r ∈ U → Detected α U) :
    MiddleConnected α q (q + 1) := by
  intro T V hTcard hVcard hTdet hVdet
  obtain ⟨T', hTT', hT'card, hT'cover, hrT'⟩ :=
    exists_middlePath_to_pairCover_forcing_mem (α := α) r hsub hTcard hTdet
  obtain ⟨V', hVV', hV'card, hV'cover, hrV'⟩ :=
    exists_middlePath_to_pairCover_forcing_mem (α := α) r hsub hVcard hVdet
  have hhub : Relation.ReflTransGen (MiddleStep α q (q + 1)) T' V' :=
    middlePath_of_pairCover_of_forcing_mem hP hrdet hT'card hV'card
      hT'cover hV'cover hrT' hrV'
  exact hTT'.trans (hhub.trans (reflTransGen_middleStep_symm hVV'))

end Zpd.PaperM2.TwoCubeHub


/-!
# Block cancellation between two disjoint-edge cubes

If a scalar combination of two cubes is undetected at `U`, the two matching
cover predicates agree on every subset of `U`.  At a common covered set,
every support word of one cube supplies a same-block support word of the other
with exactly cancelling coefficients.
-/

open scoped BigOperators
open Classical

namespace Zpd.PaperM2.TwoCubeCancellation

open Zpd.PaperM2.PartitionKernel
open Zpd.PaperM2.CubeFiltration
open Zpd.PaperM2.CubeBlockSign

variable {m : ℕ} {F : Type*} [Field F]

/-- Undetected subsets inherit undetection from every superset. -/
lemma not_detected_of_subset_of_not_detected
    {α : Equiv.Perm (Fin m) → F} {W U : Finset (Fin m)}
    (hWU : W ⊆ U) (hU : ¬ Detected α U) : ¬ Detected α W := by
  intro hW
  exact hU (Detected.mono hWU hW)

/-- At an undetected scalar combination of two cubes, the two cover
predicates agree on every subset.  A set covering exactly one cube would be
detected by that cube alone and would detect the superset by upward closure. -/
lemma pairCover_iff_of_not_detected_add_smul
    {l₁ l₂ : List (Edge m)} (hl₁ : DisjointEdges l₁) (hl₂ : DisjointEdges l₂)
    (w₁ w₂ : Equiv.Perm (Fin m)) (c : F) (hc : c ≠ 0) {U W : Finset (Fin m)}
    (hU : ¬ Detected (cubeVec (F := F) l₁ w₁ + c • cubeVec (F := F) l₂ w₂) U)
    (hWU : W ⊆ U) :
    PairCover (cubePairs l₁ w₁) W ↔ PairCover (cubePairs l₂ w₂) W := by
  constructor
  · intro hW₁
    by_contra hW₂
    have hdet₁ : Detected (cubeVec (F := F) l₁ w₁) W :=
      (matchingDetected_cubeVec hl₁ w₁ W).mpr hW₁
    have hnot₂ : ¬ Detected (cubeVec (F := F) l₂ w₂) W := by
      intro hdet
      exact hW₂ ((matchingDetected_cubeVec hl₂ w₂ W).mp hdet)
    obtain ⟨σ, hσ⟩ := hdet₁
    have hdetSum : Detected
        (cubeVec (F := F) l₁ w₁ + c • cubeVec (F := F) l₂ w₂) W := by
      refine ⟨σ, ?_⟩
      rw [partSum_add, partSum_smul]
      have hzero₂ : partSum (cubeVec (F := F) l₂ w₂) W σ = 0 := by
        by_contra hne
        exact hnot₂ ⟨σ, hne⟩
      rw [hzero₂, mul_zero, add_zero]
      exact hσ
    exact hU (Detected.mono hWU hdetSum)
  · intro hW₂
    by_contra hW₁
    have hdet₂ : Detected (cubeVec (F := F) l₂ w₂) W :=
      (matchingDetected_cubeVec hl₂ w₂ W).mpr hW₂
    have hnot₁ : ¬ Detected (cubeVec (F := F) l₁ w₁) W := by
      intro hdet
      exact hW₁ ((matchingDetected_cubeVec hl₁ w₁ W).mp hdet)
    obtain ⟨σ, hσ⟩ := hdet₂
    have hdetSum : Detected
        (cubeVec (F := F) l₁ w₁ + c • cubeVec (F := F) l₂ w₂) W := by
      refine ⟨σ, ?_⟩
      rw [partSum_add, partSum_smul]
      have hzero₁ : partSum (cubeVec (F := F) l₁ w₁) W σ = 0 := by
        by_contra hne
        exact hnot₁ ⟨σ, hne⟩
      rw [hzero₁, zero_add]
      exact mul_ne_zero hc hσ
    exact hU (Detected.mono hWU hdetSum)

/-- A support word of the first cube at a common covered, undetected set has
a same-block support word of the second cube with cancelling coefficient. -/
lemma exists_support_sameBlock_of_not_detected_add_smul
    {l₁ l₂ : List (Edge m)} (hl₁ : DisjointEdges l₁) (hl₂ : DisjointEdges l₂)
    (w₁ w₂ : Equiv.Perm (Fin m)) (c : F) {V : Finset (Fin m)}
    (hcover₁ : EdgeCover l₁ w₁ V) (hcover₂ : EdgeCover l₂ w₂ V)
    (hV : ¬ Detected (cubeVec (F := F) l₁ w₁ + c • cubeVec (F := F) l₂ w₂) V)
    {σ : Equiv.Perm (Fin m)} (hσ : cubeVec (F := F) l₁ w₁ σ ≠ 0) :
    ∃ τ : Equiv.Perm (Fin m), cubeVec (F := F) l₂ w₂ τ ≠ 0 ∧
      SameBlock V σ τ ∧
      cubeVec (F := F) l₁ w₁ σ + c * cubeVec (F := F) l₂ w₂ τ = 0 := by
  have hzero : partSum
      (cubeVec (F := F) l₁ w₁ + c • cubeVec (F := F) l₂ w₂) V σ = 0 := by
    by_contra hne
    exact hV ⟨σ, hne⟩
  rw [partSum_add, partSum_smul] at hzero
  have hpart₁ : partSum (cubeVec (F := F) l₁ w₁) V σ =
      cubeVec (F := F) l₁ w₁ σ :=
    partSum_cubeVec_eq_apply_of_support hl₁ w₁ σ V hcover₁ hσ
  have hpart₂ne : partSum (cubeVec (F := F) l₂ w₂) V σ ≠ 0 := by
    intro hzero₂
    rw [hpart₁, hzero₂, mul_zero, add_zero] at hzero
    exact hσ hzero
  have hex : ∃ τ : Equiv.Perm (Fin m),
      SameBlock V σ τ ∧ cubeVec (F := F) l₂ w₂ τ ≠ 0 := by
    by_contra hn
    push Not at hn
    apply hpart₂ne
    unfold partSum
    apply Finset.sum_eq_zero
    intro τ hτ
    exact hn τ (Finset.mem_filter.mp hτ).2
  obtain ⟨τ, hblock, hτ⟩ := hex
  have hpart₂τ : partSum (cubeVec (F := F) l₂ w₂) V τ =
      cubeVec (F := F) l₂ w₂ τ :=
    partSum_cubeVec_eq_apply_of_support hl₂ w₂ τ V hcover₂ hτ
  have hpart₂σ : partSum (cubeVec (F := F) l₂ w₂) V σ =
      cubeVec (F := F) l₂ w₂ τ := by
    calc
      partSum (cubeVec (F := F) l₂ w₂) V σ =
          partSum (cubeVec (F := F) l₂ w₂) V τ := partSum_congr _ hblock
      _ = cubeVec (F := F) l₂ w₂ τ := hpart₂τ
  rw [hpart₁, hpart₂σ] at hzero
  exact ⟨τ, hτ, hblock, hzero⟩

/-- Pair coverage of a cube's label matching implies edge coverage. -/
lemma edgeCover_of_pairCover_cubePairs
    {l : List (Edge m)} {w : Equiv.Perm (Fin m)} {V : Finset (Fin m)}
    (hcover : PairCover (cubePairs l w) V) : EdgeCover l w V := by
  intro e he
  obtain ⟨x, hx⟩ := hcover (edgeLabelPair w e) (mem_cubePairs.mpr ⟨e, he, rfl⟩)
  have hxpair : x ∈ edgeLabelPair w e := (Finset.mem_inter.mp hx).1
  have hxV : x ∈ V := (Finset.mem_inter.mp hx).2
  rw [edgeLabelPair_eq_pair] at hxpair
  simp only [Finset.mem_insert, Finset.mem_singleton] at hxpair
  rcases hxpair with rfl | rfl
  · exact Or.inl hxV
  · exact Or.inr hxV

end Zpd.PaperM2.TwoCubeCancellation
