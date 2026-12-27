import Research.Zpd.PaperNullstellensatzM2SourceReduction

/-!
# Detected-hub connectivity of the middle graph

A detected set `H` is a hub when its cardinality is small enough both to fit in
a middle set and to satisfy `q + H.card ≤ u`.  Every detected middle set then
has a one-step normalization to a middle superset of `H`, and the one-swap graph
of middle supersets of `H` is connected.  All proofs are characteristic-free.
-/

open scoped BigOperators
open Classical

namespace Zpd.PaperM2.PartitionKernel

variable {m q u : ℕ} {F : Type*} [Field F]
variable {α : Equiv.Perm (Fin m) → F}

/-- The cardinality part of a middle step, without any detection condition. -/
def CardStep (q u : ℕ) (T V : Finset (Fin m)) : Prop :=
  T.card = q ∧ V.card = q ∧ (T ∪ V).card ≤ u

/-- A cardinality step whose endpoints both contain the fixed set `H`. -/
def CommonStep (H : Finset (Fin m)) (q u : ℕ) (T V : Finset (Fin m)) : Prop :=
  CardStep q u T V ∧ H ⊆ T ∧ H ⊆ V

/-- Replacing one element by a previously absent element gives a card step when
`q + 1 ≤ u`.  The explicit union identity avoids any cardinality automation. -/
lemma cardStep_erase_insert {T : Finset (Fin m)} {a b : Fin m}
    (ha : a ∈ T) (hb : b ∉ T) (hT : T.card = q) (hu : q + 1 ≤ u) :
    CardStep q u T (insert b (T.erase a)) := by
  have hq : 0 < q := hT ▸ Finset.card_pos.mpr ⟨a, ha⟩
  have hbe : b ∉ T.erase a := fun h => hb (Finset.mem_of_mem_erase h)
  have hcardErase : (T.erase a).card = q - 1 := by
    rw [Finset.card_erase_of_mem ha, hT]
  have hcardInsert : (insert b (T.erase a)).card = q := by
    rw [Finset.card_insert_of_notMem hbe, hcardErase]
    exact Nat.sub_add_cancel hq
  have hunion : T ∪ insert b (T.erase a) = insert b T := by
    apply Finset.Subset.antisymm
    · intro x hx
      rcases Finset.mem_union.mp hx with hxT | hxInsert
      · exact Finset.mem_insert_of_mem hxT
      · rcases Finset.mem_insert.mp hxInsert with hbx | hxErase
        · subst x
          exact Finset.mem_insert_self b T
        · exact Finset.mem_insert_of_mem (Finset.mem_of_mem_erase hxErase)
    · intro x hx
      rcases Finset.mem_insert.mp hx with hbx | hxT
      · subst x
        apply Finset.mem_union_right
        exact Finset.mem_insert_self b (T.erase a)
      · by_cases hxa : x = a
        · subst x
          exact Finset.mem_union_left _ ha
        · apply Finset.mem_union_right
          apply Finset.mem_insert_of_mem
          exact Finset.mem_erase.mpr ⟨hxa, hxT⟩
  refine ⟨hT, hcardInsert, ?_⟩
  rw [hunion, Finset.card_insert_of_notMem hb, hT]
  exact hu

/-- The one-swap graph of `q`-subsets containing `H` is connected.  The proof
uses strong induction on `|(T \ V)|`.  If `a ∈ T \ V`, equal cardinalities
supply `b ∈ V \ T`; replacing `a` by `b` strictly decreases that difference.
Since `H` lies in both endpoints, neither chosen element belongs to `H`, so the
whole path continues to contain `H`. -/
lemma johnsonConnected_common (H T V : Finset (Fin m))
    (hu : q + 1 ≤ u) (hHT : H ⊆ T) (hHV : H ⊆ V)
    (hT : T.card = q) (hV : V.card = q) :
    Relation.ReflTransGen (CommonStep H q u) T V := by
  suffices Main : ∀ n : ℕ, ∀ T V : Finset (Fin m), (T \ V).card = n →
      H ⊆ T → H ⊆ V → T.card = q → V.card = q →
      Relation.ReflTransGen (CommonStep H q u) T V by
    exact Main (T \ V).card T V rfl hHT hHV hT hV
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      intro T V hdist hHT hHV hT hV
      by_cases hEq : T = V
      · subst V
        exact Relation.ReflTransGen.refl
      have hnotSub : ¬T ⊆ V := by
        intro hsub
        apply hEq
        exact Finset.eq_of_subset_of_card_le hsub (by rw [hT, hV])
      obtain ⟨a, haT, haV⟩ := Finset.not_subset.mp hnotSub
      have hinterSub : T ∩ V ⊆ T := Finset.inter_subset_left
      have hinterNe : T ∩ V ≠ T := by
        intro heq
        have haInter : a ∈ T ∩ V := by rw [heq]; exact haT
        exact haV (Finset.mem_inter.mp haInter).2
      have hinterLtT : (T ∩ V).card < T.card :=
        Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hinterSub, hinterNe⟩)
      have hinterLtV : (T ∩ V).card < V.card := by
        calc
          (T ∩ V).card < T.card := hinterLtT
          _ = V.card := by rw [hT, hV]
      obtain ⟨b, hbV, hbInter⟩ :=
        Finset.exists_mem_notMem_of_card_lt_card hinterLtV
      have hbT : b ∉ T := by
        intro hbT
        exact hbInter (Finset.mem_inter.mpr ⟨hbT, hbV⟩)
      let T' := insert b (T.erase a)
      have hstepCard : CardStep q u T T' :=
        cardStep_erase_insert haT hbT hT hu
      have hT'card : T'.card = q := hstepCard.2.1
      have hHT' : H ⊆ T' := by
        intro x hxH
        have hxT := hHT hxH
        have hxV := hHV hxH
        have hxa : x ≠ a := by
          intro hxa
          subst x
          exact haV hxV
        apply Finset.mem_insert_of_mem
        exact Finset.mem_erase.mpr ⟨hxa, hxT⟩
      have hstep : CommonStep H q u T T' := ⟨hstepCard, hHT, hHT'⟩
      have hcloseSub : T' \ V ⊆ T \ V := by
        intro x hx
        have hxT' := (Finset.mem_sdiff.mp hx).1
        have hxNotV := (Finset.mem_sdiff.mp hx).2
        rcases Finset.mem_insert.mp hxT' with rfl | hxErase
        · exact (hxNotV hbV).elim
        · exact Finset.mem_sdiff.mpr ⟨Finset.mem_of_mem_erase hxErase, hxNotV⟩
      have haT' : a ∉ T' := by
        intro ha
        rcases Finset.mem_insert.mp ha with hba | haErase
        · apply hbT
          rw [← hba]
          exact haT
        · exact (Finset.mem_erase.mp haErase).1 rfl
      have haDiff : a ∈ T \ V := Finset.mem_sdiff.mpr ⟨haT, haV⟩
      have haNotDiff : a ∉ T' \ V := fun h => haT' (Finset.mem_sdiff.mp h).1
      have hstrict : T' \ V ⊂ T \ V :=
        Finset.ssubset_iff_subset_ne.mpr ⟨hcloseSub, by
          intro heq
          apply haNotDiff
          rw [heq]
          exact haDiff⟩
      have hcloser : (T' \ V).card < (T \ V).card :=
        Finset.card_lt_card hstrict
      have hrec : Relation.ReflTransGen (CommonStep H q u) T' V := by
        apply ih (T' \ V).card ?_ T' V rfl hHT' hHV hT'card hV
        rw [← hdist]
        exact hcloser
      exact (Relation.ReflTransGen.single hstep).trans hrec

/-- `MiddleStep` is symmetric; only the union needs commutativity. -/
lemma middleStep_symm {T V : Finset (Fin m)}
    (h : MiddleStep α q u T V) : MiddleStep α q u V T := by
  rcases h with ⟨hT, hV, hTdet, hVdet, hunion⟩
  exact ⟨hV, hT, hVdet, hTdet, by rwa [Finset.union_comm]⟩

/-- A positive-cardinality detected hub `H` with `H.card ≤ q` and
`q + H.card ≤ u` makes the whole detected middle graph connected.

For each detected `S`, choose `S'` with `H ⊆ S' ⊆ S ∪ H` and `S'.card = q`.
Upward closure detects `S'`, and `S ∪ S' ⊆ S ∪ H` proves the middle-step bound.
The common-superset Johnson path then joins the two normalized endpoints. -/
theorem middleConnected_of_detected_subset (H : Finset (Fin m))
    (hHdet : Detected α H) (hHcard : H.card ≤ q) (hHpos : 0 < H.card)
    (hqu : q + H.card ≤ u) : MiddleConnected α q u := by
  have hHone : 1 ≤ H.card := hHpos
  have hu1 : q + 1 ≤ u :=
    (Nat.add_le_add_left hHone q).trans hqu
  have normalize : ∀ S : Finset (Fin m), S.card = q → Detected α S →
      ∃ S' : Finset (Fin m), H ⊆ S' ∧ S'.card = q ∧ MiddleStep α q u S S' := by
    intro S hScard hSdet
    have hqUnion : q ≤ (S ∪ H).card := by
      rw [← hScard]
      exact Finset.card_le_card Finset.subset_union_left
    obtain ⟨S', hHS', hS'sub, hS'card⟩ :=
      Finset.exists_subsuperset_card_eq (s := H) (t := S ∪ H) (n := q)
        Finset.subset_union_right hHcard hqUnion
    have hS'det : Detected α S' := Detected.mono hHS' hHdet
    have hunionSub : S ∪ S' ⊆ S ∪ H :=
      Finset.union_subset Finset.subset_union_left hS'sub
    have hcardUnion : (S ∪ S').card ≤ u := by
      calc
        (S ∪ S').card ≤ (S ∪ H).card := Finset.card_le_card hunionSub
        _ ≤ S.card + H.card := Finset.card_union_le S H
        _ = q + H.card := by rw [hScard]
        _ ≤ u := hqu
    exact ⟨S', hHS', hS'card,
      ⟨hScard, hS'card, hSdet, hS'det, hcardUnion⟩⟩
  intro T V hTcard hVcard hTdet hVdet
  obtain ⟨T', hHT', hT'card, hTstep⟩ := normalize T hTcard hTdet
  obtain ⟨V', hHV', hV'card, hVstep⟩ := normalize V hVcard hVdet
  have hcommon : Relation.ReflTransGen (CommonStep H q u) T' V' :=
    johnsonConnected_common H T' V' hu1 hHT' hHV' hT'card hV'card
  have hmid : Relation.ReflTransGen (MiddleStep α q u) T' V' := by
    refine Relation.ReflTransGen.mono (r := CommonStep H q u)
      (p := MiddleStep α q u) (fun S R h => ?_) T' V' hcommon
    rcases h with ⟨⟨hScard, hRcard, hunion⟩, hHS, hHR⟩
    exact ⟨hScard, hRcard, Detected.mono hHS hHdet,
      Detected.mono hHR hHdet, hunion⟩
  exact (Relation.ReflTransGen.single hTstep).trans
    (hmid.trans (Relation.ReflTransGen.single (middleStep_symm hVstep)))

end Zpd.PaperM2.PartitionKernel
