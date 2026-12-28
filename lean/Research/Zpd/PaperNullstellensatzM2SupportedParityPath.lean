import Research.Zpd.PaperNullstellensatzM2ComplementBoundary
import Research.Zpd.PaperNullstellensatzM2ParityCover
import Research.Zpd.PaperNullstellensatzM2TopStratum

/-!
# Supported-word paths between the two parity covers

For a word of even length `2 * q`, define `Aₖ` by choosing the odd position
in pair `i` when `i < k`, and the even position otherwise.  Every `Aₖ` is a
position cover of cardinality `q`, and consecutive covers differ in only one
pair.  Consequently a nonzero coefficient at `σ` makes all these covers
detected and gives a middle path from the forward parity cover to the odd
parity cover.  This is a structural partial result; it does not assert
connectivity between paths attached to different supported words.
-/

open scoped BigOperators
open Classical

namespace Zpd.PaperM2.SupportedParityPath

open Zpd.PaperM2.PartitionKernel
open Zpd.PaperM2.CubeFiltration

variable {q : ℕ} {F : Type*} [Field F]

/-- The even position in pair `i` of a word of length `2 * q`. -/
def evenPairPos {q : ℕ} (i : Fin q) : Fin (2 * q) :=
  ⟨2 * i.val, by have := i.isLt; omega⟩

/-- The odd position in pair `i` of a word of length `2 * q`. -/
def oddPairPos {q : ℕ} (i : Fin q) : Fin (2 * q) :=
  ⟨2 * i.val + 1, by have := i.isLt; omega⟩

/-- The position selected from pair `i` at stage `k`: odd before `k`, even
from `k` onward. -/
def parityPos (k : ℕ) {q : ℕ} (i : Fin q) : Fin (2 * q) :=
  if i.val < k then oddPairPos i else evenPairPos i

/-- The `k`-th parity cover of a word. -/
def parityCover {q : ℕ} (σ : Equiv.Perm (Fin (2 * q))) (k : ℕ) :
    Finset (Fin (2 * q)) :=
  Finset.univ.image (fun i : Fin q => σ (parityPos k i))

/-- The selected positions are pairwise distinct, including across the even
and odd branches. -/
lemma parityPos_injective (k : ℕ) {q : ℕ} :
    Function.Injective (parityPos k (q := q)) := by
  intro i j hij
  by_cases hi : i.val < k <;> by_cases hj : j.val < k
  · have hpos : oddPairPos i = oddPairPos j := by
      have h := hij
      simp only [parityPos, if_pos hi, if_pos hj] at h
      exact h
    apply Fin.ext
    have hv := congrArg Fin.val hpos
    dsimp only [oddPairPos] at hv
    exact by omega
  · have hpos : oddPairPos i = evenPairPos j := by
      have h := hij
      simp only [parityPos, if_pos hi, if_neg hj] at h
      exact h
    have hv := congrArg Fin.val hpos
    dsimp only [oddPairPos, evenPairPos] at hv
    exact by omega
  · have hpos : evenPairPos i = oddPairPos j := by
      have h := hij
      simp only [parityPos, if_neg hi, if_pos hj] at h
      exact h
    have hv := congrArg Fin.val hpos
    dsimp only [oddPairPos, evenPairPos] at hv
    exact by omega
  · have hpos : evenPairPos i = evenPairPos j := by
      have h := hij
      simp only [parityPos, if_neg hi, if_neg hj] at h
      exact h
    apply Fin.ext
    have hv := congrArg Fin.val hpos
    dsimp only [evenPairPos] at hv
    exact by omega

/-- Every parity cover has exactly one selected label from each pair, hence
has cardinality `q`. -/
lemma card_parityCover (σ : Equiv.Perm (Fin (2 * q))) (k : ℕ) :
    (parityCover σ k).card = q := by
  unfold parityCover
  rw [Finset.card_image_of_injective Finset.univ
    (fun _i _j hij => parityPos_injective k (σ.injective hij))]
  exact Finset.card_univ.trans (Fintype.card_fin q)

/-- Membership in a parity cover is determined by the parity of the position
and by whether its pair index lies before `k`. -/
lemma mem_parityCover_iff (σ : Equiv.Perm (Fin (2 * q))) (k : ℕ)
    (p : Fin (2 * q)) :
    σ p ∈ parityCover σ k ↔
      (p.val % 2 = 1 ∧ p.val / 2 < k) ∨
        (p.val % 2 = 0 ∧ k ≤ p.val / 2) := by
  constructor
  · intro hp
    unfold parityCover at hp
    obtain ⟨i, _hi, hEq⟩ := Finset.mem_image.mp hp
    have hpos : parityPos k i = p := σ.injective hEq
    by_cases hi : i.val < k
    · simp only [parityPos, if_pos hi] at hpos
      left
      rw [← hpos]
      constructor <;> dsimp only [oddPairPos] <;> omega
    · simp only [parityPos, if_neg hi] at hpos
      right
      rw [← hpos]
      constructor <;> dsimp only [evenPairPos] <;> omega
  · rintro (⟨hodd, hlt⟩ | ⟨heven, hk⟩)
    · let i : Fin q := ⟨p.val / 2, by omega⟩
      have hi : i.val < k := by exact hlt
      unfold parityCover
      refine Finset.mem_image.mpr ⟨i, Finset.mem_univ _, ?_⟩
      have hpos : parityPos k i = p := by
        simp only [parityPos, if_pos hi]
        apply Fin.ext
        dsimp only [oddPairPos, i]
        exact by omega
      rw [hpos]
    · let i : Fin q := ⟨p.val / 2, by omega⟩
      have hi : ¬ i.val < k := by
        dsimp only [i]
        exact by omega
      unfold parityCover
      refine Finset.mem_image.mpr ⟨i, Finset.mem_univ _, ?_⟩
      have hpos : parityPos k i = p := by
        simp only [parityPos, if_neg hi]
        apply Fin.ext
        dsimp only [evenPairPos, i]
        exact by omega
      rw [hpos]

/-- Every parity cover meets each adjacent pair of positions. -/
lemma positionCover_parityCover (σ : Equiv.Perm (Fin (2 * q))) (k : ℕ) :
    PositionCover σ (parityCover σ k) := by
  intro p hp
  by_cases heven : p.val % 2 = 0
  · by_cases hk : k ≤ p.val / 2
    · apply Or.inl
      exact (mem_parityCover_iff σ k p).mpr (Or.inr ⟨heven, hk⟩)
    · apply Or.inr
      apply (mem_parityCover_iff σ k ⟨p.val + 1, hp⟩).mpr
      left
      constructor
      · change (p.val + 1) % 2 = 1
        exact by omega
      · change (p.val + 1) / 2 < k
        exact by omega
  · by_cases hlt : p.val / 2 < k
    · apply Or.inl
      apply (mem_parityCover_iff σ k p).mpr
      left
      exact ⟨by omega, hlt⟩
    · apply Or.inr
      apply (mem_parityCover_iff σ k ⟨p.val + 1, hp⟩).mpr
      right
      constructor
      · change (p.val + 1) % 2 = 0
        exact by omega
      · change k ≤ (p.val + 1) / 2
        exact by omega

/-- A parity cover isolates its reference word. -/
lemma isolates_parityCover (σ : Equiv.Perm (Fin (2 * q))) (k : ℕ) :
    Isolates (parityCover σ k) σ :=
  isolates_of_positionCover (positionCover_parityCover σ k)

/-- A nonzero coefficient detects every parity cover of its word. -/
lemma detected_parityCover {α : Equiv.Perm (Fin (2 * q)) → F}
    (σ : Equiv.Perm (Fin (2 * q))) (k : ℕ) (hσ : α σ ≠ 0) :
    Detected α (parityCover σ k) :=
  detected_of_isolates (isolates_parityCover σ k) hσ

/-- At stage `k < q`, the next cover is contained in the previous cover with
one odd label inserted. -/
lemma parityCover_succ_subset (σ : Equiv.Perm (Fin (2 * q))) {k : ℕ}
    (hk : k < q) :
    parityCover σ (k + 1) ⊆
      insert (σ (oddPairPos ⟨k, hk⟩)) (parityCover σ k) := by
  intro x hx
  obtain ⟨p, rfl⟩ : ∃ p, σ p = x := ⟨σ.symm x, Equiv.apply_symm_apply σ x⟩
  rw [Finset.mem_insert]
  rcases (mem_parityCover_iff σ (k + 1) p).mp hx with h | h
  · by_cases hlt : p.val / 2 < k
    · apply Or.inr
      exact (mem_parityCover_iff σ k p).mpr (Or.inl ⟨h.1, hlt⟩)
    · apply Or.inl
      apply congrArg σ
      apply Fin.ext
      dsimp only [oddPairPos]
      have hmod := h.1
      have hdiv := h.2
      exact by omega
  · apply Or.inr
    apply (mem_parityCover_iff σ k p).mpr
    exact Or.inr ⟨h.1, by omega⟩

/-- Consecutive parity covers have union of cardinality at most `q + 1`. -/
lemma card_union_parityCover_succ (σ : Equiv.Perm (Fin (2 * q))) {k : ℕ}
    (hk : k < q) :
    ((parityCover σ k ∪ parityCover σ (k + 1)).card) ≤ q + 1 := by
  let oddLabel : Fin (2 * q) := σ (oddPairPos ⟨k, hk⟩)
  have hsub : parityCover σ k ∪ parityCover σ (k + 1) ⊆
      insert oddLabel (parityCover σ k) := by
    apply Finset.union_subset
    · exact Finset.subset_insert oddLabel (parityCover σ k)
    · exact parityCover_succ_subset σ hk
  have hle := Finset.card_le_card hsub
  have hinsert : (insert oddLabel (parityCover σ k)).card ≤ q + 1 := by
    calc
      (insert oddLabel (parityCover σ k)).card ≤ (parityCover σ k).card + 1 :=
        Finset.card_insert_le _ _
      _ = q + 1 := by rw [card_parityCover]
  exact hle.trans hinsert

/-- One detected middle step between consecutive parity covers. -/
lemma middleStep_parityCover_succ {α : Equiv.Perm (Fin (2 * q)) → F}
    (σ : Equiv.Perm (Fin (2 * q))) {k : ℕ} (hk : k < q) (hσ : α σ ≠ 0) :
    MiddleStep α q (q + 1) (parityCover σ k) (parityCover σ (k + 1)) := by
  refine ⟨card_parityCover σ k, card_parityCover σ (k + 1),
    detected_parityCover σ k hσ, detected_parityCover σ (k + 1) hσ, ?_⟩
  exact card_union_parityCover_succ σ hk

/-- The stage-zero cover is the forward even-position cover. -/
lemma parityCover_zero (σ : Equiv.Perm (Fin (2 * q))) :
    parityCover σ 0 = baseForward σ := by
  ext x
  obtain ⟨p, rfl⟩ : ∃ p, σ p = x := ⟨σ.symm x, Equiv.apply_symm_apply σ x⟩
  rw [mem_parityCover_iff, mem_baseForward]
  constructor
  · rintro (⟨hodd, hlt⟩ | ⟨heven, _hk⟩)
    · exact by omega
    · exact heven
  · intro heven
    exact Or.inr ⟨heven, Nat.zero_le _⟩

/-- The stage-`q` cover is the odd-position cover. -/
lemma parityCover_baseOdd (σ : Equiv.Perm (Fin (2 * q))) :
    parityCover σ q = baseOdd σ := by
  ext x
  obtain ⟨p, rfl⟩ : ∃ p, σ p = x := ⟨σ.symm x, Equiv.apply_symm_apply σ x⟩
  rw [mem_parityCover_iff, mem_baseOdd]
  constructor
  · rintro (⟨hodd, _hlt⟩ | ⟨heven, hk⟩)
    · exact hodd
    · have hlt : p.val / 2 < q := by omega
      exact by omega
  · intro hodd
    exact Or.inl ⟨hodd, by omega⟩

/-- Build the detected path from stage zero through stage `k`. -/
lemma parityCover_path_aux {α : Equiv.Perm (Fin (2 * q)) → F}
    (σ : Equiv.Perm (Fin (2 * q))) (hσ : α σ ≠ 0) :
    ∀ k : ℕ, k ≤ q →
      Relation.ReflTransGen (MiddleStep α q (q + 1))
        (parityCover σ 0) (parityCover σ k)
  | 0, _hk => Relation.ReflTransGen.refl
  | k + 1, hk => by
      have hprev : k ≤ q := by omega
      have hstep : MiddleStep α q (q + 1)
          (parityCover σ k) (parityCover σ (k + 1)) :=
        middleStep_parityCover_succ σ (by omega) hσ
      exact (parityCover_path_aux σ hσ k hprev).trans
        (Relation.ReflTransGen.single hstep)

/-- **Supported-word parity path.**  A nonzero coefficient at `σ` detects the
whole explicit path of minimum position covers from `baseForward σ` to
`baseOdd σ`. -/
theorem detected_baseParity_path {α : Equiv.Perm (Fin (2 * q)) → F}
    (σ : Equiv.Perm (Fin (2 * q))) (hσ : α σ ≠ 0) :
    Relation.ReflTransGen (MiddleStep α q (q + 1))
      (baseForward σ) (baseOdd σ) := by
  have hpath := parityCover_path_aux (α := α) σ hσ q (le_refl q)
  rw [parityCover_zero, parityCover_baseOdd] at hpath
  exact hpath

/-- The pair index of a position in a word of length `2 * q`. -/
def pairIdx {q : ℕ} (p : Fin (2 * q)) : Fin q :=
  ⟨p.val / 2, by have := p.isLt; omega⟩

/-- A position cover selects at least one label from each even/odd pair. -/
lemma positionCover_pair {U : Finset (Fin (2 * q))}
    (σ : Equiv.Perm (Fin (2 * q))) (hcover : PositionCover σ U) (i : Fin q) :
    σ (evenPairPos i) ∈ U ∨ σ (oddPairPos i) ∈ U := by
  have hp : (evenPairPos i).val + 1 < 2 * q := by
    have := i.isLt
    dsimp only [evenPairPos]
    exact by omega
  rcases hcover (evenPairPos i) hp with h | h
  · exact Or.inl h
  · have hpos : (⟨(evenPairPos i).val + 1, hp⟩ : Fin (2 * q)) = oddPairPos i := by
      apply Fin.ext
      rfl
    rw [hpos] at h
    exact Or.inr h

/-- **Classification of minimum position covers.**  Every position cover of
cardinality `q` is one of the explicit parity covers `Aₖ`, for some `k ≤ q`.
The pair-index map is bijective by cardinality.  Cross-pair coverage then
makes the selected odd positions an initial segment. -/
theorem eq_parityCover_of_positionCover_of_card {U : Finset (Fin (2 * q))}
    (σ : Equiv.Perm (Fin (2 * q))) (hcover : PositionCover σ U)
    (hUcard : U.card = q) :
    ∃ k : ℕ, k ≤ q ∧ U = parityCover σ k := by
  let f : {x // x ∈ U} → Fin q := fun x => pairIdx (σ.symm x.val)
  have hsurj : Function.Surjective f := by
    intro i
    rcases positionCover_pair σ hcover i with h | h
    · refine ⟨⟨σ (evenPairPos i), h⟩, ?_⟩
      apply Fin.ext
      dsimp only [f, pairIdx]
      rw [Equiv.symm_apply_apply]
      dsimp only [evenPairPos]
      exact by omega
    · refine ⟨⟨σ (oddPairPos i), h⟩, ?_⟩
      apply Fin.ext
      dsimp only [f, pairIdx]
      rw [Equiv.symm_apply_apply]
      dsimp only [oddPairPos]
      exact by omega
  have hcard : Fintype.card {x // x ∈ U} = Fintype.card (Fin q) := by
    rw [Fintype.card_coe, hUcard, Fintype.card_fin]
  have hbij : Function.Bijective f :=
    (Fintype.bijective_iff_surjective_and_card f).mpr ⟨hsurj, hcard⟩
  have hinj : Function.Injective f := hbij.1
  have hnotboth : ∀ i : Fin q,
      ¬(σ (evenPairPos i) ∈ U ∧ σ (oddPairPos i) ∈ U) := by
    intro i ⟨heven, hodd⟩
    let x : {x // x ∈ U} := ⟨σ (evenPairPos i), heven⟩
    let y : {x // x ∈ U} := ⟨σ (oddPairPos i), hodd⟩
    have hxy : x = y := by
      apply hinj
      apply Fin.ext
      dsimp only [f, pairIdx, x, y]
      rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      dsimp only [evenPairPos, oddPairPos]
      exact by omega
    have hlabel : σ (evenPairPos i) = σ (oddPairPos i) := congrArg Subtype.val hxy
    have hpos := σ.injective hlabel
    have hv := congrArg Fin.val hpos
    dsimp only [evenPairPos, oddPairPos] at hv
    exact by omega
  have heven_iff_not_odd : ∀ i : Fin q,
      σ (evenPairPos i) ∈ U ↔ σ (oddPairPos i) ∉ U := by
    intro i
    rcases positionCover_pair σ hcover i with heven | hodd
    · constructor
      · intro _h hodd
        exact hnotboth i ⟨heven, hodd⟩
      · intro _hnot
        exact heven
    · have henot : σ (evenPairPos i) ∉ U := by
        intro heven
        exact hnotboth i ⟨heven, hodd⟩
      constructor
      · intro heven
        exact (henot heven).elim
      · intro hnot
        exact (hnot hodd).elim
  have hstep : ∀ i : ℕ, (hi : i + 1 < q) →
      σ (oddPairPos ⟨i + 1, hi⟩) ∈ U →
        σ (oddPairPos ⟨i, by omega⟩) ∈ U := by
    intro i hi hodd
    have hp : (oddPairPos ⟨i, by omega⟩ : Fin (2 * q)).val + 1 < 2 * q := by
      dsimp only [oddPairPos]
      exact by omega
    rcases hcover (oddPairPos ⟨i, by omega⟩) hp with h | h
    · exact h
    · have hpos : (⟨(oddPairPos ⟨i, by omega⟩ : Fin (2 * q)).val + 1, hp⟩ :
          Fin (2 * q)) = evenPairPos ⟨i + 1, hi⟩ := by
        apply Fin.ext
        dsimp only [oddPairPos, evenPairPos]
        exact by omega
      rw [hpos] at h
      exact (hnotboth ⟨i + 1, hi⟩ ⟨h, hodd⟩).elim
  have hprefix : ∀ j : ℕ, (hj : j < q) → ∀ i : ℕ, i ≤ j →
      σ (oddPairPos ⟨j, hj⟩) ∈ U →
        ∃ hi : i < q, σ (oddPairPos ⟨i, hi⟩) ∈ U := by
    intro j
    induction j with
    | zero =>
        intro _hj i hij hodd
        have hi : i = 0 := by omega
        subst i
        exact ⟨by omega, hodd⟩
    | succ j ih =>
        intro hj i hij hodd
        by_cases hieq : i = j + 1
        · subst i
          exact ⟨by omega, hodd⟩
        · have hprev : σ (oddPairPos ⟨j, by omega⟩) ∈ U :=
            hstep j (by omega) hodd
          have hile : i ≤ j := by omega
          exact ih (by omega) i hile hprev
  by_cases hmissing : ∃ n : ℕ, ∃ hn : n < q,
      σ (oddPairPos ⟨n, hn⟩) ∉ U
  · let P : ℕ → Prop := fun n => ∃ hn : n < q,
      σ (oddPairPos ⟨n, hn⟩) ∉ U
    have hP : ∃ n, P n := hmissing
    let k : ℕ := Nat.find hP
    have hkspec : P k := Nat.find_spec hP
    obtain ⟨hkq, hkmissing⟩ := hkspec
    have hodd : ∀ i : Fin q, σ (oddPairPos i) ∈ U ↔ i.val < k := by
      intro i
      constructor
      · intro hi
        by_contra hnot
        have hki : k ≤ i.val := by omega
        obtain ⟨_hi, hmem⟩ := hprefix i.val i.isLt k hki hi
        exact hkmissing hmem
      · intro hi
        by_contra hnot
        have hlt : i.val < k := hi
        exact (Nat.find_min hP hlt ⟨i.isLt, hnot⟩).elim
    have heven : ∀ i : Fin q, σ (evenPairPos i) ∈ U ↔ k ≤ i.val := by
      intro i
      rw [heven_iff_not_odd, hodd]
      exact not_lt
    refine ⟨k, Nat.le_of_lt hkq, ?_⟩
    ext x
    obtain ⟨p, rfl⟩ : ∃ p, σ p = x := ⟨σ.symm x, Equiv.apply_symm_apply σ x⟩
    rw [mem_parityCover_iff]
    let i : Fin q := pairIdx p
    by_cases hoddpos : p.val % 2 = 1
    · have hp : p = oddPairPos i := by
        apply Fin.ext
        dsimp only [pairIdx, oddPairPos, i]
        exact by omega
      constructor
      · intro hU
        have hi : i.val < k := (hodd i).mp (by rwa [← hp])
        apply Or.inl
        refine ⟨hoddpos, ?_⟩
        dsimp only [pairIdx, i] at hi ⊢
        exact hi
      · rintro (⟨_hodd, hlt⟩ | ⟨hevenpos, _hk⟩)
        · rw [hp]
          apply (hodd i).mpr
          dsimp only [pairIdx, i]
          exact hlt
        · exact by omega
    · have hevenpos : p.val % 2 = 0 := by omega
      have hp : p = evenPairPos i := by
        apply Fin.ext
        dsimp only [pairIdx, evenPairPos, i]
        exact by omega
      constructor
      · intro hU
        have hi : k ≤ i.val := (heven i).mp (by rwa [← hp])
        apply Or.inr
        refine ⟨hevenpos, ?_⟩
        dsimp only [pairIdx, i] at hi ⊢
        exact hi
      · rintro (⟨hoddpos', _hlt⟩ | ⟨_heven, hk⟩)
        · exact by omega
        · rw [hp]
          apply (heven i).mpr
          dsimp only [pairIdx, i]
          exact hk
  · have hall : ∀ i : Fin q, σ (oddPairPos i) ∈ U := by
      intro i
      by_contra hi
      exact hmissing ⟨i.val, i.isLt, hi⟩
    have hodd : ∀ i : Fin q, σ (oddPairPos i) ∈ U ↔ i.val < q := by
      intro i
      exact ⟨fun _hi => i.isLt, fun _hi => hall i⟩
    have heven : ∀ i : Fin q, σ (evenPairPos i) ∈ U ↔ q ≤ i.val := by
      intro i
      rw [heven_iff_not_odd, hodd]
      exact not_lt
    refine ⟨q, le_refl q, ?_⟩
    ext x
    obtain ⟨p, rfl⟩ : ∃ p, σ p = x := ⟨σ.symm x, Equiv.apply_symm_apply σ x⟩
    rw [mem_parityCover_iff]
    let i : Fin q := pairIdx p
    by_cases hoddpos : p.val % 2 = 1
    · have hp : p = oddPairPos i := by
        apply Fin.ext
        dsimp only [pairIdx, oddPairPos, i]
        exact by omega
      constructor
      · intro hU
        have hi : i.val < q := (hodd i).mp (by rwa [← hp])
        apply Or.inl
        refine ⟨hoddpos, ?_⟩
        dsimp only [pairIdx, i] at hi ⊢
        exact hi
      · rintro (⟨_hodd, hlt⟩ | ⟨hevenpos, hk⟩)
        · rw [hp]
          apply (hodd i).mpr
          dsimp only [pairIdx, i]
          exact hlt
        · have hilt : p.val / 2 < q := by omega
          exact by omega
    · have hevenpos : p.val % 2 = 0 := by omega
      have hp : p = evenPairPos i := by
        apply Fin.ext
        dsimp only [pairIdx, evenPairPos, i]
        exact by omega
      constructor
      · intro hU
        have hi : q ≤ i.val := (heven i).mp (by rwa [← hp])
        apply Or.inr
        refine ⟨hevenpos, ?_⟩
        dsimp only [pairIdx, i] at hi ⊢
        exact hi
      · rintro (⟨hoddpos', _hlt⟩ | ⟨_heven, hk⟩)
        · exact by omega
        · rw [hp]
          apply (heven i).mpr
          dsimp only [pairIdx, i]
          exact hk

/-- Isolation forces every adjacent pair of positions to meet the retained
set: otherwise swapping that outside pair gives a different word in the same
staircase block. -/
lemma positionCover_of_isolates {U : Finset (Fin (2 * q))}
    {σ : Equiv.Perm (Fin (2 * q))} (hisol : Isolates U σ) :
    PositionCover σ U := by
  intro p hp
  by_cases hpos : σ p ∈ U
  · exact Or.inl hpos
  · by_cases hsucc : σ (⟨p.val + 1, hp⟩ : Fin (2 * q)) ∈ U
    · exact Or.inr hsucc
    · let e : Edge (2 * q) := ⟨p, hp⟩
      have hsame : SameBlock U σ (σ * edgePerm e) := by
        apply sameBlock_mul_edgePerm_of_outside e
        · exact hpos
        · exact hsucc
      have heq : σ * edgePerm e = σ := hisol (σ * edgePerm e) hsame
      exact ((mul_edgePerm_ne_self σ e) heq).elim

/-- For staircase partitions, isolation and being a position cover are
equivalent. -/
lemma isolates_iff_positionCover {U : Finset (Fin (2 * q))}
    (σ : Equiv.Perm (Fin (2 * q))) :
    Isolates U σ ↔ PositionCover σ U := by
  constructor
  · exact positionCover_of_isolates
  · exact isolates_of_positionCover

/-- `MiddleStep` is symmetric because union is commutative. -/
lemma middleStep_symm' {α : Equiv.Perm (Fin (2 * q)) → F} {u : ℕ}
    {T V : Finset (Fin (2 * q))} (h : MiddleStep α q u T V) :
    MiddleStep α q u V T := by
  rcases h with ⟨hTcard, hVcard, hTdet, hVdet, hunion⟩
  refine ⟨hVcard, hTcard, hVdet, hTdet, ?_⟩
  rw [Finset.union_comm]
  exact hunion

/-- Detected middle paths can be traversed backwards. -/
lemma reflTransGen_middleStep_symm {α : Equiv.Perm (Fin (2 * q)) → F} {u : ℕ}
    {T V : Finset (Fin (2 * q))}
    (h : Relation.ReflTransGen (MiddleStep α q u) T V) :
    Relation.ReflTransGen (MiddleStep α q u) V T := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact Relation.ReflTransGen.refl
  | @head A C hAC hCB ih =>
      exact ih.trans (Relation.ReflTransGen.single (middleStep_symm' hAC))

/-- Any two explicit parity covers of one supported word are joined by a
detected middle path: go back to stage zero, then forward to the target. -/
theorem detected_parityCover_path_of_le {α : Equiv.Perm (Fin (2 * q)) → F}
    (σ : Equiv.Perm (Fin (2 * q))) (hσ : α σ ≠ 0) {k l : ℕ}
    (hk : k ≤ q) (hl : l ≤ q) :
    Relation.ReflTransGen (MiddleStep α q (q + 1))
      (parityCover σ k) (parityCover σ l) := by
  have hback : Relation.ReflTransGen (MiddleStep α q (q + 1))
      (parityCover σ k) (parityCover σ 0) :=
    reflTransGen_middleStep_symm (parityCover_path_aux σ hσ k hk)
  exact hback.trans (parityCover_path_aux σ hσ l hl)

/-- **Balanced minimal-complement connectivity.**  If `T` is an
inclusion-minimal detected `q`-set, the canonical balanced complement theorem
supplies one word `σ` isolated by both `T` and `Tᶜ`, with `α σ ≠ 0`.
Classification of minimum position covers puts both sets on the detected
parity path of `σ`, so `T` and `Tᶜ` lie in the same middle component. -/
theorem middlePath_of_minimalDetected_balanced {α : Equiv.Perm (Fin (2 * q)) → F}
    {T : Finset (Fin (2 * q))} (hTcard : T.card = q) (hdet : Detected α T)
    (hmin : ∀ a ∈ T, ¬ Detected α (T.erase a)) :
    Relation.ReflTransGen (MiddleStep α q (q + 1)) T Tᶜ := by
  obtain ⟨σ, hTisol, hCisol, hTne, _hCne⟩ :=
    Zpd.PaperM2.ComplementBoundary.exists_isolates_compl_of_minimalDetected_balanced
      hTcard hdet hmin
  have hα : α σ ≠ 0 := by
    rw [partSum_of_singleton α hTisol] at hTne
    exact hTne
  have hTcover : PositionCover σ T := positionCover_of_isolates hTisol
  have hCcover : PositionCover σ Tᶜ := positionCover_of_isolates hCisol
  have hCcard : Tᶜ.card = q := by
    rw [Finset.card_compl, Fintype.card_fin, hTcard]
    exact by omega
  obtain ⟨k, hk, rfl⟩ := eq_parityCover_of_positionCover_of_card σ hTcover hTcard
  obtain ⟨l, hl, hCeql⟩ := eq_parityCover_of_positionCover_of_card σ hCcover hCcard
  rw [hCeql]
  exact detected_parityCover_path_of_le σ hα hk hl

end Zpd.PaperM2.SupportedParityPath
