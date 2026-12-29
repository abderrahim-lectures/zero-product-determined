import Research.Zpd.PaperNullstellensatzM2FourCubeTemplateBound

/-! # Transport from explicit three-pair matchings to finite templates -/

open scoped BigOperators
open Classical

namespace Zpd.PaperM2.FourCubeGeometry

variable {α : Type*} [DecidableEq α]

/-- Three pairs, each represented by its two endpoint choices. -/
abbrev EndpointPairs (α : Type*) := Fin 3 → Bool → α

/-- The transversal selected by one binary choice per pair. -/
def choiceSet (P : EndpointPairs α) (x : Fin 3 → Bool) : Finset α :=
  {P 0 (x 0), P 1 (x 1), P 2 (x 2)}

/-- Coverage of every `Q` pair by the selected `P`-transversal. -/
def ExplicitCover (P Q : EndpointPairs α) (x : Fin 3 → Bool) : Prop :=
  ∀ j, Q j false ∈ choiceSet P x ∨ Q j true ∈ choiceSet P x

/-- Number of selected transversals covering `Q`. -/
noncomputable def explicitCoverCard (P Q : EndpointPairs α) : ℕ :=
  (Finset.univ.filter (fun x : Fin 3 → Bool => ExplicitCover P Q x)).card

/-- Code a label by its unique `P` endpoint, or by `none` when it lies outside
all three `P` pairs. -/
noncomputable def endpointCode (P : EndpointPairs α) (r : α) : TemplateCode :=
  if h : ∃ ib : Fin 3 × Bool, r = P ib.1 ib.2 then
    some (Classical.choose h)
  else none

/-- Injectivity of all six endpoints of a pair-matching. -/
def EndpointsInjective (P : EndpointPairs α) : Prop :=
  Function.Injective (fun ib : Fin 3 × Bool => P ib.1 ib.2)

/-- The code of a retained endpoint is exactly that endpoint. -/
lemma endpointCode_eq_some_iff {P : EndpointPairs α}
    (hP : EndpointsInjective P) (r : α) (ib : Fin 3 × Bool) :
    endpointCode P r = some ib ↔ r = P ib.1 ib.2 := by
  unfold endpointCode
  split_ifs with h
  · have hspec := Classical.choose_spec h
    constructor
    · intro heq
      have hchosen : Classical.choose h = ib := Option.some.inj heq
      rw [← hchosen]
      exact hspec
    · intro hr
      have hchosen : Classical.choose h = ib := by
        apply hP
        exact hspec.symm.trans hr
      rw [hchosen]
  · constructor
    · intro heq
      cases heq
    · intro hr
      exact (h ⟨ib,hr⟩).elim

/-- Membership in the selected three-element transversal. -/
lemma mem_choiceSet_iff {P : EndpointPairs α} {x : Fin 3 → Bool} {r : α} :
    r ∈ choiceSet P x ↔ ∃ i, r = P i (x i) := by
  unfold choiceSet
  constructor
  · intro hr
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with h | h | h
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩
    · exact ⟨2,h⟩
  · rintro ⟨i,rfl⟩
    fin_cases i
    · apply Finset.mem_insert.mpr
      exact Or.inl rfl
    · apply Finset.mem_insert.mpr
      exact Or.inr (Finset.mem_insert.mpr (Or.inl rfl))
    · apply Finset.mem_insert.mpr
      exact Or.inr (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr rfl)))

/-- Selection of a coded label agrees with membership in the transversal. -/
lemma codeSelected_endpointCode {P : EndpointPairs α}
    (hP : EndpointsInjective P) (x : Fin 3 → Bool) (r : α) :
    codeSelected x (endpointCode P r) = true ↔ r ∈ choiceSet P x := by
  cases hcode : endpointCode P r with
  | none =>
      constructor
      · intro hsel
        cases hsel
      · intro hr
        obtain ⟨i,rfl⟩ := mem_choiceSet_iff.mp hr
        have hsome : endpointCode P (P i (x i)) = some (i,x i) :=
          (endpointCode_eq_some_iff hP _ _).mpr rfl
        cases (hcode.symm.trans hsome)
  | some ib =>
      have hrP : r = P ib.1 ib.2 :=
        (endpointCode_eq_some_iff hP _ _).mp hcode
      constructor
      · intro hsel
        have hx : x ib.1 = ib.2 := beq_iff_eq.mp hsel
        apply mem_choiceSet_iff.mpr
        exact ⟨ib.1, hrP.trans (congrArg (P ib.1) hx.symm)⟩
      · intro hr
        obtain ⟨i,hi⟩ := mem_choiceSet_iff.mp hr
        have hib : ib = (i,x i) := by
          apply hP
          change P ib.1 ib.2 = P i (x i)
          exact hrP.symm.trans hi
        rw [hib]
        exact beq_iff_eq.mpr rfl

/-- Boolean coverage of all six codes is exactly explicit matching coverage. -/
lemma coverSix_endpointCodes {P Q : EndpointPairs α}
    (hP : EndpointsInjective P) (x : Fin 3 → Bool) :
    coverSix (endpointCode P (Q 0 false)) (endpointCode P (Q 0 true))
      (endpointCode P (Q 1 false)) (endpointCode P (Q 1 true))
      (endpointCode P (Q 2 false)) (endpointCode P (Q 2 true)) x = true ↔
        ExplicitCover P Q x := by
  simp only [coverSix, pairSelected, Bool.and_eq_true, Bool.or_eq_true,
    codeSelected_endpointCode hP]
  constructor
  · intro h j
    fin_cases j
    · exact h.1.1
    · exact h.1.2
    · exact h.2
  · intro h
    exact ⟨⟨h 0,h 1⟩,h 2⟩

/-- The coded and explicit cover counts coincide. -/
lemma explicitCoverCard_eq_coverCardSix {P Q : EndpointPairs α}
    (hP : EndpointsInjective P) :
    explicitCoverCard P Q =
      coverCardSix (endpointCode P (Q 0 false)) (endpointCode P (Q 0 true))
        (endpointCode P (Q 1 false)) (endpointCode P (Q 1 true))
        (endpointCode P (Q 2 false)) (endpointCode P (Q 2 true)) := by
  unfold explicitCoverCard coverCardSix
  apply congrArg Finset.card
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact (coverSix_endpointCodes hP x).symm

/-- Boolean code validity is nodup of the retained endpoint codes. -/
lemma validCodes_iff_nodup (l : List TemplateCode) :
    validCodes l = true ↔ (l.filterMap id).Nodup := by
  induction l with
  | nil => simp only [validCodes, List.filterMap_nil, List.nodup_nil]
  | cons a rest ih =>
      cases a with
      | none =>
          simpa only [validCodes, codeFresh, Bool.true_and, List.filterMap_cons,
            id_eq] using ih
      | some c =>
          simp [validCodes, codeFresh, List.contains_eq_mem, List.filterMap_cons,
            id_eq, ih]

/-- Six coded pairs from an injective endpoint matching form a valid template. -/
lemma validCodes_endpointCodes {P Q : EndpointPairs α}
    (hP : EndpointsInjective P) (hQ : EndpointsInjective Q) :
    validCodes [endpointCode P (Q 0 false), endpointCode P (Q 0 true),
      endpointCode P (Q 1 false), endpointCode P (Q 1 true),
      endpointCode P (Q 2 false), endpointCode P (Q 2 true)] = true := by
  rw [validCodes_iff_nodup]
  let positions : List (Fin 3 × Bool) :=
    [(0,false),(0,true),(1,false),(1,true),(2,false),(2,true)]
  have hpositions : positions.Nodup := by
    exact of_decide_eq_true rfl
  have hlist : [endpointCode P (Q 0 false), endpointCode P (Q 0 true),
      endpointCode P (Q 1 false), endpointCode P (Q 1 true),
      endpointCode P (Q 2 false), endpointCode P (Q 2 true)] =
        positions.map (fun ib => endpointCode P (Q ib.1 ib.2)) := by
    dsimp only [positions]
    rfl
  rw [hlist, List.filterMap_map]
  apply List.Nodup.filterMap _ hpositions
  intro a a' b hb hb'
  have ha : endpointCode P (Q a.1 a.2) = some b := by
    simpa only [Option.mem_def, Function.comp_apply, id_eq] using hb
  have ha' : endpointCode P (Q a'.1 a'.2) = some b := by
    simpa only [Option.mem_def, Function.comp_apply, id_eq] using hb'
  have hPa := (endpointCode_eq_some_iff hP _ _).mp ha
  have hPa' := (endpointCode_eq_some_iff hP _ _).mp ha'
  apply hQ
  exact hPa.trans hPa'.symm

/-- An explicit proper cover family has at most four transversals. -/
theorem explicitCoverCard_le_four {P Q : EndpointPairs α}
    (hP : EndpointsInjective P) (hQ : EndpointsInjective Q)
    (hproper : ∃ x : Fin 3 → Bool, ¬ ExplicitCover P Q x) :
    explicitCoverCard P Q ≤ 4 := by
  rw [explicitCoverCard_eq_coverCardSix hP]
  apply coverCardSix_le_four
  · exact validCodes_endpointCodes hP hQ
  · obtain ⟨x,hx⟩ := hproper
    refine ⟨x, ?_⟩
    have hiff := coverSix_endpointCodes (Q := Q) hP x
    cases hcover : coverSix (endpointCode P (Q 0 false))
      (endpointCode P (Q 0 true)) (endpointCode P (Q 1 false))
      (endpointCode P (Q 1 true)) (endpointCode P (Q 2 false))
      (endpointCode P (Q 2 true)) x with
    | false => rfl
    | true => exact (hx (hiff.mp hcover)).elim

end Zpd.PaperM2.FourCubeGeometry
