import Research.Zpd.PaperNullstellensatzM2FourCubeCoverCounting
import Research.Zpd.PaperNullstellensatzM2ThreeCubeCombination

/-! # Explicit transversals for three-pair matchings -/

open scoped BigOperators
open Classical

namespace Zpd.PaperM2.FourCubeGeometry

open Zpd.PaperM2.PartitionKernel
open Zpd.PaperM2.ThreeCubeCombination

variable {m : ℕ}

/-- The three pairs of a cardinality-three matching, via its canonical finite
equivalence. -/
noncomputable def threePairs (P : Finset (Finset (Fin m))) (hcard : P.card = 3) :
    Fin 3 → Finset (Fin m) :=
  fun i => ((P.equivFinOfCardEq hcard).symm i : Finset (Fin m))

lemma threePairs_mem (P : Finset (Finset (Fin m))) (hcard : P.card = 3) (i) :
    threePairs P hcard i ∈ P := by
  exact ((P.equivFinOfCardEq hcard).symm i).property

lemma threePairs_injective (P : Finset (Finset (Fin m))) (hcard : P.card = 3) :
    Function.Injective (threePairs P hcard) := by
  intro i j hij
  apply (P.equivFinOfCardEq hcard).symm.injective
  exact Subtype.ext hij

lemma threePairs_surjective (P : Finset (Finset (Fin m))) (hcard : P.card = 3)
    {p : Finset (Fin m)} (hp : p ∈ P) :
    ∃ i, threePairs P hcard i = p := by
  let ip : Fin 3 := P.equivFinOfCardEq hcard ⟨p,hp⟩
  refine ⟨ip, ?_⟩
  change ((P.equivFinOfCardEq hcard).symm ip : Finset (Fin m)) = p
  rw [show (P.equivFinOfCardEq hcard).symm ip = ⟨p,hp⟩ by
    exact (P.equivFinOfCardEq hcard).symm_apply_apply ⟨p,hp⟩]

/-- The selected left endpoint of a two-element set. -/
noncomputable def cardTwoLeft (s : Finset (Fin m)) (hs : s.card = 2) : Fin m :=
  Classical.choose (Finset.card_eq_two.mp hs)

/-- The selected right endpoint of a two-element set. -/
noncomputable def cardTwoRight (s : Finset (Fin m)) (hs : s.card = 2) : Fin m :=
  Classical.choose (Classical.choose_spec (Finset.card_eq_two.mp hs))

lemma cardTwo_ne (s : Finset (Fin m)) (hs : s.card = 2) :
    cardTwoLeft s hs ≠ cardTwoRight s hs := by
  exact (Classical.choose_spec (Classical.choose_spec (Finset.card_eq_two.mp hs))).1

lemma cardTwo_pair (s : Finset (Fin m)) (hs : s.card = 2) :
    s = {cardTwoLeft s hs, cardTwoRight s hs} := by
  exact (Classical.choose_spec (Classical.choose_spec (Finset.card_eq_two.mp hs))).2

/-- Explicit endpoints of the three pairs in a matching. -/
noncomputable def matchingEndpoints (P : Finset (Finset (Fin m)))
    (hP : PairMatching P) (hcard : P.card = 3) : EndpointPairs (Fin m) :=
  fun i b => if b then
    cardTwoRight (threePairs P hcard i) (hP.1 _ (threePairs_mem P hcard i))
  else
    cardTwoLeft (threePairs P hcard i) (hP.1 _ (threePairs_mem P hcard i))

lemma matchingEndpoints_ne (P : Finset (Finset (Fin m)))
    (hP : PairMatching P) (hcard : P.card = 3) (i) :
    matchingEndpoints P hP hcard i false ≠ matchingEndpoints P hP hcard i true := by
  simpa only [matchingEndpoints, Bool.false_eq_true,
    ite_false, ite_true] using
    (cardTwo_ne (threePairs P hcard i) (hP.1 _ (threePairs_mem P hcard i)))

lemma threePairs_eq_matchingEndpoints (P : Finset (Finset (Fin m)))
    (hP : PairMatching P) (hcard : P.card = 3) (i) :
    threePairs P hcard i =
      {matchingEndpoints P hP hcard i false, matchingEndpoints P hP hcard i true} := by
  simpa only [matchingEndpoints, Bool.false_eq_true,
    ite_false, ite_true] using
    (cardTwo_pair (threePairs P hcard i) (hP.1 _ (threePairs_mem P hcard i)))

lemma matchingEndpoints_mem (P : Finset (Finset (Fin m)))
    (hP : PairMatching P) (hcard : P.card = 3) (i) (b) :
    matchingEndpoints P hP hcard i b ∈ threePairs P hcard i := by
  rw [threePairs_eq_matchingEndpoints P hP hcard i]
  cases b <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]

lemma endpointsInjective_matchingEndpoints (P : Finset (Finset (Fin m)))
    (hP : PairMatching P) (hcard : P.card = 3) :
    EndpointsInjective (matchingEndpoints P hP hcard) := by
  rintro ⟨i,b⟩ ⟨j,c⟩ heq
  change matchingEndpoints P hP hcard i b = matchingEndpoints P hP hcard j c at heq
  have hij : i = j := by
    by_contra hne
    have hpne : threePairs P hcard i ≠ threePairs P hcard j := by
      intro hp
      exact hne (threePairs_injective P hcard hp)
    have hdis := hP.2 _ (threePairs_mem P hcard i) _ (threePairs_mem P hcard j) hpne
    have hi := matchingEndpoints_mem P hP hcard i b
    have hj := matchingEndpoints_mem P hP hcard j c
    rw [heq] at hi
    exact (Finset.disjoint_left.mp hdis hi) hj
  subst j
  cases b <;> cases c
  · rfl
  · exact (matchingEndpoints_ne P hP hcard i heq).elim
  · exact ((matchingEndpoints_ne P hP hcard i).symm heq).elim
  · rfl

/-- A selected transversal is the image of its three pair indices. -/
lemma choiceSet_eq_image (P : Finset (Finset (Fin m)))
    (hP : PairMatching P) (hcard : P.card = 3) (x : Fin 3 → Bool) :
    choiceSet (matchingEndpoints P hP hcard) x =
      Finset.univ.image (fun i => matchingEndpoints P hP hcard i (x i)) := by
  ext r
  rw [mem_choiceSet_iff]
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  apply exists_congr
  intro i
  exact eq_comm

/-- A selected transversal has exactly three labels. -/
lemma choiceSet_card (P : Finset (Finset (Fin m)))
    (hP : PairMatching P) (hcard : P.card = 3) (x : Fin 3 → Bool) :
    (choiceSet (matchingEndpoints P hP hcard) x).card = 3 := by
  rw [choiceSet_eq_image]
  have hinj : Function.Injective
      (fun i => matchingEndpoints P hP hcard i (x i)) := by
    intro i j hij
    have hglobal : (i,x i) = (j,x j) := by
      apply endpointsInjective_matchingEndpoints P hP hcard
      exact hij
    exact congrArg Prod.fst hglobal
  rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]

/-- Every selected transversal covers its own matching. -/
lemma pairCover_choiceSet_self (P : Finset (Finset (Fin m)))
    (hP : PairMatching P) (hcard : P.card = 3) (x : Fin 3 → Bool) :
    PairCover P (choiceSet (matchingEndpoints P hP hcard) x) := by
  intro p hp
  obtain ⟨i,rfl⟩ := threePairs_surjective P hcard hp
  refine ⟨matchingEndpoints P hP hcard i (x i), Finset.mem_inter.mpr ⟨?_, ?_⟩⟩
  · exact matchingEndpoints_mem P hP hcard i (x i)
  · exact mem_choiceSet_iff.mpr ⟨i,rfl⟩

/-- Explicit coverage agrees with ordinary pair-matching coverage. -/
lemma pairCover_choiceSet_iff_explicit (P Q : Finset (Finset (Fin m)))
    (hP : PairMatching P) (hQ : PairMatching Q)
    (hPcard : P.card = 3) (hQcard : Q.card = 3) (x : Fin 3 → Bool) :
    PairCover Q (choiceSet (matchingEndpoints P hP hPcard) x) ↔
      ExplicitCover (matchingEndpoints P hP hPcard)
        (matchingEndpoints Q hQ hQcard) x := by
  constructor
  · intro hcover j
    obtain ⟨r,hr⟩ := hcover _ (threePairs_mem Q hQcard j)
    have hrQ := (Finset.mem_inter.mp hr).1
    have hrT := (Finset.mem_inter.mp hr).2
    rw [threePairs_eq_matchingEndpoints Q hQ hQcard j] at hrQ
    simp only [Finset.mem_insert, Finset.mem_singleton] at hrQ
    rcases hrQ with rfl | rfl
    · exact Or.inl hrT
    · exact Or.inr hrT
  · intro hcover p hp
    obtain ⟨j,rfl⟩ := threePairs_surjective Q hQcard hp
    rcases hcover j with hj | hj
    · exact ⟨matchingEndpoints Q hQ hQcard j false,
        Finset.mem_inter.mpr ⟨matchingEndpoints_mem Q hQ hQcard j false,hj⟩⟩
    · exact ⟨matchingEndpoints Q hQ hQcard j true,
        Finset.mem_inter.mpr ⟨matchingEndpoints_mem Q hQ hQcard j true,hj⟩⟩

/-- Every minimum transversal is represented by binary endpoint choices. -/
lemma exists_choiceSet_eq_of_min_cover (P : Finset (Finset (Fin m)))
    (hP : PairMatching P) (hPcard : P.card = 3)
    {T : Finset (Fin m)} (hTcard : T.card = P.card) (hT : PairCover P T) :
    ∃ x : Fin 3 → Bool, T = choiceSet (matchingEndpoints P hP hPcard) x := by
  let x : Fin 3 → Bool := fun i =>
    if matchingEndpoints P hP hPcard i false ∈ T then false else true
  have hx : ∀ i, matchingEndpoints P hP hPcard i (x i) ∈ T := by
    intro i
    unfold x
    split_ifs with hf
    · exact hf
    · obtain ⟨r,hr⟩ := hT _ (threePairs_mem P hPcard i)
      have hrpair := (Finset.mem_inter.mp hr).1
      have hrT := (Finset.mem_inter.mp hr).2
      rw [threePairs_eq_matchingEndpoints P hP hPcard i] at hrpair
      simp only [Finset.mem_insert, Finset.mem_singleton] at hrpair
      rcases hrpair with rfl | rfl
      · exact (hf hrT).elim
      · exact hrT
  have hsub : choiceSet (matchingEndpoints P hP hPcard) x ⊆ T := by
    intro r hr
    obtain ⟨i,rfl⟩ := mem_choiceSet_iff.mp hr
    exact hx i
  refine ⟨x, (Finset.eq_of_subset_of_card_le hsub ?_).symm⟩
  rw [choiceSet_card, hTcard, hPcard]

/-- Unequal three-matchings have a selected transversal of the first which
misses the second. -/
lemma exists_uncovered_choiceSet_of_ne (P Q : Finset (Finset (Fin m)))
    (hP : PairMatching P) (hQ : PairMatching Q)
    (hPcard : P.card = 3) (hQcard : Q.card = 3) (hne : P ≠ Q) :
    ∃ x : Fin 3 → Bool, ¬ ExplicitCover (matchingEndpoints P hP hPcard)
      (matchingEndpoints Q hQ hQcard) x := by
  by_contra hnone
  push Not at hnone
  have hQP : Q = P := by
    apply pairMatching_eq_of_forall_minimumCover hP hQ (by rw [hPcard,hQcard])
    intro T hTcard hTP
    obtain ⟨x,hx⟩ := exists_choiceSet_eq_of_min_cover P hP hPcard hTcard hTP
    rw [hx]
    exact (pairCover_choiceSet_iff_explicit P Q hP hQ hPcard hQcard x).mpr (hnone x)
  exact hne hQP.symm

/-- Number of three matchings covered by an ordinary retained set. -/
noncomputable def matchingMultiplicity (P Q R S : Finset (Finset (Fin m)))
    (T : Finset (Fin m)) : ℕ :=
  (if PairCover Q T then 1 else 0) + (if PairCover R T then 1 else 0) +
    (if PairCover S T then 1 else 0)

/-- Four pairwise-distinct depth-three matchings have a minimum transversal of
the first covered by fewer than two of the other three. -/
theorem exists_minTransversal_multiplicity_lt_two
    (P Q R S : Finset (Finset (Fin m)))
    (hP : PairMatching P) (hQ : PairMatching Q)
    (hR : PairMatching R) (hS : PairMatching S)
    (hPcard : P.card = 3) (hQcard : Q.card = 3)
    (hRcard : R.card = 3) (hScard : S.card = 3)
    (hPQ : P ≠ Q) (hPR : P ≠ R) (hPS : P ≠ S) :
    ∃ T : Finset (Fin m), T.card = 3 ∧ PairCover P T ∧
      matchingMultiplicity P Q R S T < 2 := by
  have hproperQ := exists_uncovered_choiceSet_of_ne P Q hP hQ hPcard hQcard hPQ
  have hproperR := exists_uncovered_choiceSet_of_ne P R hP hR hPcard hRcard hPR
  have hproperS := exists_uncovered_choiceSet_of_ne P S hP hS hPcard hScard hPS
  obtain ⟨x,hx⟩ := exists_coverMultiplicity_lt_two
    (endpointsInjective_matchingEndpoints P hP hPcard)
    (endpointsInjective_matchingEndpoints Q hQ hQcard)
    (endpointsInjective_matchingEndpoints R hR hRcard)
    (endpointsInjective_matchingEndpoints S hS hScard)
    hproperQ hproperR hproperS
  refine ⟨choiceSet (matchingEndpoints P hP hPcard) x,
    choiceSet_card P hP hPcard x, pairCover_choiceSet_self P hP hPcard x, ?_⟩
  unfold matchingMultiplicity
  rw [pairCover_choiceSet_iff_explicit P Q hP hQ hPcard hQcard,
    pairCover_choiceSet_iff_explicit P R hP hR hPcard hRcard,
    pairCover_choiceSet_iff_explicit P S hP hS hPcard hScard]
  exact hx

end Zpd.PaperM2.FourCubeGeometry
