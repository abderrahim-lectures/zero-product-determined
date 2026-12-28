import Research.Zpd.PaperNullstellensatzM2DepthThreeLower
import Research.Zpd.PaperNullstellensatzM2MatchingCompletion

/-!
# P134: a three-cube case without a common triple cover

Two cubes cancelling on a common covered set have the same label matching.
Consequently, if three pairwise-distinct cube matchings have no common covered
set, detection of their signed sum is exactly the union of the three detection
families.  Matching completion then proves middle connectivity.  The argument
makes no detection-union assertion when all three matchings cover a set.
-/

open scoped BigOperators
open Classical

namespace Zpd.PaperM2.ThreeCubeCombination

open Zpd.PaperM2.PartitionKernel
open Zpd.PaperM2.CubeFiltration
open Zpd.PaperM2.GlobalCubeSign
open Zpd.PaperM2.DepthThreeLower
open Zpd.PaperM2.SupportSurgery

variable {F : Type*} [Field F]

/-- Detection of a sum when the right summand is undetected. -/
lemma detected_add_left_of_not_detected_right {m : ℕ}
    {p h : Equiv.Perm (Fin m) → F} {U : Finset (Fin m)}
    (hp : Detected p U) (hh : ¬ Detected h U) : Detected (p + h) U := by
  obtain ⟨σ, hσ⟩ := hp
  have hzero : partSum h U σ = 0 := by
    by_contra hne
    exact hh ⟨σ, hne⟩
  refine ⟨σ, ?_⟩
  rw [partSum_add, hzero, add_zero]
  exact hσ

/-- Detection of a sum when the left summand is undetected. -/
lemma detected_add_right_of_not_detected_left {m : ℕ}
    {p h : Equiv.Perm (Fin m) → F} {U : Finset (Fin m)}
    (hp : ¬ Detected p U) (hh : Detected h U) : Detected (p + h) U := by
  rw [add_comm]
  exact detected_add_left_of_not_detected_right hh hp

/-- A nonzero signed cube has the same detected sets as its unsigned cube. -/
lemma detected_cubeVec_of_detected_eval {m t : ℕ} (C : CubeTerm F m t)
    (hC : C.coeff ≠ 0) {U : Finset (Fin m)} (hdet : Detected (eval C) U) :
    Detected (cubeVec (F := F) C.edges C.base) U := by
  exact (detected_smul_iff_of_ne_zero hC U).mp hdet

/-- Two signed cubes cannot cancel on a common covered set if their label
matchings are different. -/
lemma cubePairs_eq_of_not_detected_eval_add_eval {m t : ℕ}
    (C D : CubeTerm F m t) (hC : C.coeff ≠ 0) (hD : D.coeff ≠ 0)
    {U : Finset (Fin m)}
    (hcoverC : EdgeCover C.edges C.base U) (hcoverD : EdgeCover D.edges D.base U)
    (hU : ¬ Detected (eval C + eval D) U) :
    cubePairs C.edges C.base = cubePairs D.edges D.base := by
  have hc : C.coeff⁻¹ * D.coeff ≠ 0 :=
    mul_ne_zero (inv_ne_zero hC) hD
  have hpair : ¬ Detected (cubeVec (F := F) C.edges C.base +
      (C.coeff⁻¹ * D.coeff) • cubeVec (F := F) D.edges D.base) U := by
    intro hdet
    apply hU
    have hscaled := Zpd.PaperM2.TwoCubeConnectivity.detected_smul_of_ne_zero
      hC hdet
    have heq : C.coeff • (cubeVec (F := F) C.edges C.base +
        (C.coeff⁻¹ * D.coeff) • cubeVec (F := F) D.edges D.base) =
        eval C + eval D := by
      unfold eval
      rw [smul_add, smul_smul, ← mul_assoc, mul_inv_cancel₀ hC, one_mul]
    rwa [heq] at hscaled
  exact Zpd.PaperM2.TwoCubeConnectivity.cubePairs_eq_of_not_detected_add_smul
    C.disjoint D.disjoint C.base D.base hc hcoverC hcoverD hpair

/-- If both signed cubes are detected, their pair is detected whenever their
matchings are distinct. -/
lemma detected_eval_pair_of_cubePairs_ne {m t : ℕ}
    (C D : CubeTerm F m t) (hC : C.coeff ≠ 0) (hD : D.coeff ≠ 0)
    (hne : cubePairs C.edges C.base ≠ cubePairs D.edges D.base)
    {U : Finset (Fin m)} (hCdet : Detected (eval C) U)
    (hDdet : Detected (eval D) U) : Detected (eval C + eval D) U := by
  by_contra hpair
  have hCu := detected_cubeVec_of_detected_eval C hC hCdet
  have hDu := detected_cubeVec_of_detected_eval D hD hDdet
  have hcoverC :=
    (detected_cubeVec_iff_edgeCover C.edges C.disjoint C.base U).mp hCu
  have hcoverD :=
    (detected_cubeVec_iff_edgeCover D.edges D.disjoint D.base U).mp hDu
  exact hne (cubePairs_eq_of_not_detected_eval_add_eval C D hC hD
    hcoverC hcoverD hpair)

/-- Exact detection union in the no-common-triple-cover case. -/
theorem detected_threeCube_iff_of_no_commonDetection {m t : ℕ}
    (C D E : CubeTerm F m t)
    (hno : ∀ U : Finset (Fin m), ¬
      (Detected (cubeVec (F := F) C.edges C.base) U ∧
       Detected (cubeVec (F := F) D.edges D.base) U ∧
       Detected (cubeVec (F := F) E.edges E.base) U))
    (hCD : cubePairs C.edges C.base ≠ cubePairs D.edges D.base)
    (hCE : cubePairs C.edges C.base ≠ cubePairs E.edges E.base)
    (hDE : cubePairs D.edges D.base ≠ cubePairs E.edges E.base)
    (hC : C.coeff ≠ 0) (hD : D.coeff ≠ 0) (hE : E.coeff ≠ 0)
    (U : Finset (Fin m)) :
    Detected (eval C + eval D + eval E) U ↔
      Detected (eval C) U ∨ Detected (eval D) U ∨ Detected (eval E) U := by
  constructor
  · intro hdet
    rcases detected_add_cases hdet with hCDdet | hEdet
    · rcases detected_add_cases hCDdet with hCdet | hDdet
      · exact Or.inl hCdet
      · exact Or.inr (Or.inl hDdet)
    · exact Or.inr (Or.inr hEdet)
  · have hfromC : Detected (eval C) U → Detected (eval C + eval D + eval E) U := by
      intro hCdet
      by_cases hDdet : Detected (eval D) U
      · by_cases hEdet : Detected (eval E) U
        · have hCu := detected_cubeVec_of_detected_eval C hC hCdet
          have hDu := detected_cubeVec_of_detected_eval D hD hDdet
          have hEu := detected_cubeVec_of_detected_eval E hE hEdet
          exact (hno U ⟨hCu, hDu, hEu⟩).elim
        · have hpair := detected_eval_pair_of_cubePairs_ne C D hC hD hCD hCdet hDdet
          exact detected_add_left_of_not_detected_right hpair hEdet
      · by_cases hEdet : Detected (eval E) U
        · have hpair := detected_eval_pair_of_cubePairs_ne C E hC hE hCE hCdet hEdet
          have hsum : Detected ((eval C + eval E) + eval D) U :=
            detected_add_left_of_not_detected_right hpair hDdet
          have heq : (eval C + eval E) + eval D = eval C + eval D + eval E := by
            abel
          rwa [heq] at hsum
        · have hpair : Detected (eval C + eval D) U :=
            detected_add_left_of_not_detected_right hCdet hDdet
          exact detected_add_left_of_not_detected_right hpair hEdet
    have hfromD : ¬ Detected (eval C) U → Detected (eval D) U →
        Detected (eval C + eval D + eval E) U := by
      intro hCnot hDdet
      by_cases hEdet : Detected (eval E) U
      · have hpair := detected_eval_pair_of_cubePairs_ne D E hD hE hDE hDdet hEdet
        have hsum : Detected (eval C + (eval D + eval E)) U :=
          detected_add_right_of_not_detected_left hCnot hpair
        have heq : eval C + (eval D + eval E) = eval C + eval D + eval E := by
          abel
        rwa [heq] at hsum
      · have hpair : Detected (eval C + eval D) U :=
          detected_add_right_of_not_detected_left hCnot hDdet
        exact detected_add_left_of_not_detected_right hpair hEdet
    have hfromE : ¬ Detected (eval C) U → ¬ Detected (eval D) U →
        Detected (eval E) U → Detected (eval C + eval D + eval E) U := by
      intro hCnot hDnot hEdet
      have hCDnot : ¬ Detected (eval C + eval D) U := by
        intro hdet
        rcases detected_add_cases hdet with hCdet | hDdet
        · exact hCnot hCdet
        · exact hDnot hDdet
      exact detected_add_right_of_not_detected_left hCDnot hEdet
    intro hunion
    rcases hunion with hCdet | hDdet | hEdet
    · exact hfromC hCdet
    · by_cases hCdet : Detected (eval C) U
      · exact hfromC hCdet
      · exact hfromD hCdet hDdet
    · by_cases hCdet : Detected (eval C) U
      · exact hfromC hCdet
      · by_cases hDdet : Detected (eval D) U
        · exact hfromD hCdet hDdet
        · exact hfromE hCdet hDdet hEdet

/-- **Three-cube connectivity without a common triple cover.**  The pairwise
matching-distinctness hypotheses are exact: a two-cover cancellation would
otherwise be possible.  No hypothesis is imposed on the field. -/
theorem middleConnected_threeCube_of_no_commonDetection {q t : ℕ}
    (C D E : CubeTerm F (2 * q) t)
    (hno : ∀ U : Finset (Fin (2 * q)), ¬
      (Detected (cubeVec (F := F) C.edges C.base) U ∧
       Detected (cubeVec (F := F) D.edges D.base) U ∧
       Detected (cubeVec (F := F) E.edges E.base) U))
    (hCD : cubePairs C.edges C.base ≠ cubePairs D.edges D.base)
    (hCE : cubePairs C.edges C.base ≠ cubePairs E.edges E.base)
    (hDE : cubePairs D.edges D.base ≠ cubePairs E.edges E.base)
    (hC : C.coeff ≠ 0) (hD : D.coeff ≠ 0) (hE : E.coeff ≠ 0) :
    MiddleConnected (eval C + eval D + eval E) q (q + 1) := by
  let Ms : Finset (Finset (Finset (Fin (2 * q)))) :=
    {cubePairs C.edges C.base, cubePairs D.edges D.base, cubePairs E.edges E.base}
  have hmatch : ∀ P ∈ Ms, PairMatching P := by
    intro P hP
    simp only [Ms, Finset.mem_insert, Finset.mem_singleton] at hP
    rcases hP with rfl | rfl | rfl
    · exact pairMatching_cubePairs C.disjoint C.base
    · exact pairMatching_cubePairs D.disjoint D.base
    · exact pairMatching_cubePairs E.disjoint E.base
  have hdet : MatchingFamilyDetected (eval C + eval D + eval E) Ms := by
    intro U
    rw [detected_threeCube_iff_of_no_commonDetection C D E hno hCD hCE hDE hC hD hE U]
    have hCiff : Detected (eval C) U ↔ PairCover (cubePairs C.edges C.base) U := by
      constructor
      · intro hCdet
        have hCu := detected_cubeVec_of_detected_eval C hC hCdet
        exact (matchingDetected_cubeVec C.disjoint C.base U).mp hCu
      · intro hcover
        have hCu : Detected (cubeVec (F := F) C.edges C.base) U :=
          (matchingDetected_cubeVec C.disjoint C.base U).mpr hcover
        exact (detected_smul_iff_of_ne_zero hC U).mpr hCu
    have hDiff : Detected (eval D) U ↔ PairCover (cubePairs D.edges D.base) U := by
      constructor
      · intro hDdet
        have hDu := detected_cubeVec_of_detected_eval D hD hDdet
        exact (matchingDetected_cubeVec D.disjoint D.base U).mp hDu
      · intro hcover
        have hDu : Detected (cubeVec (F := F) D.edges D.base) U :=
          (matchingDetected_cubeVec D.disjoint D.base U).mpr hcover
        exact (detected_smul_iff_of_ne_zero hD U).mpr hDu
    have hEiff : Detected (eval E) U ↔ PairCover (cubePairs E.edges E.base) U := by
      constructor
      · intro hEdet
        have hEu := detected_cubeVec_of_detected_eval E hE hEdet
        exact (matchingDetected_cubeVec E.disjoint E.base U).mp hEu
      · intro hcover
        have hEu : Detected (cubeVec (F := F) E.edges E.base) U :=
          (matchingDetected_cubeVec E.disjoint E.base U).mpr hcover
        exact (detected_smul_iff_of_ne_zero hE U).mpr hEu
    constructor
    · intro hunion
      rcases hunion with hCdet | hDdet | hEdet
      · refine ⟨cubePairs C.edges C.base, ?_, hCiff.mp hCdet⟩
        unfold Ms
        exact Finset.mem_insert_self _ _
      · refine ⟨cubePairs D.edges D.base, ?_, hDiff.mp hDdet⟩
        unfold Ms
        apply Finset.mem_insert_of_mem
        exact Finset.mem_insert_self _ _
      · refine ⟨cubePairs E.edges E.base, ?_, hEiff.mp hEdet⟩
        unfold Ms
        apply Finset.mem_insert_of_mem
        apply Finset.mem_insert_of_mem
        exact Finset.mem_singleton_self _
    · rintro ⟨P, hP, hcover⟩
      simp only [Ms, Finset.mem_insert, Finset.mem_singleton] at hP
      rcases hP with rfl | rfl | rfl
      · exact Or.inl (hCiff.mpr hcover)
      · exact Or.inr (Or.inl (hDiff.mpr hcover))
      · exact Or.inr (Or.inr (hEiff.mpr hcover))
  exact middleConnected_of_pairMatchingFamilyDetected hmatch hdet


/-- If every minimum transversal of `P` covers `R`, then every pair of `R`
is already a pair of `P`.  For `r ∈ R \ P`, choose from every `P`-pair a
label outside `r`; the resulting minimum transversal misses `r`. -/
theorem pairMatching_subset_of_forall_minimumCover {m : ℕ}
    {P R : Finset (Finset (Fin m))} (hP : PairMatching P) (hR : PairMatching R)
    (hcover : ∀ T : Finset (Fin m), T.card = P.card → PairCover P T → PairCover R T) :
    R ⊆ P := by
  intro r hrR
  by_contra hrP
  let x : {p // p ∈ P} → Fin m := fun p => Classical.choose (by
    have hpne : p.val ≠ r := by
      intro heq
      apply hrP
      rw [← heq]
      exact p.property
    have hnotSub : ¬ p.val ⊆ r := by
      intro hsub
      have hcard : r.card ≤ p.val.card := by
        rw [hP.1 p.val p.property, hR.1 r hrR]
      exact hpne (Finset.eq_of_subset_of_card_le hsub hcard)
    exact Finset.not_subset.mp hnotSub)
  have hx : ∀ p, x p ∈ p.val ∧ x p ∉ r := by
    intro p
    exact Classical.choose_spec (by
      have hpne : p.val ≠ r := by
        intro heq
        apply hrP
        rw [← heq]
        exact p.property
      have hnotSub : ¬ p.val ⊆ r := by
        intro hsub
        have hcard : r.card ≤ p.val.card := by
          rw [hP.1 p.val p.property, hR.1 r hrR]
        exact hpne (Finset.eq_of_subset_of_card_le hsub hcard)
      exact Finset.not_subset.mp hnotSub)
  have hxinj : Function.Injective x := by
    intro p q hpq
    apply Subtype.ext
    by_contra hne
    have hdis := hP.2 p.val p.property q.val q.property hne
    have hxp := (hx p).1
    have hxq := (hx q).1
    rw [hpq] at hxp
    exact (Finset.disjoint_left.mp hdis hxp) hxq
  let T : Finset (Fin m) := Finset.univ.image x
  have hTcard : T.card = P.card := by
    change (Finset.univ.image x).card = P.card
    rw [Finset.card_image_of_injective _ hxinj, Finset.card_univ]
    have hc := Fintype.card_subtype (fun p => p ∈ P)
    rw [filter_mem_eq] at hc
    exact hc
  have hTP : PairCover P T := by
    intro p hp
    let p' : {p // p ∈ P} := ⟨p, hp⟩
    refine ⟨x p', Finset.mem_inter.mpr ⟨(hx p').1, ?_⟩⟩
    exact Finset.mem_image.mpr ⟨p', Finset.mem_univ p', rfl⟩
  have hTR := hcover T hTcard hTP r hrR
  obtain ⟨z, hz⟩ := hTR
  have hzT : z ∈ T := (Finset.mem_inter.mp hz).2
  obtain ⟨p, _hp, hzx⟩ := Finset.mem_image.mp hzT
  have hznot : z ∉ r := by
    rw [← hzx]
    exact (hx p).2
  exact hznot (Finset.mem_inter.mp hz).1

/-- Equal-cardinality version: a matching whose pairs are covered by every
minimum transversal of another matching is exactly that matching. -/
theorem pairMatching_eq_of_forall_minimumCover {m : ℕ}
    {P R : Finset (Finset (Fin m))} (hP : PairMatching P) (hR : PairMatching R)
    (hcard : P.card = R.card)
    (hcover : ∀ T : Finset (Fin m), T.card = P.card → PairCover P T → PairCover R T) :
    R = P := by
  apply Finset.eq_of_subset_of_card_le
    (pairMatching_subset_of_forall_minimumCover hP hR hcover)
  rw [hcard]

/-- **Detected-triple-free three-cube sums repeat a matching.**  If all three
matchings were distinct, every minimum transversal of the first matching would
have to cover the second: otherwise either the first cube alone, or the first
and third together, would detect the sum.  The transversal-forcing lemma then
makes the first two matchings equal, a contradiction. -/
theorem not_pairwise_cubePairs_ne_of_not_detected_threeCube {m : ℕ}
    (C D E : CubeTerm F m 3)
    (hno : ∀ T : Finset (Fin m), T.card ≤ 3 →
      ¬ Detected (eval C + eval D + eval E) T)
    (hC : C.coeff ≠ 0) (hD : D.coeff ≠ 0) (hE : E.coeff ≠ 0) :
    ¬ (cubePairs C.edges C.base ≠ cubePairs D.edges D.base ∧
       cubePairs C.edges C.base ≠ cubePairs E.edges E.base ∧
       cubePairs D.edges D.base ≠ cubePairs E.edges E.base) := by
  rintro ⟨hCD, hCE, hDE⟩
  have hcommon : ∀ T : Finset (Fin m), T.card = (cubePairs C.edges C.base).card →
      PairCover (cubePairs C.edges C.base) T →
      PairCover (cubePairs D.edges D.base) T := by
    intro T hTcard hTC
    have hTdet : Detected (eval C) T :=
      (detected_smul_iff_of_ne_zero hC T).mpr
        ((matchingDetected_cubeVec C.disjoint C.base T).mpr hTC)
    have hTcard3 : T.card = 3 := by
      calc
        T.card = (cubePairs C.edges C.base).card := hTcard
        _ = C.edges.length := card_cubePairs C.disjoint C.base
        _ = 3 := C.length_eq
    have htotal : ¬ Detected (eval C + eval D + eval E) T := hno T hTcard3.le
    by_contra hTD
    have hDnot : ¬ Detected (eval D) T := by
      intro hDdet
      have hDu := detected_cubeVec_of_detected_eval D hD hDdet
      exact hTD ((matchingDetected_cubeVec D.disjoint D.base T).mp hDu)
    by_cases hTE : PairCover (cubePairs E.edges E.base) T
    · have hEdet : Detected (eval E) T :=
        (detected_smul_iff_of_ne_zero hE T).mpr
          ((matchingDetected_cubeVec E.disjoint E.base T).mpr hTE)
      have hpair := detected_eval_pair_of_cubePairs_ne C E hC hE hCE hTdet hEdet
      have hsum : Detected ((eval C + eval E) + eval D) T :=
        detected_add_left_of_not_detected_right hpair hDnot
      have heq : (eval C + eval E) + eval D = eval C + eval D + eval E := by
        abel
      exact htotal (heq ▸ hsum)
    · have hEnot : ¬ Detected (eval E) T := by
        intro hEdet
        have hEu := detected_cubeVec_of_detected_eval E hE hEdet
        exact hTE ((matchingDetected_cubeVec E.disjoint E.base T).mp hEu)
      have hpair : Detected (eval C + eval D) T :=
        detected_add_left_of_not_detected_right hTdet hDnot
      exact htotal (detected_add_left_of_not_detected_right hpair hEnot)
  have hDC : cubePairs D.edges D.base = cubePairs C.edges C.base := by
    apply pairMatching_eq_of_forall_minimumCover
      (pairMatching_cubePairs C.disjoint C.base)
      (pairMatching_cubePairs D.disjoint D.base)
    · rw [card_cubePairs C.disjoint C.base, card_cubePairs D.disjoint D.base,
        C.length_eq, D.length_eq]
    · exact hcommon
  exact hCD hDC.symm


/-- Higher-detected form: if every detected set has more than three labels,
a sum of three signed depth-three cubes has a repeated label matching. -/
theorem cubePairs_eq_or_eq_or_eq_of_higherDetected_threeCube {m : ℕ}
    (C D E : CubeTerm F m 3)
    (hhigher : ∀ T : Finset (Fin m), Detected (eval C + eval D + eval E) T →
      3 < T.card)
    (hC : C.coeff ≠ 0) (hD : D.coeff ≠ 0) (hE : E.coeff ≠ 0) :
    cubePairs C.edges C.base = cubePairs D.edges D.base ∨
    cubePairs C.edges C.base = cubePairs E.edges E.base ∨
    cubePairs D.edges D.base = cubePairs E.edges E.base := by
  have hno : ∀ T : Finset (Fin m), T.card ≤ 3 →
      ¬ Detected (eval C + eval D + eval E) T := by
    intro T hTcard hdet
    exact (Nat.not_lt_of_ge hTcard) (hhigher T hdet)
  by_contra hne
  push Not at hne
  exact not_pairwise_cubePairs_ne_of_not_detected_threeCube C D E hno hC hD hE hne


/-- Pairwise-distinct depth-three matchings force a detected triple in every
sum of three nonzero signed cubes. -/
theorem exists_detected_card_le_three_of_pairwise_cubePairs_ne {m : ℕ}
    (C D E : CubeTerm F m 3)
    (hCD : cubePairs C.edges C.base ≠ cubePairs D.edges D.base)
    (hCE : cubePairs C.edges C.base ≠ cubePairs E.edges E.base)
    (hDE : cubePairs D.edges D.base ≠ cubePairs E.edges E.base)
    (hC : C.coeff ≠ 0) (hD : D.coeff ≠ 0) (hE : E.coeff ≠ 0) :
    ∃ T : Finset (Fin m), Detected (eval C + eval D + eval E) T ∧ T.card ≤ 3 := by
  by_contra hnone
  push Not at hnone
  have hno : ∀ T : Finset (Fin m), T.card ≤ 3 →
      ¬ Detected (eval C + eval D + eval E) T := by
    intro T hTcard hdet
    exact (Nat.not_lt_of_ge hTcard) (hnone T hdet)
  exact not_pairwise_cubePairs_ne_of_not_detected_threeCube C D E hno hC hD hE
    ⟨hCD, hCE, hDE⟩

/-- Unconditional pure-partition special case: at an even boundary, a source
which is a sum of three nonzero signed depth-three cubes with pairwise
distinct matchings is proportional to its target. -/
theorem exists_smul_of_partitionProp_of_threeCube_pairwise_ne {q : ℕ}
    (C D E : CubeTerm F (2 * q) 3) (β : Equiv.Perm (Fin (2 * q)) → F)
    (hP : PartitionProp (eval C + eval D + eval E) β (q + 2))
    (hCD : cubePairs C.edges C.base ≠ cubePairs D.edges D.base)
    (hCE : cubePairs C.edges C.base ≠ cubePairs E.edges E.base)
    (hDE : cubePairs D.edges D.base ≠ cubePairs E.edges E.base)
    (hC : C.coeff ≠ 0) (hD : D.coeff ≠ 0) (hE : E.coeff ≠ 0) :
    ∃ lam : F, β = lam • (eval C + eval D + eval E) := by
  obtain ⟨T, hTdet, hTcard⟩ := exists_detected_card_le_three_of_pairwise_cubePairs_ne
    C D E hCD hCE hDE hC hD hE
  apply exists_smul_of_detected_of_two_mul_bound hP hTdet
  have hbound : 2 * q + T.card < 2 * (q + 2) := by omega
  exact hbound

end Zpd.PaperM2.ThreeCubeCombination
