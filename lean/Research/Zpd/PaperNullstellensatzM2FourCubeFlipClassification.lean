import Research.Zpd.PaperNullstellensatzM2FourCubePairedGeometryAlternative
import Research.Zpd.PaperNullstellensatzM2OrientedFreeMoveResidual

/-!
# Edge-flip classification of paired four-cube geometry

`SamePairedPosImage` is weaker than `OrientedPairedBase` in exactly two ways:
the edge list may be permuted, and the two labels on an edge may be reversed.
There is no other paired-label freedom.  We prove this equivalence for common-
matching cubes and then strengthen the sharp-residual perfect-matching
alternative by recording the resulting normal form on both matched couples.

The free-label separator is retained separately.  In particular, this module
does not infer cancellation from a matched couple and does not claim that all
four cubes have one oriented paired base.
-/

open scoped BigOperators
open Classical

namespace Zpd.PaperM2.FourCubeFlipClassification

open Zpd.PaperM2.PartitionKernel
open Zpd.PaperM2.CubeFiltration
open Zpd.PaperM2.GlobalCubeSign
open Zpd.PaperM2.TwoCubeConnectivity
open Zpd.PaperM2.FourCubeUnpairedSeparator
open Zpd.PaperM2.FourCubePairImageResidual
open Zpd.PaperM2.FourCubeSharpResidual
open Zpd.PaperM2.FourCubePairedGeometryAlternative
open Zpd.PaperM2.TerminalFreeResidual

universe u
variable {F : Type u} [Field F]

/-- On an edge of `C`, a common label matching and equal paired position images
force the same edge slot in `D`, carrying the same unordered label pair. -/
lemma edge_mem_and_pair_eq_of_commonMatching_of_samePairedPosImage
    {m t : ℕ} (C D : CubeTerm F m t)
    (hP : cubePairs C.edges C.base = cubePairs D.edges D.base)
    (hpaired : SamePairedPosImage C D)
    {e : Edge m} (he : e ∈ C.edges) :
    e ∈ D.edges ∧ edgeLabelPair C.base e = edgeLabelPair D.base e := by
  have hp : edgeLabelPair C.base e ∈ cubePairs D.edges D.base := by
    rw [← hP]
    exact mem_cubePairs.mpr ⟨e, he, rfl⟩
  obtain ⟨f, hf, hpair⟩ := mem_cubePairs.mp hp
  have hrC : PairedAt C.edges C.base (C.base e.pos) :=
    ⟨e, he, Or.inl rfl⟩
  have hrD : C.base e.pos = D.base f.pos ∨ C.base e.pos = D.base f.succ := by
    have hmem : C.base e.pos ∈ edgeLabelPair D.base f := by
      rw [← hpair, edgeLabelPair_eq_pair]
      exact Finset.mem_insert_self _ _
    rw [edgeLabelPair_eq_pair] at hmem
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hmem
  have hvals : ({e.pos.val, e.succ.val} : Finset ℕ) =
      {f.pos.val, f.succ.val} := by
    rw [← posImage_eq_of_paired (F := F) C.disjoint C.base he (Or.inl rfl),
      hpaired (C.base e.pos) hrC,
      posImage_eq_of_paired (F := F) D.disjoint D.base hf hrD]
  have hef : e = f := edge_eq_of_val_pair_eq hvals
  subst f
  exact ⟨hf, hpair⟩

/-- The underlying edge lists are equal up to permutation.  Literal equality
cannot be inferred because neither `cubePairs` nor `posImage` sees list order. -/
lemma edges_perm_of_commonMatching_of_samePairedPosImage
    {m t : ℕ} (C D : CubeTerm F m t)
    (hP : cubePairs C.edges C.base = cubePairs D.edges D.base)
    (hpaired : SamePairedPosImage C D) :
    C.edges.Perm D.edges := by
  apply List.perm_of_nodup_nodup_toFinset_eq
    (nodup_of_disjointEdges C.disjoint) (nodup_of_disjointEdges D.disjoint)
  apply List.toFinset.ext
  intro e
  constructor
  · intro he
    exact (edge_mem_and_pair_eq_of_commonMatching_of_samePairedPosImage
      C D hP hpaired he).1
  · intro he
    exact (edge_mem_and_pair_eq_of_commonMatching_of_samePairedPosImage
      D C hP.symm (samePairedPosImage_symm hP hpaired) he).1

/-- Paired bases up to permuting the edge list and independently reversing
edge orientations.  The label pair in every edge slot is unchanged. -/
def PairedBaseUpToFlips {m t : ℕ} (C D : CubeTerm F m t) : Prop :=
  C.edges.Perm D.edges ∧
    ∀ e ∈ C.edges, edgeLabelPair C.base e = edgeLabelPair D.base e

/-- Every paired base up to flips has the same label matching. -/
lemma cubePairs_eq_of_pairedBaseUpToFlips {m t : ℕ} {C D : CubeTerm F m t}
    (h : PairedBaseUpToFlips C D) :
    cubePairs C.edges C.base = cubePairs D.edges D.base := by
  apply Finset.ext
  intro p
  constructor
  · intro hp
    obtain ⟨e, he, hpair⟩ := mem_cubePairs.mp hp
    apply mem_cubePairs.mpr
    exact ⟨e, h.1.mem_iff.mp he, hpair.trans (h.2 e he)⟩
  · intro hp
    obtain ⟨e, he, hpair⟩ := mem_cubePairs.mp hp
    apply mem_cubePairs.mpr
    have heC : e ∈ C.edges := h.1.mem_iff.mpr he
    exact ⟨e, heC, hpair.trans (h.2 e heC).symm⟩

/-- Every paired base up to flips has identical paired position images. -/
lemma samePairedPosImage_of_pairedBaseUpToFlips {m t : ℕ} {C D : CubeTerm F m t}
    (h : PairedBaseUpToFlips C D) : SamePairedPosImage C D := by
  intro r hr
  obtain ⟨e, he, hre⟩ := hr
  have heD : e ∈ D.edges := h.1.mem_iff.mp he
  have hreD : r = D.base e.pos ∨ r = D.base e.succ := by
    have hmem : r ∈ edgeLabelPair D.base e := by
      rw [← h.2 e he, edgeLabelPair_eq_pair]
      rcases hre with hpos | hsucc
      · rw [hpos]
        exact Finset.mem_insert_self _ _
      · rw [hsucc]
        exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    rw [edgeLabelPair_eq_pair] at hmem
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hmem
  rw [posImage_eq_of_paired C.disjoint C.base he hre,
    posImage_eq_of_paired D.disjoint D.base heD hreD]

/-- **Exact paired-base classification.**  A common label matching together
with equal paired position images is equivalent to equality of the edge lists
up to permutation and of the label pair in every edge slot. -/
theorem pairedBaseUpToFlips_iff_commonMatching_and_samePairedPosImage
    {m t : ℕ} (C D : CubeTerm F m t) :
    PairedBaseUpToFlips C D ↔
      cubePairs C.edges C.base = cubePairs D.edges D.base ∧
        SamePairedPosImage C D := by
  constructor
  · intro h
    exact ⟨cubePairs_eq_of_pairedBaseUpToFlips h,
      samePairedPosImage_of_pairedBaseUpToFlips h⟩
  · rintro ⟨hP, hpaired⟩
    refine ⟨edges_perm_of_commonMatching_of_samePairedPosImage C D hP hpaired, ?_⟩
    intro e he
    exact (edge_mem_and_pair_eq_of_commonMatching_of_samePairedPosImage
      C D hP hpaired he).2

/-- Symmetry of the permutation-and-flip normal form. -/
lemma pairedBaseUpToFlips_symm {m t : ℕ} {C D : CubeTerm F m t}
    (h : PairedBaseUpToFlips C D) : PairedBaseUpToFlips D C := by
  refine ⟨h.1.symm, ?_⟩
  intro e he
  have heC : e ∈ C.edges := h.1.mem_iff.mpr he
  exact (h.2 e heC).symm

/-- Transitivity of the permutation-and-flip normal form. -/
lemma pairedBaseUpToFlips_trans {m t : ℕ} {C D E : CubeTerm F m t}
    (hCD : PairedBaseUpToFlips C D) (hDE : PairedBaseUpToFlips D E) :
    PairedBaseUpToFlips C E := by
  refine ⟨hCD.1.trans hDE.1, ?_⟩
  intro e he
  have heD : e ∈ D.edges := hCD.1.mem_iff.mp he
  exact (hCD.2 e he).trans (hDE.2 e heD)

/-- Oriented paired bases are a special case of the flip normal form. -/
lemma pairedBaseUpToFlips_of_orientedPairedBase {m t : ℕ} {C D : CubeTerm F m t}
    (h : OrientedPairedBase C D) : PairedBaseUpToFlips C D := by
  exact (pairedBaseUpToFlips_iff_commonMatching_and_samePairedPosImage C D).mpr
    ⟨cubePairs_eq_of_orientedPairedBase h,
      fun _ hr => posImage_eq_of_paired_of_orientedPairedBase h hr⟩

/-- Replace a cube's edge list by a permutation, retaining its coefficient and
base word.  Disjointness and depth are transported by the permutation. -/
def permuteEdges {m t : ℕ} (C : CubeTerm F m t) (l : List (Edge m))
    (p : C.edges.Perm l) : CubeTerm F m t where
  coeff := C.coeff
  edges := l
  base := C.base
  disjoint := disjointEdges_of_perm p C.disjoint
  length_eq := p.length_eq.symm.trans C.length_eq

/-- Edge-list permutation preserves the cube vector literally. -/
lemma cubeVec_permuteEdges {m t : ℕ} (C : CubeTerm F m t) (l : List (Edge m))
    (p : C.edges.Perm l) :
    cubeVec (F := F) (permuteEdges C l p).edges (permuteEdges C l p).base =
      cubeVec (F := F) C.edges C.base := by
  exact (cubeVec_eq_of_perm p C.disjoint (disjointEdges_of_perm p C.disjoint)
    C.base).symm

/-- Edge-list permutation preserves signed evaluation. -/
lemma eval_permuteEdges {m t : ℕ} (C : CubeTerm F m t) (l : List (Edge m))
    (p : C.edges.Perm l) : eval (permuteEdges C l p) = eval C := by
  unfold eval
  rw [cubeVec_permuteEdges C l p]
  rfl

/-- Edge-list permutation preserves every global position image. -/
lemma posImage_permuteEdges {m t : ℕ} (C : CubeTerm F m t) (l : List (Edge m))
    (p : C.edges.Perm l) (r : Fin m) :
    posImage (F := F) (permuteEdges C l p).edges (permuteEdges C l p).base r =
      posImage (F := F) C.edges C.base r := by
  unfold posImage
  rw [cubeVec_permuteEdges C l p]

/-- Edge-list permutation preserves the label matching. -/
lemma cubePairs_permuteEdges {m t : ℕ} (C : CubeTerm F m t) (l : List (Edge m))
    (p : C.edges.Perm l) :
    cubePairs (permuteEdges C l p).edges (permuteEdges C l p).base =
      cubePairs C.edges C.base := by
  apply Finset.ext
  intro pair
  constructor
  · intro hp
    obtain ⟨e, he, hpair⟩ := mem_cubePairs.mp hp
    exact mem_cubePairs.mpr ⟨e, p.mem_iff.mpr he, hpair⟩
  · intro hp
    obtain ⟨e, he, hpair⟩ := mem_cubePairs.mp hp
    exact mem_cubePairs.mpr ⟨e, p.mem_iff.mp he, hpair⟩

/-- A permuted cube is a permutation-and-flip mate of the original cube. -/
lemma pairedBaseUpToFlips_permuteEdges {m t : ℕ} (C : CubeTerm F m t)
    (l : List (Edge m)) (p : C.edges.Perm l) :
    PairedBaseUpToFlips C (permuteEdges C l p) := by
  exact ⟨p, fun _ _ => rfl⟩

/-- If a permutation-and-flip mate is not oriented, then either its edge order
is nontrivial or some edge is exactly reversed.  This is the complete
non-oriented alternative; free positions are unrestricted. -/
theorem edges_ne_or_exists_reversed_edge_of_not_orientedPairedBase
    {m t : ℕ} {C D : CubeTerm F m t}
    (h : PairedBaseUpToFlips C D) (hnor : ¬ OrientedPairedBase C D) :
    C.edges ≠ D.edges ∨
      ∃ e ∈ C.edges, D.base e.pos = C.base e.succ ∧
        D.base e.succ = C.base e.pos := by
  by_cases hedges : C.edges = D.edges
  · by_cases hreverse : ∃ e ∈ C.edges, D.base e.pos = C.base e.succ ∧
        D.base e.succ = C.base e.pos
    · exact Or.inr hreverse
    · exfalso
      apply hnor
      refine ⟨hedges, ?_⟩
      intro e he
      have hp : ({C.base e.pos, C.base e.succ} : Finset (Fin m)) =
          {D.base e.pos, D.base e.succ} := by
        rw [← edgeLabelPair_eq_pair, ← edgeLabelPair_eq_pair]
        exact h.2 e he
      rcases pair_endpoint_relations hp with hagree | hswap
      · exact ⟨hagree.1.symm, hagree.2.symm⟩
      · exact (hreverse ⟨e, he, hswap⟩).elim
  · exact Or.inl hedges

/-- A paired free mate together with its exact permutation-and-flip paired
base normal form. -/
def ClassifiedPairedFreeMate {m t : ℕ} (C D : CubeTerm F m t) : Prop :=
  PairedFreeMate C D ∧ PairedBaseUpToFlips C D

/-- The paired part of a `PairedFreeMate` supplies the flip classification. -/
lemma classifiedPairedFreeMate_of_commonMatching {m t : ℕ} {C D : CubeTerm F m t}
    (hP : cubePairs C.edges C.base = cubePairs D.edges D.base)
    (h : PairedFreeMate C D) : ClassifiedPairedFreeMate C D := by
  exact ⟨h, (pairedBaseUpToFlips_iff_commonMatching_and_samePairedPosImage
    C D).mpr ⟨hP, h.1⟩⟩

/-- A classified mate is either oriented, has nontrivial edge order, or has an
explicit reversed edge.  Its free-label separator remains available in all
three cases. -/
theorem oriented_or_edges_ne_or_exists_reversed_edge_of_classifiedPairedFreeMate
    {m t : ℕ} {C D : CubeTerm F m t} (h : ClassifiedPairedFreeMate C D) :
    OrientedPairedBase C D ∨ C.edges ≠ D.edges ∨
      ∃ e ∈ C.edges, D.base e.pos = C.base e.succ ∧
        D.base e.succ = C.base e.pos := by
  by_cases hor : OrientedPairedBase C D
  · exact Or.inl hor
  · exact Or.inr (edges_ne_or_exists_reversed_edge_of_not_orientedPairedBase h.2 hor)

/-- **Sharp-residual normal form, valid for every `q`, hence in particular for
`q ≥ 5`.**  The P151 perfect matching is upgraded so that both couples retain
their actual free separators and are classified up to edge permutation and
independent edge reversal.  No cross-couple orientation is asserted. -/
theorem exists_classifiedPairedFreeMate_perfectMatching_of_sharpResidual
    {q : ℕ} (C D E G : CubeTerm F (2 * q) 3)
    (hres : FourCubeSharpResidual C D E G)
    (hcommon : cubePairs C.edges C.base = cubePairs D.edges D.base ∧
      cubePairs C.edges C.base = cubePairs E.edges E.base ∧
      cubePairs C.edges C.base = cubePairs G.edges G.base)
    (hhigher : ∀ T : Finset (Fin (2 * q)),
      Detected (eval C + eval D + eval E + eval G) T → 3 < T.card)
    (hC : C.coeff ≠ 0) (hD : D.coeff ≠ 0) (hE : E.coeff ≠ 0)
    (hG : G.coeff ≠ 0) :
    (ClassifiedPairedFreeMate C D ∧ ClassifiedPairedFreeMate E G) ∨
      (ClassifiedPairedFreeMate C E ∧ ClassifiedPairedFreeMate D G) ∨
      (ClassifiedPairedFreeMate C G ∧ ClassifiedPairedFreeMate D E) := by
  obtain ⟨hCD, hCE, hCG⟩ := hcommon
  rcases exists_pairedFreeMate_perfectMatching_of_sharpResidual
    C D E G hres ⟨hCD, hCE, hCG⟩ hhigher hC hD hE hG with hp | hp | hp
  · exact Or.inl ⟨classifiedPairedFreeMate_of_commonMatching hCD hp.1,
      classifiedPairedFreeMate_of_commonMatching (hCE.symm.trans hCG) hp.2⟩
  · exact Or.inr (Or.inl ⟨classifiedPairedFreeMate_of_commonMatching hCE hp.1,
      classifiedPairedFreeMate_of_commonMatching (hCD.symm.trans hCG) hp.2⟩)
  · exact Or.inr (Or.inr ⟨classifiedPairedFreeMate_of_commonMatching hCG hp.1,
      classifiedPairedFreeMate_of_commonMatching (hCD.symm.trans hCE) hp.2⟩)

/-- An explicit disagreement at a label paired by the first cube. -/
def PairedImageDiscrepancy {m t : ℕ} (C D : CubeTerm F m t) : Prop :=
  ∃ r, PairedAt C.edges C.base r ∧
    posImage (F := F) C.edges C.base r ≠ posImage (F := F) D.edges D.base r

/-- A paired-label discrepancy rules out the permutation-and-flip normal form. -/
lemma not_pairedBaseUpToFlips_of_pairedImageDiscrepancy
    {m t : ℕ} {C D : CubeTerm F m t}
    (h : PairedImageDiscrepancy C D) : ¬ PairedBaseUpToFlips C D := by
  intro hflip
  obtain ⟨r, hr, hne⟩ := h
  exact hne (samePairedPosImage_of_pairedBaseUpToFlips hflip r hr)

/-- Exact two-cube alternative in a sharp common-matching configuration:
either a classified free mate, or a genuine paired-label discrepancy outside
the permutation-and-flip class. -/
def SharpPairAlternative {m t : ℕ} (C D : CubeTerm F m t) : Prop :=
  ClassifiedPairedFreeMate C D ∨
    (PairedImageDiscrepancy C D ∧ ¬ PairedBaseUpToFlips C D)

/-- Different global position images split according to whether all paired
images agree.  If they do, P151 supplies a free separator; if they do not, a
paired label itself witnesses the discrepancy. -/
theorem sharpPairAlternative_of_commonMatching_of_posImage_ne
    {m t : ℕ} (C D : CubeTerm F m t)
    (hP : cubePairs C.edges C.base = cubePairs D.edges D.base)
    (hne : ¬ ∀ r, posImage (F := F) C.edges C.base r =
      posImage (F := F) D.edges D.base r) :
    SharpPairAlternative C D := by
  by_cases hpaired : SamePairedPosImage C D
  · exact Or.inl (classifiedPairedFreeMate_of_commonMatching hP
      (pairedFreeMate_of_samePairedPosImage_of_ne C D hP hpaired hne))
  · right
    have hdiscrepancy : PairedImageDiscrepancy C D := by
      unfold SamePairedPosImage at hpaired
      push Not at hpaired
      exact hpaired
    exact ⟨hdiscrepancy, not_pairedBaseUpToFlips_of_pairedImageDiscrepancy
      hdiscrepancy⟩

/-- All six pairs carry the exact sharp-pair alternative. -/
def PairwiseSharpPairAlternative {m t : ℕ}
    (C D E G : CubeTerm F m t) : Prop :=
  SharpPairAlternative C D ∧ SharpPairAlternative C E ∧
    SharpPairAlternative C G ∧ SharpPairAlternative D E ∧
    SharpPairAlternative D G ∧ SharpPairAlternative E G

/-- **Six-pair sharp-residual classification.**  In the common-matching
branch, every pair is either a flip-classified free mate or has an explicit
paired-label discrepancy which rules out the flip normal form.  This retains
both the single paired-geometry class and mixed cross-couple geometries. -/
theorem pairwiseSharpPairAlternative_of_sharpResidual
    {q : ℕ} (C D E G : CubeTerm F (2 * q) 3)
    (hres : FourCubeSharpResidual C D E G)
    (hcommon : cubePairs C.edges C.base = cubePairs D.edges D.base ∧
      cubePairs C.edges C.base = cubePairs E.edges E.base ∧
      cubePairs C.edges C.base = cubePairs G.edges G.base) :
    PairwiseSharpPairAlternative C D E G := by
  obtain ⟨hCD, hCE, hCG⟩ := hcommon
  obtain ⟨hCDne, hCEne, hCGne, hDEne, hDGne, hEGne⟩ := hres.2 ⟨hCD, hCE, hCG⟩
  exact ⟨sharpPairAlternative_of_commonMatching_of_posImage_ne C D hCD hCDne,
    sharpPairAlternative_of_commonMatching_of_posImage_ne C E hCE hCEne,
    sharpPairAlternative_of_commonMatching_of_posImage_ne C G hCG hCGne,
    sharpPairAlternative_of_commonMatching_of_posImage_ne D E
      (hCD.symm.trans hCE) hDEne,
    sharpPairAlternative_of_commonMatching_of_posImage_ne D G
      (hCD.symm.trans hCG) hDGne,
    sharpPairAlternative_of_commonMatching_of_posImage_ne E G
      (hCE.symm.trans hCG) hEGne⟩

/-- The second canonical q=5 cube with its edge list reversed.  Its evaluation
and all position images are unchanged, but its literal edge order is not. -/
def qFiveC1Reversed : CubeTerm (ZMod 2) 10 3 :=
  permuteEdges qFiveC1 qFiveC1.edges.reverse qFiveC1.edges.reverse_perm.symm

/-- Common matching of the reversed-list q=5 configuration. -/
lemma qFiveReversedCommonMatching :
    cubePairs qFiveC0.edges qFiveC0.base =
      cubePairs qFiveC1Reversed.edges qFiveC1Reversed.base ∧
    cubePairs qFiveC0.edges qFiveC0.base = cubePairs qFiveC2.edges qFiveC2.base ∧
    cubePairs qFiveC0.edges qFiveC0.base = cubePairs qFiveC3.edges qFiveC3.base := by
  have hnew := cubePairs_permuteEdges qFiveC1 qFiveC1.edges.reverse
    qFiveC1.edges.reverse_perm.symm
  exact ⟨qFiveCommonMatching.1.trans hnew.symm, qFiveCommonMatching.2⟩

/-- Reversing one edge list preserves all six position-image inequalities. -/
lemma qFiveReversed_pairwiseDistinctPosImage :
    PairwiseDistinctPosImage (F := ZMod 2) qFiveC0 qFiveC1Reversed qFiveC2 qFiveC3 := by
  have hnew := posImage_permuteEdges qFiveC1 qFiveC1.edges.reverse
    qFiveC1.edges.reverse_perm.symm
  obtain ⟨h01, h02, h03, h12, h13, h23⟩ := qFive_pairwiseDistinctPosImage
  refine ⟨?_, h02, h03, ?_, ?_, h23⟩
  · intro h
    apply h01
    intro r
    exact (h r).trans (hnew r)
  · intro h
    apply h12
    intro r
    exact (hnew r).symm.trans (h r)
  · intro h
    apply h13
    intro r
    exact (hnew r).symm.trans (h r)

/-- The reversed-list q=5 configuration still realizes the actual sharp
residual, with no added orientation premise. -/
lemma qFiveReversedSharpResidual :
    FourCubeSharpResidual (q := 5) qFiveC0 qFiveC1Reversed qFiveC2 qFiveC3 := by
  refine ⟨Or.inl ⟨qFiveReversedCommonMatching,
    noTripleCommonPosImage_of_pairwiseDistinctPosImage (q := 5)
      qFiveC0 qFiveC1Reversed qFiveC2 qFiveC3
      qFiveReversed_pairwiseDistinctPosImage⟩,
    fun _ => qFiveReversed_pairwiseDistinctPosImage⟩

/-- Higher detection is unchanged because signed evaluation is unchanged. -/
lemma qFiveReversedHigherDetected : ∀ T : Finset (Fin 10),
    Detected (eval qFiveC0 + eval qFiveC1Reversed + eval qFiveC2 + eval qFiveC3) T →
      3 < T.card := by
  intro T hdet
  apply qFiveHigherDetected T
  have heval : eval qFiveC1Reversed = eval qFiveC1 :=
    eval_permuteEdges qFiveC1 qFiveC1.edges.reverse qFiveC1.edges.reverse_perm.symm
  rwa [heval] at hdet

/-- The reordered cube retains its nonzero coefficient. -/
lemma qFiveC1Reversed_coeff_ne_zero : qFiveC1Reversed.coeff ≠ 0 := by
  change (1 : ZMod 2) ≠ 0
  exact one_ne_zero

/-- The reordered cube is in the permutation-and-flip class of the first cube. -/
lemma qFiveC0Reversed_pairedBaseUpToFlips :
    PairedBaseUpToFlips qFiveC0 qFiveC1Reversed := by
  exact pairedBaseUpToFlips_trans
    (pairedBaseUpToFlips_of_orientedPairedBase qFiveGeometry.1)
    (pairedBaseUpToFlips_permuteEdges qFiveC1 qFiveC1.edges.reverse
      qFiveC1.edges.reverse_perm.symm)

/-- The first cube and the reordered cube form an actual classified free mate. -/
lemma qFiveC0Reversed_classifiedPairedFreeMate :
    ClassifiedPairedFreeMate qFiveC0 qFiveC1Reversed := by
  have hP := qFiveReversedCommonMatching.1
  have hpaired := samePairedPosImage_of_pairedBaseUpToFlips
    qFiveC0Reversed_pairedBaseUpToFlips
  exact classifiedPairedFreeMate_of_commonMatching hP
    (pairedFreeMate_of_samePairedPosImage_of_ne qFiveC0 qFiveC1Reversed hP hpaired
      qFiveReversed_pairwiseDistinctPosImage.1)

/-- Reversal makes the second edge list literally different from the first. -/
lemma qFiveC1Reversed_edges_ne_qFiveC0 :
    qFiveC1Reversed.edges ≠ qFiveC0.edges := by
  change qFiveEdges.reverse ≠ qFiveEdges
  exact of_decide_eq_false rfl

/-- Consequently the two classified mates are not oriented paired bases. -/
lemma qFiveC0Reversed_not_orientedPairedBase :
    ¬ OrientedPairedBase qFiveC0 qFiveC1Reversed := by
  intro hor
  exact qFiveC1Reversed_edges_ne_qFiveC0 hor.1.symm

/-- **Sharp q=5 obstruction to deriving orientation.**  This explicit
higher-detected sharp residual contains a genuine classified free mate with a
free-label separator and the permutation-and-flip normal form, yet the two
cubes are not oriented paired bases.  Thus literal orientation does not follow
from the sharp-residual and higher-detection hypotheses alone. -/
theorem qFiveReversed_verified_nonOriented_sharpResidual_package :
    FourCubeSharpResidual (q := 5) qFiveC0 qFiveC1Reversed qFiveC2 qFiveC3 ∧
    (∀ T : Finset (Fin 10),
      Detected (eval qFiveC0 + eval qFiveC1Reversed + eval qFiveC2 + eval qFiveC3) T →
        3 < T.card) ∧
    ClassifiedPairedFreeMate qFiveC0 qFiveC1Reversed ∧
    ¬ OrientedPairedBase qFiveC0 qFiveC1Reversed := by
  exact ⟨qFiveReversedSharpResidual, qFiveReversedHigherDetected,
    qFiveC0Reversed_classifiedPairedFreeMate, qFiveC0Reversed_not_orientedPairedBase⟩

end Zpd.PaperM2.FourCubeFlipClassification
