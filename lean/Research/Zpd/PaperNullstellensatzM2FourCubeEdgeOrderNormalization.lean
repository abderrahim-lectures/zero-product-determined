import Research.Zpd.PaperNullstellensatzM2FourCubeFlipClassification

/-!
# Evaluation-preserving normalization of paired bases up to flips

A permutation-and-flip mate can be replaced by a literally oriented mate.
The edge list is permuted first, and then precisely the reversed edge slots
are flipped in the base word.  The coefficient absorbs the resulting sign, so
normalization preserves the evaluated vector and nonzero coefficients.  Edge
flips fix all free positions, which also transports every free-label separator.

This is a normalization theorem only: it does not assert that an arbitrary
sharp residual has all three competitors in one permutation-and-flip class.
-/

open scoped BigOperators
open Classical

namespace Zpd.PaperM2.FourCubeEdgeOrderNormalization

open Zpd.PaperM2.PartitionKernel
open Zpd.PaperM2.CubeFiltration
open Zpd.PaperM2.GlobalCubeSign
open Zpd.PaperM2.TwoCubeConnectivity
open Zpd.PaperM2.FourCubeUnpairedSeparator
open Zpd.PaperM2.FourCubeTwoPairCoefficient
open Zpd.PaperM2.FourCubePairedGeometryAlternative
open Zpd.PaperM2.TerminalFreeResidual
open Zpd.PaperM2.FourCubeSharpResidual
open Zpd.PaperM2.FourCubePairImageResidual
open Zpd.PaperM2.OrientedFreeMoveResidual
open Zpd.PaperM2.FourCubeFlipClassification

universe u
variable {F : Type u} [Field F]

/-- Normalize a permutation-and-flip mate to an oriented paired base without
changing its evaluated vector.  The new coefficient is the old coefficient
multiplied by the sign of the selected base flips.  The final clause records
that the actual free-label separator survives normalization. -/
theorem exists_eval_preserving_orientedPairedBase_of_pairedBaseUpToFlips
    {m t : ℕ} (C D : CubeTerm F m t)
    (h : PairedBaseUpToFlips C D) :
    ∃ N : CubeTerm F m t,
      eval N = eval D ∧
      (N.coeff ≠ 0 ↔ D.coeff ≠ 0) ∧
      OrientedPairedBase C N ∧
      PairedBaseUpToFlips D N ∧
      (∀ r : Fin m, posImage (F := F) N.edges N.base r =
        posImage (F := F) D.edges D.base r) ∧
      ∀ {r : Fin m}, FreeLabelSeparator C D r → FreeLabelSeparator C N r := by
  let P : CubeTerm F m t := permuteEdges D C.edges h.1.symm
  let S : List (Edge m) :=
    C.edges.filter (fun e => decide (P.base e.pos ≠ C.base e.pos))
  have hSsub : ∀ e ∈ S, e ∈ C.edges := by
    intro e he
    exact (List.mem_filter.mp he).1
  have hSnodup : S.Nodup :=
    (List.filter_sublist
      (p := fun e => decide (P.base e.pos ≠ C.base e.pos))).nodup
        (nodup_of_disjointEdges C.disjoint)
  obtain ⟨s, hs, hcube⟩ := flipWord_cubeVec_eq_smul (F := F)
    C.disjoint P.base S hSsub
  have hsne : s ≠ 0 := by
    rcases hs with rfl | rfl
    · exact one_ne_zero
    · exact neg_ne_zero.mpr one_ne_zero
  have hsq : s * s = 1 := by
    rcases hs with rfl | rfl
    · exact one_mul (1 : F)
    · calc
        (-1 : F) * (-1 : F) = (1 : F) * 1 := neg_mul_neg 1 1
        _ = 1 := one_mul 1
  let N : CubeTerm F m t :=
    { coeff := s * P.coeff
      edges := C.edges
      base := flipWord P.base S
      disjoint := C.disjoint
      length_eq := C.length_eq }
  have hNcube : cubeVec (F := F) N.edges N.base =
      s • cubeVec (F := F) D.edges D.base := by
    have hperm : cubeVec (F := F) C.edges P.base =
        cubeVec (F := F) D.edges D.base :=
      cubeVec_permuteEdges D C.edges h.1.symm
    change cubeVec (F := F) C.edges (flipWord P.base S) =
      s • cubeVec (F := F) D.edges D.base
    exact hcube.trans (congrArg (fun v => s • v) hperm)
  have heval : eval N = eval D := by
    unfold eval
    rw [hNcube, smul_smul]
    have hcoeff : s * P.coeff * s = D.coeff := by
      calc
        s * P.coeff * s = (s * s) * P.coeff := by ring
        _ = P.coeff := by rw [hsq, one_mul]
        _ = D.coeff := rfl
    rw [hcoeff]
  have hcoeff : (N.coeff ≠ 0 ↔ D.coeff ≠ 0) := by
    constructor
    · intro hN hD
      apply hN
      change s * D.coeff = 0
      rw [hD, mul_zero]
    · intro hD
      change s * D.coeff ≠ 0
      exact mul_ne_zero hsne hD
  have hor : OrientedPairedBase C N := by
    refine ⟨rfl, ?_⟩
    intro e he
    have hpair : ({C.base e.pos, C.base e.succ} : Finset (Fin m)) =
        {P.base e.pos, P.base e.succ} := by
      rw [← edgeLabelPair_eq_pair, ← edgeLabelPair_eq_pair]
      exact h.2 e he
    rcases pair_endpoint_relations hpair with hagree | hswap
    · have heS : e ∉ S := by
        intro heS
        have hne : P.base e.pos ≠ C.base e.pos :=
          of_decide_eq_true (List.mem_filter.mp heS).2
        exact hne hagree.1
      have hfix := flipWord_apply_endpoint_of_not_mem
        C.disjoint P.base S hSsub he heS
      exact ⟨hagree.1.symm.trans hfix.1.symm,
        hagree.2.symm.trans hfix.2.symm⟩
    · have hne : P.base e.pos ≠ C.base e.pos := by
        intro heq
        have hwrong : C.base e.succ = C.base e.pos := hswap.1.symm.trans heq
        exact Edge.pos_ne_succ e (C.base.injective hwrong).symm
      have heS : e ∈ S :=
        List.mem_filter.mpr ⟨he, decide_eq_true hne⟩
      have hflip := flipWord_apply_endpoint_of_mem
        C.disjoint P.base S hSsub hSnodup heS
      exact ⟨hswap.2.symm.trans hflip.1.symm,
        hswap.1.symm.trans hflip.2.symm⟩
  have hDN : PairedBaseUpToFlips D N :=
    pairedBaseUpToFlips_trans (pairedBaseUpToFlips_symm h)
      (pairedBaseUpToFlips_of_orientedPairedBase hor)
  have hpos : ∀ r : Fin m, posImage (F := F) N.edges N.base r =
      posImage (F := F) D.edges D.base r := by
    have hsupport : wordSupport (s • cubeVec (F := F) D.edges D.base) =
        wordSupport (cubeVec (F := F) D.edges D.base) := by
      ext σ
      rw [mem_wordSupport, mem_wordSupport]
      change (s * cubeVec (F := F) D.edges D.base σ ≠ 0) ↔
        cubeVec (F := F) D.edges D.base σ ≠ 0
      constructor
      · intro hvalue
        exact (mul_ne_zero_iff.mp hvalue).2
      · intro hvalue
        exact mul_ne_zero hsne hvalue
    intro r
    unfold posImage
    rw [hNcube, hsupport]
  refine ⟨N, heval, hcoeff, hor, hDN, hpos, ?_⟩
  intro r hsep
  have hfreeN : ∀ e ∈ N.edges, r ≠ N.base e.pos ∧ r ≠ N.base e.succ :=
    free_right_of_cubePairs_eq (cubePairs_eq_of_pairedBaseUpToFlips hDN) hsep.2.1
  have hfix : N.base (D.base.symm r) = r := by
    have hout : ∀ e ∈ S,
        D.base.symm r ≠ e.pos ∧ D.base.symm r ≠ e.succ := by
      intro e he
      have heC : e ∈ C.edges := hSsub e he
      have heD : e ∈ D.edges := h.1.mem_iff.mp heC
      constructor
      · intro hipos
        apply (hsep.2.1 e heD).1
        rw [← hipos]
        exact (Equiv.apply_symm_apply D.base r).symm
      · intro hisucc
        apply (hsep.2.1 e heD).2
        rw [← hisucc]
        exact (Equiv.apply_symm_apply D.base r).symm
    change flipWord P.base S (D.base.symm r) = r
    rw [flipWord_fixed_outside P.base S (D.base.symm r) hout]
    exact Equiv.apply_symm_apply D.base r
  have hsymm : N.base.symm r = D.base.symm r := by
    calc
      N.base.symm r = N.base.symm (N.base (D.base.symm r)) :=
        congrArg N.base.symm hfix.symm
      _ = D.base.symm r := Equiv.symm_apply_apply N.base (D.base.symm r)
  refine ⟨hsep.1, hfreeN, ?_⟩
  intro hCN
  exact hsep.2.2 (hCN.trans hsymm)

/-- A classified paired free mate has an evaluated-vector-preserving
representative which is both literally oriented and still a classified paired
free mate.  Thus normalization loses neither the paired geometry nor the
actual free separator. -/
theorem exists_eval_preserving_oriented_classifiedPairedFreeMate
    {m t : ℕ} {C D : CubeTerm F m t}
    (h : ClassifiedPairedFreeMate C D) :
    ∃ N : CubeTerm F m t,
      eval N = eval D ∧
      (N.coeff ≠ 0 ↔ D.coeff ≠ 0) ∧
      OrientedPairedBase C N ∧
      (∀ r : Fin m, posImage (F := F) N.edges N.base r =
        posImage (F := F) D.edges D.base r) ∧
      ClassifiedPairedFreeMate C N := by
  obtain ⟨N, heval, hcoeff, hor, _hDN, hpos, hsep⟩ :=
    exists_eval_preserving_orientedPairedBase_of_pairedBaseUpToFlips C D h.2
  obtain ⟨r, hr⟩ := h.1.2
  have hflip : PairedBaseUpToFlips C N :=
    pairedBaseUpToFlips_of_orientedPairedBase hor
  have hpaired : SamePairedPosImage C N :=
    samePairedPosImage_of_pairedBaseUpToFlips hflip
  exact ⟨N, heval, hcoeff, hor, hpos, ⟨⟨hpaired, r, hsep hr⟩, hflip⟩⟩

/-- **Common-anchor normalized sharp alternative, valid at every `q ≥ 5`.**
If all three competitors are classified paired free mates of `C`, normalize
those three cubes independently.  Higher detection of the original sum then
gives middle connectivity of the original sum, or an evaluation-equal sharp
residual whose cubes are oriented and have all six genuine unpaired moves.
The three classified-mate hypotheses are explicit; they are not extracted
from the perfect-matching theorem, which only supplies two disjoint couples. -/
theorem middleConnected_or_exists_oriented_sharpResidual_of_classifiedPairedFreeMates
    {q : ℕ} (C D E G : CubeTerm F (2 * q) 3)
    (hCD : ClassifiedPairedFreeMate C D)
    (hCE : ClassifiedPairedFreeMate C E)
    (hCG : ClassifiedPairedFreeMate C G)
    (hhigher : ∀ T : Finset (Fin (2 * q)),
      Detected (eval C + eval D + eval E + eval G) T → 3 < T.card)
    (hC : C.coeff ≠ 0) (hD : D.coeff ≠ 0) (hE : E.coeff ≠ 0)
    (hG : G.coeff ≠ 0) :
    MiddleConnected (eval C + eval D + eval E + eval G) q (q + 1) ∨
      ∃ D' E' G' : CubeTerm F (2 * q) 3,
        (eval C + eval D' + eval E' + eval G' =
          eval C + eval D + eval E + eval G) ∧
        D'.coeff ≠ 0 ∧ E'.coeff ≠ 0 ∧ G'.coeff ≠ 0 ∧
        OrientedPairedBase C D' ∧ OrientedPairedBase C E' ∧
        OrientedPairedBase C G' ∧
        ClassifiedPairedFreeMate C D' ∧ ClassifiedPairedFreeMate C E' ∧
        ClassifiedPairedFreeMate C G' ∧
        FourCubeSharpResidual C D' E' G' ∧
        PairwiseUnpairedBaseMove C D' E' G' := by
  obtain ⟨D', hDeval, hDcoeff, hCDor, _hDpos, hCDmate⟩ :=
    exists_eval_preserving_oriented_classifiedPairedFreeMate hCD
  obtain ⟨E', hEeval, hEcoeff, hCEor, _hEpos, hCEmate⟩ :=
    exists_eval_preserving_oriented_classifiedPairedFreeMate hCE
  obtain ⟨G', hGeval, hGcoeff, hCGor, _hGpos, hCGmate⟩ :=
    exists_eval_preserving_oriented_classifiedPairedFreeMate hCG
  have hsum : eval C + eval D' + eval E' + eval G' =
      eval C + eval D + eval E + eval G := by
    rw [hDeval, hEeval, hGeval]
  have hhigher' : ∀ T : Finset (Fin (2 * q)),
      Detected (eval C + eval D' + eval E' + eval G') T → 3 < T.card := by
    intro T hdet
    rw [hsum] at hdet
    exact hhigher T hdet
  rcases middleConnected_or_sharpResidual_with_pairwiseUnpairedBaseMove
    C D' E' G' hCDor hCEor hCGor hhigher' hC
      (hDcoeff.mpr hD) (hEcoeff.mpr hE) (hGcoeff.mpr hG) with hconn | hsharp
  · left
    rw [hsum] at hconn
    exact hconn
  · right
    exact ⟨D', E', G', hsum, hDcoeff.mpr hD, hEcoeff.mpr hE,
      hGcoeff.mpr hG, hCDor, hCEor, hCGor, hCDmate, hCEmate, hCGmate,
      hsharp.1, hsharp.2⟩

/-- Normalize the second member of each of two disjoint classified couples.
The common matching and all six paired-image inequalities are transported by
the two normalization maps.  Consequently the normalized configuration is
still a sharp residual, and each oriented couple has a genuine unpaired move. -/
theorem exists_orientedCouples_sharpResidual_of_twoClassifiedCouples
    {q : ℕ} (C D E G : CubeTerm F (2 * q) 3)
    (hres : FourCubeSharpResidual C D E G)
    (hcommon : cubePairs C.edges C.base = cubePairs D.edges D.base ∧
      cubePairs C.edges C.base = cubePairs E.edges E.base ∧
      cubePairs C.edges C.base = cubePairs G.edges G.base)
    (hCD : ClassifiedPairedFreeMate C D)
    (hEG : ClassifiedPairedFreeMate E G) :
    ∃ D' G' : CubeTerm F (2 * q) 3,
      (eval C + eval D' + eval E + eval G' =
        eval C + eval D + eval E + eval G) ∧
      (D'.coeff ≠ 0 ↔ D.coeff ≠ 0) ∧ (G'.coeff ≠ 0 ↔ G.coeff ≠ 0) ∧
      OrientedPairedBase C D' ∧ OrientedPairedBase E G' ∧
      ClassifiedPairedFreeMate C D' ∧ ClassifiedPairedFreeMate E G' ∧
      UnpairedBaseMove C D' ∧ UnpairedBaseMove E G' ∧
      FourCubeSharpResidual C D' E G' := by
  obtain ⟨D', hDeval, hDcoeff, hCDor, hDpos, hCDmate⟩ :=
    exists_eval_preserving_oriented_classifiedPairedFreeMate hCD
  obtain ⟨G', hGeval, hGcoeff, hEGor, hGpos, hEGmate⟩ :=
    exists_eval_preserving_oriented_classifiedPairedFreeMate hEG
  have hsum : eval C + eval D' + eval E + eval G' =
      eval C + eval D + eval E + eval G := by
    rw [hDeval, hGeval]
  have hCDP : cubePairs C.edges C.base = cubePairs D'.edges D'.base :=
    cubePairs_eq_of_orientedPairedBase hCDor
  have hEGP : cubePairs E.edges E.base = cubePairs G'.edges G'.base :=
    cubePairs_eq_of_orientedPairedBase hEGor
  have hcommon' : cubePairs C.edges C.base = cubePairs D'.edges D'.base ∧
      cubePairs C.edges C.base = cubePairs E.edges E.base ∧
      cubePairs C.edges C.base = cubePairs G'.edges G'.base :=
    ⟨hCDP, hcommon.2.1, hcommon.2.1.trans hEGP⟩
  obtain ⟨h01, h02, h03, h12, h13, h23⟩ := hres.2 hcommon
  have hdistinct : PairwiseDistinctPosImage C D' E G' := by
    refine ⟨?_, h02, ?_, ?_, ?_, ?_⟩
    · intro heq
      apply h01
      intro r
      exact (heq r).trans (hDpos r)
    · intro heq
      apply h03
      intro r
      exact (heq r).trans (hGpos r)
    · intro heq
      apply h12
      intro r
      exact (hDpos r).symm.trans (heq r)
    · intro heq
      apply h13
      intro r
      exact (hDpos r).symm.trans ((heq r).trans (hGpos r))
    · intro heq
      apply h23
      intro r
      exact (heq r).trans (hGpos r)
  have hres' : FourCubeSharpResidual C D' E G' :=
    ⟨Or.inl ⟨hcommon', noTripleCommonPosImage_of_pairwiseDistinctPosImage
      C D' E G' hdistinct⟩, fun _ => hdistinct⟩
  have hmoveCD : UnpairedBaseMove C D' :=
    unpairedBaseMove_of_not_forall_posImage_eq_of_orientedPairedBase
      C D' hCDor hdistinct.1
  have hmoveEG : UnpairedBaseMove E G' :=
    unpairedBaseMove_of_not_forall_posImage_eq_of_orientedPairedBase
      E G' hEGor hdistinct.2.2.2.2.2
  exact ⟨D', G', hsum, hDcoeff, hGcoeff, hCDor, hEGor, hCDmate, hEGmate,
    hmoveCD, hmoveEG, hres'⟩

/-- **Normalized two-couple sharp residual.**  The canonical classified
perfect matching supplies two couples in one of three orders.  After putting
each order into adjacent couples, the normalization theorem produces an
evaluation-equal sharp residual with two oriented couples and an actual
unpaired move in each.  No relation between the two couples is asserted. -/
theorem exists_orientedCouples_sharpResidual_of_sharpResidual
    {q : ℕ} (C D E G : CubeTerm F (2 * q) 3)
    (hres : FourCubeSharpResidual C D E G)
    (hcommon : cubePairs C.edges C.base = cubePairs D.edges D.base ∧
      cubePairs C.edges C.base = cubePairs E.edges E.base ∧
      cubePairs C.edges C.base = cubePairs G.edges G.base)
    (hhigher : ∀ T : Finset (Fin (2 * q)),
      Detected (eval C + eval D + eval E + eval G) T → 3 < T.card)
    (hC : C.coeff ≠ 0) (hD : D.coeff ≠ 0) (hE : E.coeff ≠ 0)
    (hG : G.coeff ≠ 0) :
    ∃ D' E' G' : CubeTerm F (2 * q) 3,
      (eval C + eval D' + eval E' + eval G' =
        eval C + eval D + eval E + eval G) ∧
      D'.coeff ≠ 0 ∧ E'.coeff ≠ 0 ∧ G'.coeff ≠ 0 ∧
      OrientedPairedBase C D' ∧ OrientedPairedBase E' G' ∧
      ClassifiedPairedFreeMate C D' ∧ ClassifiedPairedFreeMate E' G' ∧
      UnpairedBaseMove C D' ∧ UnpairedBaseMove E' G' ∧
      FourCubeSharpResidual C D' E' G' := by
  have hresCEDG : FourCubeSharpResidual C E D G := by
    have hcommonCEDG : cubePairs C.edges C.base = cubePairs E.edges E.base ∧
        cubePairs C.edges C.base = cubePairs D.edges D.base ∧
        cubePairs C.edges C.base = cubePairs G.edges G.base :=
      ⟨hcommon.2.1, hcommon.1, hcommon.2.2⟩
    obtain ⟨h01, h02, h03, h12, h13, h23⟩ := hres.2 hcommon
    have hED : ¬ ∀ r, posImage (F := F) E.edges E.base r =
        posImage (F := F) D.edges D.base r := by
      intro heq
      exact h12 (fun r => (heq r).symm)
    have hdistinct : PairwiseDistinctPosImage C E D G :=
      ⟨h02, h01, h03, hED, h23, h13⟩
    exact ⟨Or.inl ⟨hcommonCEDG, noTripleCommonPosImage_of_pairwiseDistinctPosImage
      C E D G hdistinct⟩, fun _ => hdistinct⟩
  have hresCGDE : FourCubeSharpResidual C G D E := by
    have hcommonCGDE : cubePairs C.edges C.base = cubePairs G.edges G.base ∧
        cubePairs C.edges C.base = cubePairs D.edges D.base ∧
        cubePairs C.edges C.base = cubePairs E.edges E.base :=
      ⟨hcommon.2.2, hcommon.1, hcommon.2.1⟩
    obtain ⟨h01, h02, h03, h12, h13, h23⟩ := hres.2 hcommon
    have hGD : ¬ ∀ r, posImage (F := F) G.edges G.base r =
        posImage (F := F) D.edges D.base r := by
      intro heq
      exact h13 (fun r => (heq r).symm)
    have hGE : ¬ ∀ r, posImage (F := F) G.edges G.base r =
        posImage (F := F) E.edges E.base r := by
      intro heq
      exact h23 (fun r => (heq r).symm)
    have hdistinct : PairwiseDistinctPosImage C G D E :=
      ⟨h03, h01, h02, hGD, hGE, h12⟩
    exact ⟨Or.inl ⟨hcommonCGDE, noTripleCommonPosImage_of_pairwiseDistinctPosImage
      C G D E hdistinct⟩, fun _ => hdistinct⟩
  rcases exists_classifiedPairedFreeMate_perfectMatching_of_sharpResidual
    C D E G hres hcommon hhigher hC hD hE hG with hp | hp | hp
  · obtain ⟨D', G', hsum, hDcoeff, hGcoeff, hCDor, hEGor,
      hCDmate, hEGmate, hmoveCD, hmoveEG, hres'⟩ :=
      exists_orientedCouples_sharpResidual_of_twoClassifiedCouples
        C D E G hres hcommon hp.1 hp.2
    exact ⟨D', E, G', hsum, hDcoeff.mpr hD, hE, hGcoeff.mpr hG,
      hCDor, hEGor, hCDmate, hEGmate, hmoveCD, hmoveEG, hres'⟩
  · obtain ⟨E', G', hsum, hEcoeff, hGcoeff, hCEor, hDGor,
      hCEmate, hDGmate, hmoveCE, hmoveDG, hres'⟩ :=
      exists_orientedCouples_sharpResidual_of_twoClassifiedCouples
        C E D G hresCEDG ⟨hcommon.2.1, hcommon.1, hcommon.2.2⟩ hp.1 hp.2
    have hsum' : eval C + eval E' + eval D + eval G' =
        eval C + eval D + eval E + eval G := by
      calc
        eval C + eval E' + eval D + eval G' =
            eval C + eval E + eval D + eval G := hsum
        _ = eval C + eval D + eval E + eval G := by ac_rfl
    exact ⟨E', D, G', hsum', hEcoeff.mpr hE, hD, hGcoeff.mpr hG,
      hCEor, hDGor, hCEmate, hDGmate, hmoveCE, hmoveDG, hres'⟩
  · obtain ⟨G', E', hsum, hGcoeff, hEcoeff, hCGor, hDEor,
      hCGmate, hDEmate, hmoveCG, hmoveDE, hres'⟩ :=
      exists_orientedCouples_sharpResidual_of_twoClassifiedCouples
        C G D E hresCGDE ⟨hcommon.2.2, hcommon.1, hcommon.2.1⟩ hp.1 hp.2
    have hsum' : eval C + eval G' + eval D + eval E' =
        eval C + eval D + eval E + eval G := by
      calc
        eval C + eval G' + eval D + eval E' =
            eval C + eval G + eval D + eval E := hsum
        _ = eval C + eval D + eval E + eval G := by ac_rfl
    exact ⟨G', D, E', hsum', hGcoeff.mpr hG, hD, hEcoeff.mpr hE,
      hCGor, hDEor, hCGmate, hDEmate, hmoveCG, hmoveDE, hres'⟩

end Zpd.PaperM2.FourCubeEdgeOrderNormalization
