import Research.Zpd.PaperNullstellensatzM2TerminalMovedPivot

/-!
# A terminal last-position pivot

Terminal moved support has a useful order-theoretic consequence: two distinct
base words must differ at every greatest position.  In the oriented sharp
four-cube residual, the image of the last position in the distinguished base
is therefore a single free label which moves against all three competitors.
Retaining that label gives the cover-dependent pivot required for middle
connectivity.
-/

open scoped BigOperators
open Classical

namespace Zpd.PaperM2.TerminalMovedLastPivot

open Zpd.PaperM2.PartitionKernel
open Zpd.PaperM2.CubeFiltration
open Zpd.PaperM2.GlobalCubeSign
open Zpd.PaperM2.TwoCubeConnectivity
open Zpd.PaperM2.FourCubePairImageResidual
open Zpd.PaperM2.FourCubeSharpResidual
open Zpd.PaperM2.OrientedFreeMoveResidual
open Zpd.PaperM2.TerminalFreeResidual
open Zpd.PaperM2.TerminalMovedPivot

universe u
variable {F : Type u} [Field F]

/-- Distinct words with terminal moved support differ at any greatest
position.  Agreement at `i` would put every other moved position strictly
after `i`, contradicting maximality. -/
lemma apply_ne_of_terminalMovedSupport_of_ne_of_forall_le {m : ℕ}
    {w v : Equiv.Perm (Fin m)} (hterm : TerminalMovedSupport w v)
    (hne : w ≠ v) {i : Fin m} (hi : ∀ j : Fin m, j.val ≤ i.val) :
    w i ≠ v i := by
  intro hiEq
  apply hne
  apply Equiv.ext
  intro j
  by_contra hj
  have hlt : i.val < j.val := hterm j i hj hiEq
  have hle : j.val ≤ i.val := hi j
  exact (Nat.not_lt_of_ge hle) hlt

/-- Terminal moved geometry and pairwise-distinct position images provide one
explicit free label which is a pivot on every retained set containing it.
The label is the image of the last position in the distinguished base. -/
theorem exists_freePivot_of_terminalMovedGeometry_of_pairwiseDistinctPosImage
    {q : ℕ} (hq : 0 < q) (C D E G : CubeTerm F (2 * q) 3)
    (hgeom : TerminalMovedFourGeometry C D E G)
    (hdistinct : PairwiseDistinctPosImage C D E G) :
    ∃ a : Fin (2 * q), ∀ U : Finset (Fin (2 * q)), a ∈ U →
      FourCubeFreePivot C D E G U := by
  have hmoves : PairwiseUnpairedBaseMove C D E G :=
    (pairwiseUnpairedBaseMove_iff_pairwiseDistinctPosImage
      C D E G hgeom.1 hgeom.2.1 hgeom.2.2.1).mpr hdistinct
  have hCDbase : C.base ≠ D.base := by
    obtain ⟨j, _hjfree, hj⟩ := hmoves.1
    exact base_ne_of_apply_ne hj
  have hCEbase : C.base ≠ E.base := by
    obtain ⟨j, _hjfree, hj⟩ := hmoves.2.1
    exact base_ne_of_apply_ne hj
  have hCGbase : C.base ≠ G.base := by
    obtain ⟨j, _hjfree, hj⟩ := hmoves.2.2.1
    exact base_ne_of_apply_ne hj
  let i : Fin (2 * q) :=
    ⟨2 * q - 1, Nat.sub_lt (Nat.mul_pos (Nat.succ_pos 1) hq) Nat.zero_lt_one⟩
  have hi : ∀ j : Fin (2 * q), j.val ≤ i.val := by
    intro j
    have hjlt : j.val < 2 * q := j.isLt
    have hjle : j.val ≤ 2 * q - 1 := Nat.le_pred_of_lt hjlt
    exact hjle
  have hCDi : C.base i ≠ D.base i :=
    apply_ne_of_terminalMovedSupport_of_ne_of_forall_le
      hgeom.2.2.2.1 hCDbase hi
  have hCEi : C.base i ≠ E.base i :=
    apply_ne_of_terminalMovedSupport_of_ne_of_forall_le
      hgeom.2.2.2.2.1 hCEbase hi
  have hCGi : C.base i ≠ G.base i :=
    apply_ne_of_terminalMovedSupport_of_ne_of_forall_le
      hgeom.2.2.2.2.2 hCGbase hi
  have hfree : ¬ PairedAt C.edges C.base (C.base i) := by
    rintro ⟨e, he, hre⟩
    have hfix := hgeom.1.2 e he
    rcases hre with hpos | hsucc
    · have hiEq : i = e.pos := C.base.injective hpos
      apply hCDi
      rw [hiEq]
      exact hfix.1
    · have hiEq : i = e.succ := C.base.injective hsucc
      apply hCDi
      rw [hiEq]
      exact hfix.2
  have hDmove : C.base.symm (C.base i) ≠ D.base.symm (C.base i) := by
    rw [Equiv.symm_apply_apply]
    intro hinv
    apply hCDi
    have hval := congrArg D.base hinv
    rw [Equiv.apply_symm_apply] at hval
    exact hval.symm
  have hEmove : C.base.symm (C.base i) ≠ E.base.symm (C.base i) := by
    rw [Equiv.symm_apply_apply]
    intro hinv
    apply hCEi
    have hval := congrArg E.base hinv
    rw [Equiv.apply_symm_apply] at hval
    exact hval.symm
  have hGmove : C.base.symm (C.base i) ≠ G.base.symm (C.base i) := by
    rw [Equiv.symm_apply_apply]
    intro hinv
    apply hCGi
    have hval := congrArg G.base hinv
    rw [Equiv.apply_symm_apply] at hval
    exact hval.symm
  refine ⟨C.base i, ?_⟩
  intro U haU
  exact ⟨C.base i, haU, hfree, hDmove, hEmove, hGmove⟩

/-- The last-position pivot gives middle connectivity in oriented terminal
moved geometry whenever all four global position-image geometries differ. -/
theorem middleConnected_fourCube_of_terminalMovedGeometry_of_pairwiseDistinctPosImage
    {q : ℕ} (hq : 0 < q) (C D E G : CubeTerm F (2 * q) 3)
    (hgeom : TerminalMovedFourGeometry C D E G)
    (hdistinct : PairwiseDistinctPosImage C D E G)
    (hC : C.coeff ≠ 0) (hD : D.coeff ≠ 0) (hE : E.coeff ≠ 0)
    (hG : G.coeff ≠ 0) :
    MiddleConnected (eval C + eval D + eval E + eval G) q (q + 1) := by
  obtain ⟨a, ha⟩ := exists_freePivot_of_terminalMovedGeometry_of_pairwiseDistinctPosImage
    hq C D E G hgeom hdistinct
  apply middleConnected_fourCube_of_coverDependentFreePivot_of_orientedPairedBases
    C D E G hgeom.1 hgeom.2.1 hgeom.2.2.1 hC hD hE hG a
  intro U _hUcard _hUP haU
  exact Or.inl (ha U haU)

/-- In particular, terminal moved geometry discharges the common-matching
branch of the sharp four-cube residual.  No higher-detection premise is needed
for this geometric connectivity conclusion. -/
theorem middleConnected_fourCube_of_terminalMovedGeometry_of_sharpResidual
    {q : ℕ} (hq : 0 < q) (C D E G : CubeTerm F (2 * q) 3)
    (hgeom : TerminalMovedFourGeometry C D E G)
    (hres : FourCubeSharpResidual C D E G)
    (hC : C.coeff ≠ 0) (hD : D.coeff ≠ 0) (hE : E.coeff ≠ 0)
    (hG : G.coeff ≠ 0) :
    MiddleConnected (eval C + eval D + eval E + eval G) q (q + 1) := by
  have hcommon : cubePairs C.edges C.base = cubePairs D.edges D.base ∧
      cubePairs C.edges C.base = cubePairs E.edges E.base ∧
        cubePairs C.edges C.base = cubePairs G.edges G.base :=
    ⟨cubePairs_eq_of_orientedPairedBase hgeom.1,
      cubePairs_eq_of_orientedPairedBase hgeom.2.1,
      cubePairs_eq_of_orientedPairedBase hgeom.2.2.1⟩
  have hdistinct : PairwiseDistinctPosImage C D E G := hres.2 hcommon
  exact middleConnected_fourCube_of_terminalMovedGeometry_of_pairwiseDistinctPosImage
    hq C D E G hgeom hdistinct hC hD hE hG

/-- **Terminal moved four-cube connectivity.**  Higher detection leaves only
middle connectivity or the sharp residual.  The latter is middle-connected by
the last-position pivot, so terminal moved geometry closes this four-cube
case without any additional residual hypothesis. -/
theorem middleConnected_fourCube_of_higherDetected_of_terminalMovedGeometry
    {q : ℕ} (hq : 0 < q) (C D E G : CubeTerm F (2 * q) 3)
    (hgeom : TerminalMovedFourGeometry C D E G)
    (hhigher : ∀ T : Finset (Fin (2 * q)),
      Detected (eval C + eval D + eval E + eval G) T → 3 < T.card)
    (hC : C.coeff ≠ 0) (hD : D.coeff ≠ 0) (hE : E.coeff ≠ 0)
    (hG : G.coeff ≠ 0) :
    MiddleConnected (eval C + eval D + eval E + eval G) q (q + 1) := by
  rcases middleConnected_or_sharpResidual_of_higherDetected_fourCube
    C D E G hhigher hC hD hE hG with hconn | hres
  · exact hconn
  · exact middleConnected_fourCube_of_terminalMovedGeometry_of_sharpResidual
      hq C D E G hgeom hres hC hD hE hG

end Zpd.PaperM2.TerminalMovedLastPivot
