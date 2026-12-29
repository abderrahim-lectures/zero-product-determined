import Research.Zpd.PaperNullstellensatzM2FourCubeSharpResidual
import Research.Zpd.PaperNullstellensatzM2MinimumTransversal

/-!
# Paired-geometry mates in a higher-detected cube expansion

On the canonical transversal selecting the first endpoint of every cube edge,
a same-block support word of a common-matching competitor must use exactly the
same position edges and label pairs.  This uses the gap count of the unretained
mate, so it remains valid when two different position edges overlap.

Higher detection supplies such a competitor for every nonzero anchor cube.
Consequently every anchor has a mate with identical paired position images.
If their global position images differ, the disagreement is at a free label
and gives a genuine free-label separator.  No oriented-base or terminal-free
hypothesis is needed.
-/

open scoped BigOperators
open Classical

namespace Zpd.PaperM2.FourCubePairedGeometryAlternative

open Zpd.PaperM2.PartitionKernel
open Zpd.PaperM2.CubeFiltration
open Zpd.PaperM2.GlobalCubeSign
open Zpd.PaperM2.TwoCubeConnectivity
open Zpd.PaperM2.FourCubeUnpairedSeparator
open Zpd.PaperM2.FourCubeTwoPairCoefficient
open Zpd.PaperM2.FourCubePairImageResidual

universe u
variable {F : Type u} [Field F]

/-- The transversal selecting the first endpoint of every edge of `C`. -/
def LeftTransversal {m t : ℕ} (C : CubeTerm F m t) : Finset (Fin m) :=
  C.edges.toFinset.image (fun e => C.base e.pos)

/-- The selected endpoint of an edge belongs to the left transversal. -/
lemma base_pos_mem_leftTransversal {m t : ℕ} (C : CubeTerm F m t)
    {e : Edge m} (he : e ∈ C.edges) : C.base e.pos ∈ LeftTransversal C := by
  apply Finset.mem_image.mpr
  exact ⟨e, List.mem_toFinset.mpr he, rfl⟩

/-- The unselected endpoint of an edge is absent from the left transversal. -/
lemma base_succ_not_mem_leftTransversal {m t : ℕ} (C : CubeTerm F m t)
    {e : Edge m} (he : e ∈ C.edges) : C.base e.succ ∉ LeftTransversal C := by
  intro hmem
  obtain ⟨f, hf, hpos⟩ := Finset.mem_image.mp hmem
  have hfList : f ∈ C.edges := List.mem_toFinset.mp hf
  have hpos' : e.succ = f.pos := C.base.injective hpos.symm
  by_cases hef : e = f
  · subst f
    exact Edge.pos_ne_succ e hpos'.symm
  · have hdis := edgeDisjoint_of_disjointEdges_of_mem C.disjoint he hfList hef
    exact edgeDisjoint_succ_ne_pos hdis hpos'

/-- The left transversal of a depth-three cube has three labels. -/
lemma card_leftTransversal {q : ℕ} (C : CubeTerm F (2 * q) 3) :
    (LeftTransversal C).card = 3 := by
  have hinj : Function.Injective (fun e : Edge (2 * q) => C.base e.pos) := by
    intro e f hef
    apply Edge.ext
    exact C.base.injective hef
  unfold LeftTransversal
  rw [Finset.card_image_of_injective _ hinj,
    List.toFinset_card_of_nodup (nodup_of_disjointEdges C.disjoint), C.length_eq]

/-- The left transversal covers every edge by its first endpoint. -/
lemma edgeCover_leftTransversal {m t : ℕ} (C : CubeTerm F m t) :
    EdgeCover C.edges C.base (LeftTransversal C) := by
  intro e he
  exact Or.inl (base_pos_mem_leftTransversal C he)

/-- Two cubes have the same paired position geometry when every label paired
by the first cube has the same position image in both cubes. -/
def SamePairedPosImage {m t : ℕ} (C D : CubeTerm F m t) : Prop :=
  ∀ r, PairedAt C.edges C.base r →
    posImage (F := F) C.edges C.base r = posImage (F := F) D.edges D.base r

/-- A same-block competitor on the left transversal carries every edge of the
anchor with the same label pair. -/
lemma edge_mem_and_pair_eq_of_sameBlock_leftTransversal {m t : ℕ}
    (C D : CubeTerm F m t)
    (hP : cubePairs C.edges C.base = cubePairs D.edges D.base)
    (hD : D.coeff ≠ 0) {ρ : Equiv.Perm (Fin m)}
    (hρ : cubeVec (F := F) D.edges D.base ρ ≠ 0)
    (hblock : SameBlock (LeftTransversal C) C.base ρ)
    {e : Edge m} (he : e ∈ C.edges) :
    e ∈ D.edges ∧ edgeLabelPair C.base e = edgeLabelPair D.base e := by
  let a : Fin m := C.base e.pos
  let b : Fin m := C.base e.succ
  have hab : a ≠ b := by
    intro heq
    exact Edge.pos_ne_succ e (C.base.injective heq)
  have hp : ({a, b} : Finset (Fin m)) ∈ cubePairs C.edges C.base := by
    rw [← edgeLabelPair_eq_pair]
    exact mem_cubePairs.mpr ⟨e, he, rfl⟩
  have hmatch : ∀ X ∈ [D], cubePairs X.edges X.base = cubePairs C.edges C.base := by
    intro X hX
    rw [List.mem_singleton] at hX
    subst X
    exact hP.symm
  have hρeval : evalList [D] ρ ≠ 0 := by
    simp only [evalList_cons, evalList_nil, add_zero, eval, Pi.smul_apply,
      smul_eq_mul]
    exact mul_ne_zero hD hρ
  have hρpair := Zpd.PaperM2.MinimumTransversal.pair_at_edge_of_sameBlock_of_evalList_ne_zero
    [D] hmatch hp hab hblock (base_pos_mem_leftTransversal C he)
    (base_succ_not_mem_leftTransversal C he) (Or.inl ⟨rfl, rfl⟩) hρeval
  have hpD : edgeLabelPair C.base e ∈ cubePairs D.edges D.base := by
    rw [← hP]
    exact mem_cubePairs.mpr ⟨e, he, rfl⟩
  obtain ⟨f, hf, hpair⟩ := mem_cubePairs.mp hpD
  have hpair' : edgeLabelPair D.base f = ({a, b} : Finset (Fin m)) := by
    rw [← hpair, edgeLabelPair_eq_pair]
  have hfe : f = e :=
    Zpd.PaperM2.MinimumTransversal.edge_eq_of_cubeVec_ne_zero_of_pair
      D.disjoint D.base ρ hρ hf hpair' hab hρpair
  subst f
  exact ⟨hf, hpair⟩

/-- Same-block support on the left transversal forces equality of all paired
position images, without any hypothesis on the free labels. -/
theorem samePairedPosImage_of_sameBlock_leftTransversal {m t : ℕ}
    (C D : CubeTerm F m t)
    (hP : cubePairs C.edges C.base = cubePairs D.edges D.base)
    (hD : D.coeff ≠ 0) {ρ : Equiv.Perm (Fin m)}
    (hρ : cubeVec (F := F) D.edges D.base ρ ≠ 0)
    (hblock : SameBlock (LeftTransversal C) C.base ρ) :
    SamePairedPosImage C D := by
  intro r hr
  obtain ⟨e, he, hre⟩ := hr
  obtain ⟨heD, hpair⟩ := edge_mem_and_pair_eq_of_sameBlock_leftTransversal
    C D hP hD hρ hblock he
  have hreD : r = D.base e.pos ∨ r = D.base e.succ := by
    have hrmem : r ∈ edgeLabelPair D.base e := by
      rw [← hpair, edgeLabelPair_eq_pair]
      rcases hre with rfl | rfl
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    rw [edgeLabelPair_eq_pair] at hrmem
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hrmem
  rw [posImage_eq_of_paired C.disjoint C.base he hre,
    posImage_eq_of_paired D.disjoint D.base heD hreD]

/-- Equality of paired position images is symmetric for cubes with the same
label matching. -/
lemma samePairedPosImage_symm {m t : ℕ} {C D : CubeTerm F m t}
    (hP : cubePairs C.edges C.base = cubePairs D.edges D.base)
    (h : SamePairedPosImage C D) : SamePairedPosImage D C := by
  intro r hr
  have hrC : PairedAt C.edges C.base r :=
    Zpd.PaperM2.ThreeCubePrivate.paired_right_of_cubePairs_eq hP.symm hr
  exact (h r hrC).symm

/-- Equality of paired position images is transitive along equal label
matchings. -/
lemma samePairedPosImage_trans {m t : ℕ} {C D E : CubeTerm F m t}
    (hCD : cubePairs C.edges C.base = cubePairs D.edges D.base)
    (_hDE : cubePairs D.edges D.base = cubePairs E.edges E.base)
    (hCDimg : SamePairedPosImage C D) (hDEimg : SamePairedPosImage D E) :
    SamePairedPosImage C E := by
  intro r hr
  have hrD : PairedAt D.edges D.base r :=
    Zpd.PaperM2.ThreeCubePrivate.paired_right_of_cubePairs_eq hCD hr
  exact (hCDimg r hr).trans (hDEimg r hrD)

/-- A pair with equal paired geometry but different global position images
has a free-label separator. -/
theorem exists_freeLabelSeparator_of_samePairedPosImage_of_ne {m t : ℕ}
    (C D : CubeTerm F m t)
    (hP : cubePairs C.edges C.base = cubePairs D.edges D.base)
    (hpaired : SamePairedPosImage C D)
    (hne : ¬ ∀ r, posImage (F := F) C.edges C.base r =
      posImage (F := F) D.edges D.base r) :
    ∃ r, FreeLabelSeparator C D r := by
  push Not at hne
  obtain ⟨r, hrne⟩ := hne
  have hrfree : ¬ PairedAt C.edges C.base r := by
    intro hr
    exact hrne (hpaired r hr)
  have hfreeC : ∀ e ∈ C.edges, r ≠ C.base e.pos ∧ r ≠ C.base e.succ := by
    intro e he
    constructor
    · intro hpos
      exact hrfree ⟨e, he, Or.inl hpos⟩
    · intro hsucc
      exact hrfree ⟨e, he, Or.inr hsucc⟩
  have hfreeD := free_right_of_cubePairs_eq hP hfreeC
  have hposition : C.base.symm r ≠ D.base.symm r := by
    intro heq
    apply hrne
    rw [posImage_eq_of_unpaired C.disjoint C.base hfreeC,
      posImage_eq_of_unpaired D.disjoint D.base hfreeD, heq]
  exact ⟨r, hfreeC, hfreeD, hposition⟩

/-- A free-label separator is an unpaired base move at the first cube's base
position of the separating label. -/
lemma unpairedBaseMove_of_freeLabelSeparator {m t : ℕ}
    (C D : CubeTerm F m t) {r : Fin m} (hsep : FreeLabelSeparator C D r) :
    UnpairedBaseMove C D := by
  let i : Fin m := C.base.symm r
  have hCi : C.base i = r := Equiv.apply_symm_apply C.base r
  refine ⟨i, ?_, ?_⟩
  · intro e he
    constructor
    · intro hipos
      apply (hsep.1 e he).1
      rw [← hipos]
      exact hCi.symm
    · intro hisucc
      apply (hsep.1 e he).2
      rw [← hisucc]
      exact hCi.symm
  · intro hbase
    apply hsep.2.2
    have hDi : D.base i = r := by rw [← hbase]; exact hCi
    have hDsymm : D.base.symm r = i := by
      rw [← hDi, Equiv.symm_apply_apply]
    exact hDsymm.symm

/-- The existential free-separator interface is exactly an unpaired base move
for common-matching cubes. -/
theorem unpairedBaseMove_iff_exists_freeLabelSeparator {m t : ℕ}
    (C D : CubeTerm F m t)
    (hP : cubePairs C.edges C.base = cubePairs D.edges D.base) :
    UnpairedBaseMove C D ↔ ∃ r, FreeLabelSeparator C D r := by
  constructor
  · exact exists_freeLabelSeparator_of_unpairedBaseMove C D hP
  · rintro ⟨r, hsep⟩
    exact unpairedBaseMove_of_freeLabelSeparator C D hsep

/-- Higher detection gives every nonzero anchor a competitor with the same
paired position geometry. -/
theorem exists_samePairedPosImage_competitor_of_higherDetected {q : ℕ}
    (C : CubeTerm F (2 * q) 3) (Cs : List (CubeTerm F (2 * q) 3))
    (hmatch : ∀ D ∈ Cs, cubePairs C.edges C.base = cubePairs D.edges D.base)
    (hC : C.coeff ≠ 0)
    (hhigher : ∀ T : Finset (Fin (2 * q)),
      Detected (eval C + evalList Cs) T → 3 < T.card) :
    ∃ D ∈ Cs, SamePairedPosImage C D := by
  have hbase : cubeVec (F := F) C.edges C.base C.base ≠ 0 := by
    rw [cubeVec_base C.edges C.disjoint C.base]
    exact one_ne_zero
  obtain ⟨D, hD, ρ, hDcoeff, hρ, hblock, _hpos, _hvalue⟩ :=
    Zpd.PaperM2.JointPositionCancellation.exists_depthThree_jointPosition_competitor_of_higherDetected
      C Cs (card_leftTransversal C) hC (edgeCover_leftTransversal C) hbase hhigher
  exact ⟨D, hD, samePairedPosImage_of_sameBlock_leftTransversal
    C D (hmatch D hD) hDcoeff hρ hblock⟩

/-- Higher detection and pairwise-different global position images give every
anchor a distinct mate with equal paired geometry and a free-label separator. -/
theorem exists_freeLabelSeparator_competitor_of_higherDetected {q : ℕ}
    (C : CubeTerm F (2 * q) 3) (Cs : List (CubeTerm F (2 * q) 3))
    (hmatch : ∀ D ∈ Cs, cubePairs C.edges C.base = cubePairs D.edges D.base)
    (hne : ∀ D ∈ Cs, ¬ ∀ r, posImage (F := F) C.edges C.base r =
      posImage (F := F) D.edges D.base r)
    (hC : C.coeff ≠ 0)
    (hhigher : ∀ T : Finset (Fin (2 * q)),
      Detected (eval C + evalList Cs) T → 3 < T.card) :
    ∃ D ∈ Cs, D ≠ C ∧ SamePairedPosImage C D ∧ ∃ r, FreeLabelSeparator C D r := by
  obtain ⟨D, hD, hpaired⟩ := exists_samePairedPosImage_competitor_of_higherDetected
    C Cs hmatch hC hhigher
  obtain ⟨r, hsep⟩ := exists_freeLabelSeparator_of_samePairedPosImage_of_ne
    C D (hmatch D hD) hpaired (hne D hD)
  have hDC : D ≠ C := by
    intro heq
    subst D
    exact hsep.2.2 rfl
  exact ⟨D, hD, hDC, hpaired, r, hsep⟩

/-- A symmetric, transitive relation with a mate at every one of four
vertices has a perfect matching. -/
lemma exists_perfectMatching_of_four_mates {A : Type*} (R : A → A → Prop)
    (hsymm : ∀ {X Y}, R X Y → R Y X)
    (htrans : ∀ {X Y Z}, R X Y → R Y Z → R X Z)
    {C D E G : A}
    (hC : R C D ∨ R C E ∨ R C G)
    (hD : R D C ∨ R D E ∨ R D G)
    (hE : R E C ∨ R E D ∨ R E G)
    (hG : R G C ∨ R G D ∨ R G E) :
    (R C D ∧ R E G) ∨ (R C E ∧ R D G) ∨ (R C G ∧ R D E) := by
  by_cases hCD : R C D
  · by_cases hCE : R C E
    · -- Once `C` is joined to `D,E`, any mate of `G` joins it to `E`.
      left
      refine ⟨hCD, ?_⟩
      rcases hG with hGC | hGD | hGE
      · exact htrans (hsymm hCE) (hsymm hGC)
      · exact htrans (hsymm hCE) (htrans hCD (hsymm hGD))
      · exact hsymm hGE
    · by_cases hCG : R C G
      · -- Dually, any mate of `E` joins it to `G`.
        left
        refine ⟨hCD, ?_⟩
        rcases hE with hEC | hED | hEG
        · exact htrans hEC hCG
        · exact htrans hED (htrans (hsymm hCD) hCG)
        · exact hEG
      · -- If `D` is the only mate of `C`, the other two cubes must be mates.
        left
        refine ⟨hCD, ?_⟩
        rcases hE with hEC | hED | hEG
        · exact (hCE (hsymm hEC)).elim
        · exact (hCE (htrans hCD (hsymm hED))).elim
        · exact hEG
  · by_cases hCE : R C E
    · -- If `E` is the only mate of `C`, the other two cubes must be mates.
      right
      left
      refine ⟨hCE, ?_⟩
      rcases hD with hDC | hDE | hDG
      · exact (hCD (hsymm hDC)).elim
      · exact (hCD (htrans hCE (hsymm hDE))).elim
      · exact hDG
    · by_cases hCG : R C G
      · -- The last possible mate of `C` forces the last pairing.
        right
        right
        refine ⟨hCG, ?_⟩
        rcases hE with hEC | hED | hEG
        · exact (hCE (hsymm hEC)).elim
        · exact hsymm hED
        · exact (hCE (htrans hCG (hsymm hEG))).elim
      · exact (hC.elim (fun h => hCD h) (fun h => h.elim (fun h => hCE h) (fun h => hCG h))).elim

/-- A mate with identical paired geometry and an actual free-label separator. -/
def PairedFreeMate {m t : ℕ} (C D : CubeTerm F m t) : Prop :=
  SamePairedPosImage C D ∧ ∃ r, FreeLabelSeparator C D r

/-- Every paired free mate has the canonical unpaired-base-move geometry. -/
lemma unpairedBaseMove_of_pairedFreeMate {m t : ℕ} {C D : CubeTerm F m t}
    (h : PairedFreeMate C D) : UnpairedBaseMove C D := by
  obtain ⟨r, hsep⟩ := h.2
  exact unpairedBaseMove_of_freeLabelSeparator C D hsep

/-- Pairwise-different global images upgrade equal paired geometry to a
`PairedFreeMate`. -/
lemma pairedFreeMate_of_samePairedPosImage_of_ne {m t : ℕ}
    (C D : CubeTerm F m t)
    (hP : cubePairs C.edges C.base = cubePairs D.edges D.base)
    (hpaired : SamePairedPosImage C D)
    (hne : ¬ ∀ r, posImage (F := F) C.edges C.base r =
      posImage (F := F) D.edges D.base r) : PairedFreeMate C D := by
  exact ⟨hpaired, exists_freeLabelSeparator_of_samePairedPosImage_of_ne
    C D hP hpaired hne⟩

/-- **Paired-geometry perfect-matching alternative.**  In the common-matching
branch of a higher-detected sharp four-cube residual, the four cubes can be
paired in one of the three possible ways.  Each paired couple has identical
paired position geometry and a free-label separator.  Cross-couple paired
geometry is unrestricted, so the mixed 2+2 grid and the single-class model
are both retained. -/
theorem exists_pairedFreeMate_perfectMatching_of_sharpResidual {q : ℕ}
    (C D E G : CubeTerm F (2 * q) 3)
    (hres : Zpd.PaperM2.FourCubeSharpResidual.FourCubeSharpResidual C D E G)
    (hcommon : cubePairs C.edges C.base = cubePairs D.edges D.base ∧
      cubePairs C.edges C.base = cubePairs E.edges E.base ∧
      cubePairs C.edges C.base = cubePairs G.edges G.base)
    (hhigher : ∀ T : Finset (Fin (2 * q)),
      Detected (eval C + eval D + eval E + eval G) T → 3 < T.card)
    (hC : C.coeff ≠ 0) (hD : D.coeff ≠ 0) (hE : E.coeff ≠ 0)
    (hG : G.coeff ≠ 0) :
    (PairedFreeMate C D ∧ PairedFreeMate E G) ∨
      (PairedFreeMate C E ∧ PairedFreeMate D G) ∨
      (PairedFreeMate C G ∧ PairedFreeMate D E) := by
  obtain ⟨hCD, hCE, hCG⟩ := hcommon
  obtain ⟨hCDne, hCEne, hCGne, hDEne, hDGne, hEGne⟩ := hres.2 ⟨hCD, hCE, hCG⟩
  have hhigherC : ∀ T : Finset (Fin (2 * q)),
      Detected (eval C + evalList [D, E, G]) T → 3 < T.card := by
    simpa only [evalList_cons, evalList_nil, add_zero, add_assoc] using hhigher
  have hhigherD : ∀ T : Finset (Fin (2 * q)),
      Detected (eval D + evalList [C, E, G]) T → 3 < T.card := by
    intro T hdet
    apply hhigher T
    have heq : eval D + evalList [C, E, G] = eval C + eval D + eval E + eval G := by
      simp only [evalList_cons, evalList_nil, add_zero]
      abel
    rwa [heq] at hdet
  have hhigherE : ∀ T : Finset (Fin (2 * q)),
      Detected (eval E + evalList [C, D, G]) T → 3 < T.card := by
    intro T hdet
    apply hhigher T
    have heq : eval E + evalList [C, D, G] = eval C + eval D + eval E + eval G := by
      simp only [evalList_cons, evalList_nil, add_zero]
      abel
    rwa [heq] at hdet
  have hhigherG : ∀ T : Finset (Fin (2 * q)),
      Detected (eval G + evalList [C, D, E]) T → 3 < T.card := by
    intro T hdet
    apply hhigher T
    have heq : eval G + evalList [C, D, E] = eval C + eval D + eval E + eval G := by
      simp only [evalList_cons, evalList_nil, add_zero]
      abel
    rwa [heq] at hdet
  have hmatchC : ∀ Y ∈ [D, E, G], cubePairs C.edges C.base = cubePairs Y.edges Y.base := by
    intro Y hY
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hY
    rcases hY with rfl | rfl | rfl
    · exact hCD
    · exact hCE
    · exact hCG
  have hmatchD : ∀ Y ∈ [C, E, G], cubePairs D.edges D.base = cubePairs Y.edges Y.base := by
    intro Y hY
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hY
    rcases hY with rfl | rfl | rfl
    · exact hCD.symm
    · exact hCD.symm.trans hCE
    · exact hCD.symm.trans hCG
  have hmatchE : ∀ Y ∈ [C, D, G], cubePairs E.edges E.base = cubePairs Y.edges Y.base := by
    intro Y hY
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hY
    rcases hY with rfl | rfl | rfl
    · exact hCE.symm
    · exact hCE.symm.trans hCD
    · exact hCE.symm.trans hCG
  have hmatchG : ∀ Y ∈ [C, D, E], cubePairs G.edges G.base = cubePairs Y.edges Y.base := by
    intro Y hY
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hY
    rcases hY with rfl | rfl | rfl
    · exact hCG.symm
    · exact hCG.symm.trans hCD
    · exact hCG.symm.trans hCE
  have hCmate : (cubePairs C.edges C.base = cubePairs D.edges D.base ∧
      SamePairedPosImage C D) ∨
    (cubePairs C.edges C.base = cubePairs E.edges E.base ∧
      SamePairedPosImage C E) ∨
    (cubePairs C.edges C.base = cubePairs G.edges G.base ∧
      SamePairedPosImage C G) := by
    obtain ⟨Y, hY, hpaired⟩ := exists_samePairedPosImage_competitor_of_higherDetected
      C [D, E, G] hmatchC hC hhigherC
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hY
    rcases hY with rfl | rfl | rfl
    · exact Or.inl ⟨hCD, hpaired⟩
    · exact Or.inr (Or.inl ⟨hCE, hpaired⟩)
    · exact Or.inr (Or.inr ⟨hCG, hpaired⟩)
  have hDmate : (cubePairs D.edges D.base = cubePairs C.edges C.base ∧
      SamePairedPosImage D C) ∨
    (cubePairs D.edges D.base = cubePairs E.edges E.base ∧
      SamePairedPosImage D E) ∨
    (cubePairs D.edges D.base = cubePairs G.edges G.base ∧
      SamePairedPosImage D G) := by
    obtain ⟨Y, hY, hpaired⟩ := exists_samePairedPosImage_competitor_of_higherDetected
      D [C, E, G] hmatchD hD hhigherD
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hY
    rcases hY with rfl | rfl | rfl
    · exact Or.inl ⟨hCD.symm, hpaired⟩
    · exact Or.inr (Or.inl ⟨hCD.symm.trans hCE, hpaired⟩)
    · exact Or.inr (Or.inr ⟨hCD.symm.trans hCG, hpaired⟩)
  have hEmate : (cubePairs E.edges E.base = cubePairs C.edges C.base ∧
      SamePairedPosImage E C) ∨
    (cubePairs E.edges E.base = cubePairs D.edges D.base ∧
      SamePairedPosImage E D) ∨
    (cubePairs E.edges E.base = cubePairs G.edges G.base ∧
      SamePairedPosImage E G) := by
    obtain ⟨Y, hY, hpaired⟩ := exists_samePairedPosImage_competitor_of_higherDetected
      E [C, D, G] hmatchE hE hhigherE
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hY
    rcases hY with rfl | rfl | rfl
    · exact Or.inl ⟨hCE.symm, hpaired⟩
    · exact Or.inr (Or.inl ⟨hCE.symm.trans hCD, hpaired⟩)
    · exact Or.inr (Or.inr ⟨hCE.symm.trans hCG, hpaired⟩)
  have hGmate : (cubePairs G.edges G.base = cubePairs C.edges C.base ∧
      SamePairedPosImage G C) ∨
    (cubePairs G.edges G.base = cubePairs D.edges D.base ∧
      SamePairedPosImage G D) ∨
    (cubePairs G.edges G.base = cubePairs E.edges E.base ∧
      SamePairedPosImage G E) := by
    obtain ⟨Y, hY, hpaired⟩ := exists_samePairedPosImage_competitor_of_higherDetected
      G [C, D, E] hmatchG hG hhigherG
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hY
    rcases hY with rfl | rfl | rfl
    · exact Or.inl ⟨hCG.symm, hpaired⟩
    · exact Or.inr (Or.inl ⟨hCG.symm.trans hCD, hpaired⟩)
    · exact Or.inr (Or.inr ⟨hCG.symm.trans hCE, hpaired⟩)
  let R : CubeTerm F (2 * q) 3 → CubeTerm F (2 * q) 3 → Prop := fun X Y =>
    cubePairs X.edges X.base = cubePairs Y.edges Y.base ∧ SamePairedPosImage X Y
  have hsymm : ∀ {X Y : CubeTerm F (2 * q) 3}, R X Y → R Y X := by
    intro X Y h
    exact ⟨h.1.symm, samePairedPosImage_symm h.1 h.2⟩
  have htrans : ∀ {X Y Z : CubeTerm F (2 * q) 3}, R X Y → R Y Z → R X Z := by
    intro X Y Z hXY hYZ
    exact ⟨hXY.1.trans hYZ.1,
      samePairedPosImage_trans hXY.1 hYZ.1 hXY.2 hYZ.2⟩
  rcases exists_perfectMatching_of_four_mates R hsymm htrans
    hCmate hDmate hEmate hGmate with hp | hp | hp
  · exact Or.inl ⟨pairedFreeMate_of_samePairedPosImage_of_ne C D hp.1.1 hp.1.2 hCDne,
      pairedFreeMate_of_samePairedPosImage_of_ne E G hp.2.1 hp.2.2 hEGne⟩
  · exact Or.inr (Or.inl ⟨pairedFreeMate_of_samePairedPosImage_of_ne C E hp.1.1 hp.1.2 hCEne,
      pairedFreeMate_of_samePairedPosImage_of_ne D G hp.2.1 hp.2.2 hDGne⟩)
  · exact Or.inr (Or.inr ⟨pairedFreeMate_of_samePairedPosImage_of_ne C G hp.1.1 hp.1.2 hCGne,
      pairedFreeMate_of_samePairedPosImage_of_ne D E hp.2.1 hp.2.2 hDEne⟩)

end Zpd.PaperM2.FourCubePairedGeometryAlternative
