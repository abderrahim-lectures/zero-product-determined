import Research.Zpd.PaperNullstellensatzM2TerminalFreeResidual

/-!
# Free-base moves in the oriented sharp four-cube residual

Terminal ordering is not needed to compare the *global* position images of
oriented paired bases.  At a paired label their images agree; at an unpaired
label each image is a singleton determined by the base word.  Consequently an
unpaired base move is exactly a failure of global position-image equality.

For four oriented cubes this turns all six image inequalities in
`FourCubeSharpResidual` into six genuine `UnpairedBaseMove`s.  Three moves
from one distinguished cube also give an explicit set of at most three free
labels.  Retaining that set on any common-matching cover detects the whole
four-cube sum; different competitors may use different labels in the set.
No terminal-free normalization is assumed.
-/

open scoped BigOperators
open Classical

namespace Zpd.PaperM2.OrientedFreeMoveResidual

open Zpd.PaperM2.PartitionKernel
open Zpd.PaperM2.CubeFiltration
open Zpd.PaperM2.GlobalCubeSign
open Zpd.PaperM2.TwoCubeConnectivity
open Zpd.PaperM2.TwoCubeCancellation
open Zpd.PaperM2.RecursiveJointPrivacy
open Zpd.PaperM2.FourCubeTwoPairCoefficient
open Zpd.PaperM2.FourCubeUnpairedSeparator
open Zpd.PaperM2.FourCubePairImageResidual
open Zpd.PaperM2.FourCubeSharpResidual
open Zpd.PaperM2.TerminalFreeResidual

universe u
variable {F : Type u} [Field F]

/-- A moved unpaired position prevents equality of the global position-image
functions.  The label at that position is free in both oriented cubes, so its
two singleton images are different. -/
theorem not_forall_posImage_eq_of_unpairedBaseMove_of_orientedPairedBase
    {m t : ℕ} (C D : CubeTerm F m t)
    (hor : OrientedPairedBase C D) (hmove : UnpairedBaseMove C D) :
    ¬ ∀ r, posImage (F := F) C.edges C.base r =
      posImage (F := F) D.edges D.base r := by
  obtain ⟨r, hsep⟩ := exists_freeLabelSeparator_of_unpairedBaseMove C D
    (cubePairs_eq_of_orientedPairedBase hor) hmove
  intro hall
  have himg := hall r
  rw [posImage_eq_of_unpaired C.disjoint C.base hsep.1,
    posImage_eq_of_unpaired D.disjoint D.base hsep.2.1] at himg
  have hval : (C.base.symm r).val = (D.base.symm r).val :=
    Finset.singleton_inj.mp himg
  exact hsep.2.2 (Fin.ext hval)

/-- Conversely, different global position images of oriented paired bases
supply an actual move at a position outside the edge list.  A paired label
cannot witness the inequality, and the inverse base position of a free-label
witness is the required moved position. -/
theorem unpairedBaseMove_of_not_forall_posImage_eq_of_orientedPairedBase
    {m t : ℕ} (C D : CubeTerm F m t)
    (hor : OrientedPairedBase C D)
    (hne : ¬ ∀ r, posImage (F := F) C.edges C.base r =
      posImage (F := F) D.edges D.base r) :
    UnpairedBaseMove C D := by
  push Not at hne
  obtain ⟨r, hne⟩ := hne
  by_cases hp : PairedAt C.edges C.base r
  · exact (hne (posImage_eq_of_paired_of_orientedPairedBase hor hp)).elim
  · have hfreeC : ∀ e ∈ C.edges,
        r ≠ C.base e.pos ∧ r ≠ C.base e.succ := by
      intro e he
      constructor
      · intro hpos
        exact hp ⟨e, he, Or.inl hpos⟩
      · intro hsucc
        exact hp ⟨e, he, Or.inr hsucc⟩
    have hfreeD : ∀ e ∈ D.edges,
        r ≠ D.base e.pos ∧ r ≠ D.base e.succ :=
      free_right_of_cubePairs_eq (cubePairs_eq_of_orientedPairedBase hor) hfreeC
    have hposition : C.base.symm r ≠ D.base.symm r := by
      intro heq
      apply hne
      rw [posImage_eq_of_unpaired C.disjoint C.base hfreeC,
        posImage_eq_of_unpaired D.disjoint D.base hfreeD, heq]
    refine ⟨C.base.symm r, symm_outside_of_not_pairedAt C.base hp, ?_⟩
    rw [Equiv.apply_symm_apply]
    intro hvalue
    apply hposition
    have hinv := congrArg D.base.symm hvalue
    rw [Equiv.symm_apply_apply] at hinv
    exact hinv.symm

/-- **Exact two-cube normal form.**  For oriented paired bases, an unpaired
base move is equivalent to inequality of the global position-image functions. -/
theorem unpairedBaseMove_iff_not_forall_posImage_eq_of_orientedPairedBase
    {m t : ℕ} (C D : CubeTerm F m t) (hor : OrientedPairedBase C D) :
    UnpairedBaseMove C D ↔
      ¬ ∀ r, posImage (F := F) C.edges C.base r =
        posImage (F := F) D.edges D.base r := by
  constructor
  · exact not_forall_posImage_eq_of_unpairedBaseMove_of_orientedPairedBase C D hor
  · exact unpairedBaseMove_of_not_forall_posImage_eq_of_orientedPairedBase C D hor

/-- All six ordered pairs have a genuine move at an unpaired position. -/
def PairwiseUnpairedBaseMove {m t : ℕ} (C D E G : CubeTerm F m t) : Prop :=
  UnpairedBaseMove C D ∧ UnpairedBaseMove C E ∧ UnpairedBaseMove C G ∧
    UnpairedBaseMove D E ∧ UnpairedBaseMove D G ∧ UnpairedBaseMove E G

/-- **Six-pair normal form.**  In oriented common geometry, pairwise-distinct
position images are equivalent to pairwise unpaired base moves. -/
theorem pairwiseUnpairedBaseMove_iff_pairwiseDistinctPosImage
    {m t : ℕ} (C D E G : CubeTerm F m t)
    (hCD : OrientedPairedBase C D) (hCE : OrientedPairedBase C E)
    (hCG : OrientedPairedBase C G) :
    PairwiseUnpairedBaseMove C D E G ↔ PairwiseDistinctPosImage C D E G := by
  have hDC : OrientedPairedBase D C := orientedPairedBase_symm hCD
  have hDE : OrientedPairedBase D E := orientedPairedBase_trans hDC hCE
  have hDG : OrientedPairedBase D G := orientedPairedBase_trans hDC hCG
  have hEC : OrientedPairedBase E C := orientedPairedBase_symm hCE
  have hEG : OrientedPairedBase E G := orientedPairedBase_trans hEC hCG
  constructor
  · rintro ⟨hmoveCD, hmoveCE, hmoveCG, hmoveDE, hmoveDG, hmoveEG⟩
    exact ⟨not_forall_posImage_eq_of_unpairedBaseMove_of_orientedPairedBase C D hCD hmoveCD,
      not_forall_posImage_eq_of_unpairedBaseMove_of_orientedPairedBase C E hCE hmoveCE,
      not_forall_posImage_eq_of_unpairedBaseMove_of_orientedPairedBase C G hCG hmoveCG,
      not_forall_posImage_eq_of_unpairedBaseMove_of_orientedPairedBase D E hDE hmoveDE,
      not_forall_posImage_eq_of_unpairedBaseMove_of_orientedPairedBase D G hDG hmoveDG,
      not_forall_posImage_eq_of_unpairedBaseMove_of_orientedPairedBase E G hEG hmoveEG⟩
  · rintro ⟨himgCD, himgCE, himgCG, himgDE, himgDG, himgEG⟩
    exact ⟨unpairedBaseMove_of_not_forall_posImage_eq_of_orientedPairedBase C D hCD himgCD,
      unpairedBaseMove_of_not_forall_posImage_eq_of_orientedPairedBase C E hCE himgCE,
      unpairedBaseMove_of_not_forall_posImage_eq_of_orientedPairedBase C G hCG himgCG,
      unpairedBaseMove_of_not_forall_posImage_eq_of_orientedPairedBase D E hDE himgDE,
      unpairedBaseMove_of_not_forall_posImage_eq_of_orientedPairedBase D G hDG himgDG,
      unpairedBaseMove_of_not_forall_posImage_eq_of_orientedPairedBase E G hEG himgEG⟩

/-- Three unpaired moves from one distinguished cube produce a three-label
free-separator set.  Every common-matching cover retaining the whole set is
detected.  This is a finite joint-separator certificate, not a claim that one
label must separate all three competitors. -/
theorem exists_threeLabel_detection_separator_of_unpairedBaseMove
    {m t : ℕ} (C D E G : CubeTerm F m t)
    (hCD : OrientedPairedBase C D) (hCE : OrientedPairedBase C E)
    (hCG : OrientedPairedBase C G) (hC : C.coeff ≠ 0)
    (hmoveCD : UnpairedBaseMove C D) (hmoveCE : UnpairedBaseMove C E)
    (hmoveCG : UnpairedBaseMove C G) :
    ∃ R : Finset (Fin m), R.card ≤ 3 ∧
      (∀ r ∈ R, ∀ e ∈ C.edges, r ≠ C.base e.pos ∧ r ≠ C.base e.succ) ∧
      ∀ U : Finset (Fin m), PairCover (cubePairs C.edges C.base) U → R ⊆ U →
        Detected (eval C + eval D + eval E + eval G) U := by
  obtain ⟨rD, hsD⟩ := exists_freeLabelSeparator_of_unpairedBaseMove C D
    (cubePairs_eq_of_orientedPairedBase hCD) hmoveCD
  obtain ⟨rE, hsE⟩ := exists_freeLabelSeparator_of_unpairedBaseMove C E
    (cubePairs_eq_of_orientedPairedBase hCE) hmoveCE
  obtain ⟨rG, hsG⟩ := exists_freeLabelSeparator_of_unpairedBaseMove C G
    (cubePairs_eq_of_orientedPairedBase hCG) hmoveCG
  refine ⟨{rD, rE, rG}, Finset.card_le_three, ?_, ?_⟩
  · intro r hr
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl
    · exact hsD.1
    · exact hsE.1
    · exact hsG.1
  · intro U hUP hRU
    have hfree : ∀ X ∈ [D, E, G], ∀ r ∈ ({rD, rE, rG} : Finset (Fin m)),
        ∀ e ∈ X.edges, r ≠ X.base e.pos ∧ r ≠ X.base e.succ := by
      intro X hX r hr
      have hrC : ∀ e ∈ C.edges, r ≠ C.base e.pos ∧ r ≠ C.base e.succ := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hr
        rcases hr with rfl | rfl | rfl
        · exact hsD.1
        · exact hsE.1
        · exact hsG.1
      have hCX : cubePairs C.edges C.base = cubePairs X.edges X.base := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hX
        rcases hX with rfl | rfl | rfl
        · exact cubePairs_eq_of_orientedPairedBase hCD
        · exact cubePairs_eq_of_orientedPairedBase hCE
        · exact cubePairs_eq_of_orientedPairedBase hCG
      exact free_right_of_cubePairs_eq hCX hrC
    have hseparate : ∀ X ∈ [D, E, G], ∃ r ∈ ({rD, rE, rG} : Finset (Fin m)),
        X.base.symm r ≠ C.base.symm r := by
      intro X hX
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hX
      rcases hX with rfl | rfl | rfl
      · exact ⟨rD, Finset.mem_insert_self _ _, hsD.2.2.symm⟩
      · exact ⟨rE, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), hsE.2.2.symm⟩
      · exact ⟨rG, Finset.mem_insert_of_mem
          (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)), hsG.2.2.symm⟩
    have hcover : EdgeCover C.edges C.base U := edgeCover_of_pairCover_cubePairs hUP
    have hdet := detected_eval_add_evalList_of_unpaired_base_separation
      C [D, E, G] {rD, rE, rG} hRU hC hcover hfree hseparate
    simpa only [evalList_cons, evalList_nil, add_zero, add_assoc] using hdet

/-- **Oriented sharp-residual alternative.**  Higher detection gives middle
connectivity, or the full sharp residual holds together with six genuine
unpaired base moves.  No terminal-free hypothesis occurs. -/
theorem middleConnected_or_sharpResidual_with_pairwiseUnpairedBaseMove
    {q : ℕ} (C D E G : CubeTerm F (2 * q) 3)
    (hCD : OrientedPairedBase C D) (hCE : OrientedPairedBase C E)
    (hCG : OrientedPairedBase C G)
    (hhigher : ∀ T : Finset (Fin (2 * q)),
      Detected (eval C + eval D + eval E + eval G) T → 3 < T.card)
    (hC : C.coeff ≠ 0) (hD : D.coeff ≠ 0) (hE : E.coeff ≠ 0)
    (hG : G.coeff ≠ 0) :
    MiddleConnected (eval C + eval D + eval E + eval G) q (q + 1) ∨
      (FourCubeSharpResidual C D E G ∧ PairwiseUnpairedBaseMove C D E G) := by
  rcases middleConnected_or_sharpResidual_of_higherDetected_fourCube
    C D E G hhigher hC hD hE hG with hconn | hres
  · exact Or.inl hconn
  · have hcommon : cubePairs C.edges C.base = cubePairs D.edges D.base ∧
        cubePairs C.edges C.base = cubePairs E.edges E.base ∧
          cubePairs C.edges C.base = cubePairs G.edges G.base :=
      ⟨cubePairs_eq_of_orientedPairedBase hCD,
        cubePairs_eq_of_orientedPairedBase hCE,
        cubePairs_eq_of_orientedPairedBase hCG⟩
    have hdistinct : PairwiseDistinctPosImage C D E G := hres.2 hcommon
    have hmoves : PairwiseUnpairedBaseMove C D E G :=
      (pairwiseUnpairedBaseMove_iff_pairwiseDistinctPosImage
        C D E G hCD hCE hCG).mpr hdistinct
    exact Or.inr ⟨hres, hmoves⟩

/-- Positions occurring at an endpoint of an edge in the list. -/
def edgePositions {m : ℕ} (l : List (Edge m)) : Finset (Fin m) :=
  (l.flatMap fun e => [e.pos, e.succ]).toFinset

/-- Membership in the edge-position set has the expected endpoint form. -/
lemma mem_edgePositions_iff {m : ℕ} {l : List (Edge m)} {i : Fin m} :
    i ∈ edgePositions l ↔ ∃ e ∈ l, i = e.pos ∨ i = e.succ := by
  simp only [edgePositions, List.mem_toFinset, List.mem_flatMap, List.mem_cons,
    List.not_mem_nil, or_false]
  done

/-- The endpoint positions of a cons are the two new endpoints together with
all old endpoint positions. -/
lemma edgePositions_cons {m : ℕ} (e : Edge m) (l : List (Edge m)) :
    edgePositions (e :: l) = insert e.pos (insert e.succ (edgePositions l)) := by
  ext i
  simp [mem_edgePositions_iff, or_assoc]
  done

/-- Disjoint edges have exactly two new endpoint positions per edge. -/
lemma card_edgePositions {m : ℕ} {l : List (Edge m)} (hl : DisjointEdges l) :
    (edgePositions l).card = 2 * l.length := by
  induction l with
  | nil =>
      simp [edgePositions]
      done
  | cons e rest ih =>
      have hrest : DisjointEdges rest := disjointEdges_tail hl
      have hpos : e.pos ∉ edgePositions rest := by
        intro hmem
        obtain ⟨f, hf, hval⟩ := mem_edgePositions_iff.mp hmem
        have hdis := disjointEdges_head hl f hf
        rcases hval with hval | hval
        · exact edgeDisjoint_pos_ne hdis hval
        · exact edgeDisjoint_pos_ne_succ hdis hval
      have hsucc : e.succ ∉ edgePositions rest := by
        intro hmem
        obtain ⟨f, hf, hval⟩ := mem_edgePositions_iff.mp hmem
        have hdis := disjointEdges_head hl f hf
        rcases hval with hval | hval
        · exact edgeDisjoint_succ_ne_pos hdis hval
        · exact edgeDisjoint_succ_ne_succ hdis hval
      have hposInsert : e.pos ∉ insert e.succ (edgePositions rest) := by
        intro hmem
        rcases Finset.mem_insert.mp hmem with hval | hmem
        · exact Edge.pos_ne_succ e hval
        · exact hpos hmem
      rw [edgePositions_cons, Finset.card_insert_of_notMem hposInsert,
        Finset.card_insert_of_notMem hsucc, ih hrest]
      simp only [List.length_cons]
      have harith : 2 * rest.length + 1 + 1 = 2 * (rest.length + 1) := by
        omega; done
      exact harith

/-- Positions outside every edge in the list. -/
def freePositions {m : ℕ} (l : List (Edge m)) : Finset (Fin m) :=
  (edgePositions l)ᶜ

/-- A free position is precisely one unequal to both endpoints of every edge. -/
lemma mem_freePositions_iff {m : ℕ} {l : List (Edge m)} {i : Fin m} :
    i ∈ freePositions l ↔ ∀ e ∈ l, i ≠ e.pos ∧ i ≠ e.succ := by
  simp only [freePositions, Finset.mem_compl, mem_edgePositions_iff]
  push Not
  rfl

/-- The number of free positions is the ambient dimension minus twice the
number of disjoint edges. -/
lemma card_freePositions {m : ℕ} {l : List (Edge m)} (hl : DisjointEdges l) :
    (freePositions l).card = m - 2 * l.length := by
  rw [freePositions, Finset.card_compl, card_edgePositions hl, Fintype.card_fin]

/-- Oriented paired bases are reflexive. -/
lemma orientedPairedBase_refl {m t : ℕ} (C : CubeTerm F m t) :
    OrientedPairedBase C C := by
  exact ⟨rfl, fun _ _ => ⟨rfl, rfl⟩⟩

/-- The relative permutation of oriented paired bases preserves free
positions.  At an edge endpoint the two bases agree, so a free position cannot
be mapped onto that endpoint. -/
lemma mapsTo_freePositions_of_orientedPairedBase {m t : ℕ}
    (C D : CubeTerm F m t) (hor : OrientedPairedBase C D)
    {i : Fin m} (hi : i ∈ freePositions C.edges) :
    (C.base.symm * D.base) i ∈ freePositions C.edges := by
  apply mem_freePositions_iff.mpr
  intro e he
  have hbase := hor.2 e he
  have hiFree := mem_freePositions_iff.mp hi e he
  constructor
  · intro hpos
    have hvalue := congrArg C.base hpos
    simp only [Equiv.Perm.mul_apply, Equiv.apply_symm_apply] at hvalue
    have hiEq : i = e.pos := D.base.injective (hvalue.trans hbase.1)
    exact hiFree.1 hiEq
  · intro hsucc
    have hvalue := congrArg C.base hsucc
    simp only [Equiv.Perm.mul_apply, Equiv.apply_symm_apply] at hvalue
    have hiEq : i = e.succ := D.base.injective (hvalue.trans hbase.2)
    exact hiFree.2 hiEq

/-- Restriction of the relative base permutation to the free-position subtype.
Oriented paired bases make this a well-defined permutation in both directions. -/
noncomputable def freePositionRatio {m t : ℕ} (C D : CubeTerm F m t)
    (hor : OrientedPairedBase C D) : Equiv.Perm (freePositions C.edges) :=
  (C.base.symm * D.base).subtypeEquiv (fun i => by
    constructor
    · exact mapsTo_freePositions_of_orientedPairedBase C D hor
    · intro hi
      have hDC : OrientedPairedBase D C := orientedPairedBase_symm hor
      have hmemD : (C.base.symm * D.base) i ∈ freePositions D.edges := by
        rwa [← hor.1]
      have hout := mapsTo_freePositions_of_orientedPairedBase D C hDC hmemD
      have hid : (D.base.symm * C.base) ((C.base.symm * D.base) i) = i := by
        simp only [Equiv.Perm.mul_apply, Equiv.apply_symm_apply,
          Equiv.symm_apply_apply]
      rw [← hor.1] at hout
      rwa [hid] at hout)

/-- An unpaired move makes two restricted relative permutations different:
evaluate them at the moved position. -/
theorem freePositionRatio_ne_of_unpairedBaseMove {m t : ℕ}
    (C D E : CubeTerm F m t)
    (hCD : OrientedPairedBase C D) (hCE : OrientedPairedBase C E)
    (hmove : UnpairedBaseMove D E) :
    freePositionRatio C D hCD ≠ freePositionRatio C E hCE := by
  intro heq
  obtain ⟨i, hi, hne⟩ := hmove
  have hiS : i ∈ freePositions C.edges := by
    apply mem_freePositions_iff.mpr
    intro e he
    apply hi e
    rwa [← hCD.1]
  let iS : freePositions C.edges := ⟨i, hiS⟩
  have happ := congrArg
    (fun p : Equiv.Perm (freePositions C.edges) => (p iS : Fin m)) heq
  change C.base.symm (D.base i) = C.base.symm (E.base i) at happ
  exact hne (C.base.symm.injective happ)

/-- Three pairwise moves cannot occur when there are only two free positions.
The three relative permutations would otherwise inject a three-element type
into the two-element permutation group on those positions. -/
theorem not_pairwiseUnpairedBaseMove_of_freePositions_card_eq_two
    {m t : ℕ} (C D E G : CubeTerm F m t)
    (hCD : OrientedPairedBase C D) (hCE : OrientedPairedBase C E)
    (hCG : OrientedPairedBase C G)
    (hcard : (freePositions C.edges).card = 2)
    (hmoves : PairwiseUnpairedBaseMove C D E G) : False := by
  have hCC : OrientedPairedBase C C := orientedPairedBase_refl C
  let pC : Equiv.Perm (freePositions C.edges) := freePositionRatio C C hCC
  let pD : Equiv.Perm (freePositions C.edges) := freePositionRatio C D hCD
  let pE : Equiv.Perm (freePositions C.edges) := freePositionRatio C E hCE
  let f : Fin 3 → Equiv.Perm (freePositions C.edges) := ![pC, pD, pE]
  have h01 : f 0 ≠ f 1 := by
    dsimp only [f, pC, pD]
    exact freePositionRatio_ne_of_unpairedBaseMove C C D hCC hCD hmoves.1
  have h02 : f 0 ≠ f 2 := by
    dsimp only [f, pC, pE]
    exact freePositionRatio_ne_of_unpairedBaseMove C C E hCC hCE hmoves.2.1
  have h12 : f 1 ≠ f 2 := by
    dsimp only [f, pD, pE]
    exact freePositionRatio_ne_of_unpairedBaseMove C D E hCD hCE hmoves.2.2.2.1
  have hf : Function.Injective f := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
    done
  have hle := Fintype.card_le_of_injective f hf
  have hpermCard : Fintype.card (Equiv.Perm (freePositions C.edges)) ≤ 2 := by
    rw [Fintype.card_perm, Fintype.card_coe, hcard, Nat.factorial_two]
  have hbad : 3 ≤ 2 := by
    calc
      3 = Fintype.card (Fin 3) := (Fintype.card_fin 3).symm
      _ ≤ Fintype.card (Equiv.Perm (freePositions C.edges)) := hle
      _ ≤ 2 := hpermCard
  have hfalse : False := by
    omega; done
  exact hfalse

/-- At depth three on eight positions there are exactly two free positions. -/
lemma freePositions_card_qFour (C : CubeTerm F (2 * 4) 3) :
    (freePositions C.edges).card = 2 := by
  have hcard := card_freePositions C.disjoint
  rw [C.length_eq] at hcard
  exact hcard

/-- **Eight-position exclusion.**  No four oriented depth-three cubes on eight
positions can have all six pairwise unpaired moves. -/
theorem not_pairwiseUnpairedBaseMove_qFour
    (C D E G : CubeTerm F (2 * 4) 3)
    (hCD : OrientedPairedBase C D) (hCE : OrientedPairedBase C E)
    (hCG : OrientedPairedBase C G)
    (hmoves : PairwiseUnpairedBaseMove C D E G) : False := by
  exact not_pairwiseUnpairedBaseMove_of_freePositions_card_eq_two
    C D E G hCD hCE hCG (freePositions_card_qFour C) hmoves

/-- **Oriented sharp-residual exclusion at `q = 4`.**  The six global image
inequalities would give six unpaired moves, contradicting the two-free-position
bound. -/
theorem not_sharpResidual_of_orientedPairedBase_qFour
    (C D E G : CubeTerm F (2 * 4) 3)
    (hCD : OrientedPairedBase C D) (hCE : OrientedPairedBase C E)
    (hCG : OrientedPairedBase C G)
    (hres : FourCubeSharpResidual C D E G) : False := by
  have hcommon : cubePairs C.edges C.base = cubePairs D.edges D.base ∧
      cubePairs C.edges C.base = cubePairs E.edges E.base ∧
        cubePairs C.edges C.base = cubePairs G.edges G.base :=
    ⟨cubePairs_eq_of_orientedPairedBase hCD,
      cubePairs_eq_of_orientedPairedBase hCE,
      cubePairs_eq_of_orientedPairedBase hCG⟩
  have hdistinct : PairwiseDistinctPosImage C D E G := hres.2 hcommon
  have hmoves : PairwiseUnpairedBaseMove C D E G :=
    (pairwiseUnpairedBaseMove_iff_pairwiseDistinctPosImage
      C D E G hCD hCE hCG).mpr hdistinct
  exact not_pairwiseUnpairedBaseMove_qFour C D E G hCD hCE hCG hmoves

/-- **Unconditional oriented `q = 4` connectivity.**  Higher detection and
nonzero coefficients leave only middle connectivity, since the alternative is
the excluded oriented sharp residual. -/
theorem middleConnected_orientedFourCube_qFour
    (C D E G : CubeTerm F (2 * 4) 3)
    (hCD : OrientedPairedBase C D) (hCE : OrientedPairedBase C E)
    (hCG : OrientedPairedBase C G)
    (hhigher : ∀ T : Finset (Fin (2 * 4)),
      Detected (eval C + eval D + eval E + eval G) T → 3 < T.card)
    (hC : C.coeff ≠ 0) (hD : D.coeff ≠ 0) (hE : E.coeff ≠ 0)
    (hG : G.coeff ≠ 0) :
    MiddleConnected (eval C + eval D + eval E + eval G) 4 (4 + 1) := by
  rcases middleConnected_or_sharpResidual_of_higherDetected_fourCube
    C D E G hhigher hC hD hE hG with hconn | hres
  · exact hconn
  · exact (not_sharpResidual_of_orientedPairedBase_qFour
      C D E G hCD hCE hCG hres).elim

end Zpd.PaperM2.OrientedFreeMoveResidual
