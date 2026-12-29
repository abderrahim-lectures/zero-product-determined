import Research.Zpd.PaperNullstellensatzM2FourCubeExternalFlipGrid

/-!
# Retained position-image separators for four common-matching cubes

The sharp four-cube residual records inequalities between global position-image
functions. Joint privacy instead needs a retained label whose distinguished
base position is absent from a competitor's position image. This module
identifies the exact extra geometry used to pass from the former to the latter:
when a distinguishing label is paired, its mate must also be retained.

In the paired case, distinct position edges have two endpoint positions, so
retaining both labels of the distinguished edge selects an endpoint absent
from the competing edge. In the unpaired case both position images are
singletons. The resulting separator is coverwise and label-retaining. It does
not assert a detection union, an external-flip decomposition, or cancellation
between different matching classes.
-/

open scoped BigOperators
open Classical

namespace Zpd.PaperM2.FourCubeRetainedImageSeparator

open Zpd.PaperM2.PartitionKernel
open Zpd.PaperM2.CubeFiltration
open Zpd.PaperM2.GlobalCubeSign
open Zpd.PaperM2.TwoCubeConnectivity
open Zpd.PaperM2.LongCubeRecursive
open Zpd.PaperM2.RecursiveJointPrivacy
open Zpd.PaperM2.FourCubeExternalFlipGrid

universe u
variable {F : Type u} [Field F]

/-- If `r` lies on a cube edge, both labels on that edge are retained in `U`.
For an unpaired label the condition is vacuous. Retaining the mate is exactly
what lets a two-point position-image inequality select a private base position. -/
def MateRetained {m t : ℕ} (C : CubeTerm F m t) (r : Fin m)
    (U : Finset (Fin m)) : Prop :=
  ∀ e ∈ C.edges, (r = C.base e.pos ∨ r = C.base e.succ) →
    C.base e.pos ∈ U ∧ C.base e.succ ∈ U

/-- The distinguished base position of a retained label occurs in no support
word of the competing cube. This is the atomic form of joint position privacy. -/
def BasePositionPrivate {m t : ℕ} (C D : CubeTerm F m t)
    (U : Finset (Fin m)) : Prop :=
  ∃ r ∈ U, (C.base.symm r).val ∉ posImage (F := F) D.edges D.base r

/-- A retained position-image discrepancy contains a distinguishing label and
retains its mate whenever it is paired. The sharp residual supplies global
image inequalities; realizing this predicate is the additional coverwise input. -/
def RetainedImageDiscrepancy {m t : ℕ} (C D : CubeTerm F m t)
    (U : Finset (Fin m)) : Prop :=
  ∃ r ∈ U, MateRetained C r U ∧
    posImage (F := F) C.edges C.base r ≠ posImage (F := F) D.edges D.base r

/-- A private base position together with retention of its mate. The main
normal form below identifies this with a retained global image discrepancy. -/
def MateRetainedBasePositionPrivate {m t : ℕ} (C D : CubeTerm F m t)
    (U : Finset (Fin m)) : Prop :=
  ∃ r ∈ U, MateRetained C r U ∧
    (C.base.symm r).val ∉ posImage (F := F) D.edges D.base r

/-- Mate retention for either endpoint of an edge whose two labels are
retained. Any other edge containing that label would contradict disjointness. -/
lemma mateRetained_of_mem_edge_of_endpoints_mem {m t : ℕ}
    (C : CubeTerm F m t) {e : Edge m} (he : e ∈ C.edges) {r : Fin m}
    (hr : r = C.base e.pos ∨ r = C.base e.succ) {U : Finset (Fin m)}
    (hU : C.base e.pos ∈ U ∧ C.base e.succ ∈ U) :
    MateRetained C r U := by
  intro f hf hrf
  by_cases hfe : f = e
  · subst f
    exact hU
  · have hdis := edgeDisjoint_of_disjointEdges_of_mem C.disjoint hf he hfe
    rcases hr with hrpos | hrsucc
    · rcases hrf with hpos | hsucc
      · have hpositions : f.pos = e.pos := C.base.injective (hpos.symm.trans hrpos)
        exact (edgeDisjoint_pos_ne hdis hpositions).elim
      · have hpositions : f.succ = e.pos := C.base.injective (hsucc.symm.trans hrpos)
        exact (edgeDisjoint_succ_ne_pos hdis hpositions).elim
    · rcases hrf with hpos | hsucc
      · have hpositions : f.pos = e.succ := C.base.injective (hpos.symm.trans hrsucc)
        exact (edgeDisjoint_pos_ne_succ hdis hpositions).elim
      · have hpositions : f.succ = e.succ := C.base.injective (hsucc.symm.trans hrsucc)
        exact (edgeDisjoint_succ_ne_succ hdis hpositions).elim

/-- Distinct adjacent position edges have an endpoint of the first absent from
the second. Equality of both endpoint pairs would force the edges to agree. -/
lemma exists_endpoint_val_not_mem_of_edge_ne {m : ℕ} {e f : Edge m} (hne : e ≠ f) :
    e.pos.val ∉ ({f.pos.val, f.succ.val} : Finset ℕ) ∨
      e.succ.val ∉ ({f.pos.val, f.succ.val} : Finset ℕ) := by
  by_contra hno
  push Not at hno
  have hsub : ({e.pos.val, e.succ.val} : Finset ℕ) ⊆
      {f.pos.val, f.succ.val} := by
    intro d hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl
    · exact hno.1
    · exact hno.2
  have heval : e.pos.val ≠ e.succ.val := by
    intro hval
    exact Edge.pos_ne_succ e (Fin.ext hval)
  have hfval : f.pos.val ≠ f.succ.val := by
    intro hval
    exact Edge.pos_ne_succ f (Fin.ext hval)
  have hcard : ({f.pos.val, f.succ.val} : Finset ℕ).card ≤
      ({e.pos.val, e.succ.val} : Finset ℕ).card := by
    rw [Finset.card_pair hfval, Finset.card_pair heval]
  have hsets : ({e.pos.val, e.succ.val} : Finset ℕ) =
      {f.pos.val, f.succ.val} := Finset.eq_of_subset_of_card_le hsub hcard
  exact hne (edge_eq_of_val_pair_eq hsets)

/-- Edge-level private-position constructor retaining the mate of the selected
endpoint. This stronger conclusion is what makes the later normal form an
equivalence rather than only a sufficient condition. -/
lemma mateRetainedBasePositionPrivate_of_edge_ne_of_retained {m t : ℕ}
    (C D : CubeTerm F m t) {e f : Edge m}
    (he : e ∈ C.edges) (hf : f ∈ D.edges)
    (hpair : edgeLabelPair C.base e = edgeLabelPair D.base f)
    (hne : e ≠ f) {U : Finset (Fin m)}
    (hU : C.base e.pos ∈ U ∧ C.base e.succ ∈ U) :
    MateRetainedBasePositionPrivate C D U := by
  have hposD : C.base e.pos = D.base f.pos ∨ C.base e.pos = D.base f.succ := by
    have hmem : C.base e.pos ∈ edgeLabelPair D.base f := by
      rw [← hpair, edgeLabelPair_eq_pair]
      exact Finset.mem_insert_self _ _
    rw [edgeLabelPair_eq_pair] at hmem
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hmem
  have hsuccD : C.base e.succ = D.base f.pos ∨ C.base e.succ = D.base f.succ := by
    have hmem : C.base e.succ ∈ edgeLabelPair D.base f := by
      rw [← hpair, edgeLabelPair_eq_pair]
      exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    rw [edgeLabelPair_eq_pair] at hmem
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hmem
  rcases exists_endpoint_val_not_mem_of_edge_ne hne with hpos | hsucc
  · refine ⟨C.base e.pos, hU.1,
      mateRetained_of_mem_edge_of_endpoints_mem C he (Or.inl rfl) hU, ?_⟩
    rw [Equiv.symm_apply_apply,
      posImage_eq_of_paired D.disjoint D.base hf hposD]
    exact hpos
  · refine ⟨C.base e.succ, hU.2,
      mateRetained_of_mem_edge_of_endpoints_mem C he (Or.inr rfl) hU, ?_⟩
    rw [Equiv.symm_apply_apply,
      posImage_eq_of_paired D.disjoint D.base hf hsuccD]
    exact hsucc

/-- Two distinct position edges carrying the same label pair yield a private
base position as soon as both labels of the distinguished edge are retained.
At least one endpoint of the first edge is absent from the second edge; the
corresponding label supplies the separator. -/
lemma basePositionPrivate_of_edge_ne_of_retained {m t : ℕ}
    (C D : CubeTerm F m t) {e f : Edge m}
    (_he : e ∈ C.edges) (hf : f ∈ D.edges)
    (hpair : edgeLabelPair C.base e = edgeLabelPair D.base f)
    (hne : e ≠ f) {U : Finset (Fin m)}
    (hU : C.base e.pos ∈ U ∧ C.base e.succ ∈ U) :
    BasePositionPrivate C D U := by
  have hposD : C.base e.pos = D.base f.pos ∨ C.base e.pos = D.base f.succ := by
    have hmem : C.base e.pos ∈ edgeLabelPair D.base f := by
      rw [← hpair, edgeLabelPair_eq_pair]
      exact Finset.mem_insert_self _ _
    rw [edgeLabelPair_eq_pair] at hmem
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hmem
  have hsuccD : C.base e.succ = D.base f.pos ∨ C.base e.succ = D.base f.succ := by
    have hmem : C.base e.succ ∈ edgeLabelPair D.base f := by
      rw [← hpair, edgeLabelPair_eq_pair]
      exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    rw [edgeLabelPair_eq_pair] at hmem
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hmem
  have hout : e.pos.val ∉ ({f.pos.val, f.succ.val} : Finset ℕ) ∨
      e.succ.val ∉ ({f.pos.val, f.succ.val} : Finset ℕ) := by
    by_contra hno
    push Not at hno
    have hsub : ({e.pos.val, e.succ.val} : Finset ℕ) ⊆
        {f.pos.val, f.succ.val} := by
      intro d hd
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd with rfl | rfl
      · exact hno.1
      · exact hno.2
    have heval : e.pos.val ≠ e.succ.val := by
      intro hval
      exact Edge.pos_ne_succ e (Fin.ext hval)
    have hfval : f.pos.val ≠ f.succ.val := by
      intro hval
      exact Edge.pos_ne_succ f (Fin.ext hval)
    have hcard : ({f.pos.val, f.succ.val} : Finset ℕ).card ≤
        ({e.pos.val, e.succ.val} : Finset ℕ).card := by
      rw [Finset.card_pair hfval, Finset.card_pair heval]
    have hsets : ({e.pos.val, e.succ.val} : Finset ℕ) =
        {f.pos.val, f.succ.val} := Finset.eq_of_subset_of_card_le hsub hcard
    exact hne (edge_eq_of_val_pair_eq hsets)
  rcases hout with hpos | hsucc
  · refine ⟨C.base e.pos, hU.1, ?_⟩
    rw [Equiv.symm_apply_apply,
      posImage_eq_of_paired D.disjoint D.base hf hposD]
    exact hpos
  · refine ⟨C.base e.succ, hU.2, ?_⟩
    rw [Equiv.symm_apply_apply,
      posImage_eq_of_paired D.disjoint D.base hf hsuccD]
    exact hsucc

/-- Privacy of a base position always implies inequality of the global
position images, because the base word belongs to the distinguished support. -/
lemma image_ne_of_basePositionPrivate_at {m t : ℕ}
    (C D : CubeTerm F m t) {r : Fin m}
    (hprivate : (C.base.symm r).val ∉ posImage (F := F) D.edges D.base r) :
    posImage (F := F) C.edges C.base r ≠ posImage (F := F) D.edges D.base r := by
  intro himg
  have hmem := base_mem_posImage C r
  rw [himg] at hmem
  exact hprivate hmem

/-- **Retained-image separator.** A distinguishing label whose mate is retained
produces a private base position, possibly at the mate rather than at the
original label. Equal label matchings make the paired/unpaired case split on
the two cubes agree. -/
theorem basePositionPrivate_of_image_ne_of_mateRetained {m t : ℕ}
    (C D : CubeTerm F m t)
    (hP : cubePairs C.edges C.base = cubePairs D.edges D.base)
    {U : Finset (Fin m)} {r : Fin m} (hrU : r ∈ U)
    (hmate : MateRetained C r U)
    (hne : posImage (F := F) C.edges C.base r ≠
      posImage (F := F) D.edges D.base r) :
    BasePositionPrivate C D U := by
  by_cases hp : PairedAt C.edges C.base r
  · obtain ⟨e, he, hr⟩ := hp
    have hmem : edgeLabelPair C.base e ∈ cubePairs D.edges D.base := by
      rw [← hP]
      exact mem_cubePairs.mpr ⟨e, he, rfl⟩
    obtain ⟨f, hf, hpair⟩ := mem_cubePairs.mp hmem
    have hrD : r = D.base f.pos ∨ r = D.base f.succ := by
      have hrmem : r ∈ edgeLabelPair D.base f := by
        rw [← hpair, edgeLabelPair_eq_pair]
        rcases hr with rfl | rfl
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      rw [edgeLabelPair_eq_pair] at hrmem
      simpa only [Finset.mem_insert, Finset.mem_singleton] using hrmem
    have hef : e ≠ f := by
      intro heq
      subst f
      apply hne
      rw [posImage_eq_of_paired C.disjoint C.base he hr,
        posImage_eq_of_paired D.disjoint D.base hf hrD]
    exact basePositionPrivate_of_edge_ne_of_retained C D he hf hpair hef
      (hmate e he hr)
  · have hfreeC : ∀ e ∈ C.edges, r ≠ C.base e.pos ∧ r ≠ C.base e.succ := by
      intro e he
      constructor
      · intro hval
        exact hp ⟨e, he, Or.inl hval⟩
      · intro hval
        exact hp ⟨e, he, Or.inr hval⟩
    have hfreeD := free_right_of_cubePairs_eq hP hfreeC
    refine ⟨r, hrU, ?_⟩
    rw [posImage_eq_of_unpaired D.disjoint D.base hfreeD]
    simp only [Finset.mem_singleton]
    intro hval
    apply hne
    rw [posImage_eq_of_unpaired C.disjoint C.base hfreeC,
      posImage_eq_of_unpaired D.disjoint D.base hfreeD]
    exact congrArg (fun x : ℕ => ({x} : Finset ℕ)) hval

/-- Strong retained-image separator: the private witness is again equipped
with mate retention. In the paired case it is selected on the same position
edge as the original distinguishing label. -/
theorem mateRetainedBasePositionPrivate_of_image_ne_of_mateRetained {m t : ℕ}
    (C D : CubeTerm F m t)
    (hP : cubePairs C.edges C.base = cubePairs D.edges D.base)
    {U : Finset (Fin m)} {r : Fin m} (hrU : r ∈ U)
    (hmate : MateRetained C r U)
    (hne : posImage (F := F) C.edges C.base r ≠
      posImage (F := F) D.edges D.base r) :
    MateRetainedBasePositionPrivate C D U := by
  by_cases hp : PairedAt C.edges C.base r
  · obtain ⟨e, he, hr⟩ := hp
    have hmem : edgeLabelPair C.base e ∈ cubePairs D.edges D.base := by
      rw [← hP]
      exact mem_cubePairs.mpr ⟨e, he, rfl⟩
    obtain ⟨f, hf, hpair⟩ := mem_cubePairs.mp hmem
    have hrD : r = D.base f.pos ∨ r = D.base f.succ := by
      have hrmem : r ∈ edgeLabelPair D.base f := by
        rw [← hpair, edgeLabelPair_eq_pair]
        rcases hr with rfl | rfl
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      rw [edgeLabelPair_eq_pair] at hrmem
      simpa only [Finset.mem_insert, Finset.mem_singleton] using hrmem
    have hef : e ≠ f := by
      intro heq
      subst f
      apply hne
      rw [posImage_eq_of_paired C.disjoint C.base he hr,
        posImage_eq_of_paired D.disjoint D.base hf hrD]
    exact mateRetainedBasePositionPrivate_of_edge_ne_of_retained C D he hf hpair hef
      (hmate e he hr)
  · have hfreeC : ∀ e ∈ C.edges, r ≠ C.base e.pos ∧ r ≠ C.base e.succ := by
      intro e he
      constructor
      · intro hval
        exact hp ⟨e, he, Or.inl hval⟩
      · intro hval
        exact hp ⟨e, he, Or.inr hval⟩
    have hfreeD := free_right_of_cubePairs_eq hP hfreeC
    refine ⟨r, hrU, hmate, ?_⟩
    rw [posImage_eq_of_unpaired D.disjoint D.base hfreeD]
    simp only [Finset.mem_singleton]
    intro hval
    apply hne
    rw [posImage_eq_of_unpaired C.disjoint C.base hfreeC,
      posImage_eq_of_unpaired D.disjoint D.base hfreeD]
    exact congrArg (fun x : ℕ => ({x} : Finset ℕ)) hval

/-- The existential packaged form of the retained-image separator. -/
theorem basePositionPrivate_of_retainedImageDiscrepancy {m t : ℕ}
    (C D : CubeTerm F m t)
    (hP : cubePairs C.edges C.base = cubePairs D.edges D.base)
    {U : Finset (Fin m)} (hsep : RetainedImageDiscrepancy C D U) :
    BasePositionPrivate C D U := by
  obtain ⟨r, hrU, hmate, hne⟩ := hsep
  exact basePositionPrivate_of_image_ne_of_mateRetained C D hP hrU hmate hne

/-- **Exact retained-image normal form.** Under a common label matching, a
retained global position-image discrepancy with mate retention is equivalent
to a retained private base position with mate retention. The forward private
witness may be the mate of the original distinguishing label. -/
theorem retainedImageDiscrepancy_iff_mateRetainedBasePositionPrivate {m t : ℕ}
    (C D : CubeTerm F m t)
    (hP : cubePairs C.edges C.base = cubePairs D.edges D.base)
    (U : Finset (Fin m)) :
    RetainedImageDiscrepancy C D U ↔ MateRetainedBasePositionPrivate C D U := by
  constructor
  · rintro ⟨r, hrU, hmate, hne⟩
    exact mateRetainedBasePositionPrivate_of_image_ne_of_mateRetained
      C D hP hrU hmate hne
  · rintro ⟨r, hrU, hmate, hprivate⟩
    exact ⟨r, hrU, hmate, image_ne_of_basePositionPrivate_at C D hprivate⟩

/-- Two retained-image discrepancies instantiate the external-grid separator
interface. No flip geometry is used in this conversion. -/
theorem gridSeparated_of_retainedImageDiscrepancy {q : ℕ}
    (C E G : CubeTerm F (2 * q) 3)
    (hCE : cubePairs C.edges C.base = cubePairs E.edges E.base)
    (hCG : cubePairs C.edges C.base = cubePairs G.edges G.base)
    {U : Finset (Fin (2 * q))}
    (hE : RetainedImageDiscrepancy C E U)
    (hG : RetainedImageDiscrepancy C G U) :
    GridSeparated C E G U := by
  intro X hX
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hX
  rcases hX with rfl | rfl
  · exact basePositionPrivate_of_retainedImageDiscrepancy C X hCE hE
  · exact basePositionPrivate_of_retainedImageDiscrepancy C X hCG hG

/-- Retained-image discrepancies against every competitor give joint privacy
of the distinguished base word on the same cover. -/
theorem jointPositionPrivate_of_retainedImageDiscrepancies {m t : ℕ}
    (C : CubeTerm F m t) (Cs : List (CubeTerm F m t))
    (hmatch : ∀ D ∈ Cs, cubePairs C.edges C.base = cubePairs D.edges D.base)
    {U : Finset (Fin m)}
    (hsep : ∀ D ∈ Cs, RetainedImageDiscrepancy C D U) :
    JointPositionPrivate Cs U C.base := by
  apply jointPositionPrivate_of_posImage_incompatible U.toList
  · intro r hr
    exact Finset.mem_toList.mp hr
  · intro D hD
    obtain ⟨r, hrU, hprivate⟩ :=
      basePositionPrivate_of_retainedImageDiscrepancy C D (hmatch D hD) (hsep D hD)
    exact ⟨r, Finset.mem_toList.mpr hrU, hprivate⟩

/-- **Detection from retained-image discrepancies.** On a common-matching
cover, the distinguished nonzero base block survives every competitor. The
hypotheses concern only this cover and do not enlarge detected sets by a union
rule. -/
theorem detected_eval_add_evalList_of_retainedImageDiscrepancies {m t : ℕ}
    (C : CubeTerm F m t) (Cs : List (CubeTerm F m t))
    (P : Finset (Finset (Fin m)))
    (hmatch : ∀ D ∈ C :: Cs, cubePairs D.edges D.base = P)
    (hC : C.coeff ≠ 0) {U : Finset (Fin m)} (hUP : PairCover P U)
    (hsep : ∀ D ∈ Cs, RetainedImageDiscrepancy C D U) :
    Detected (eval C + evalList Cs) U := by
  have hCP : cubePairs C.edges C.base = P := hmatch C List.mem_cons_self
  have hCcover : EdgeCover C.edges C.base U := by
    apply Zpd.PaperM2.TwoCubeCancellation.edgeCover_of_pairCover_cubePairs
    rw [hCP]
    exact hUP
  have hCbase : cubeVec (F := F) C.edges C.base C.base ≠ 0 := by
    rw [cubeVec_base C.edges C.disjoint C.base]
    exact one_ne_zero
  have htailmatch : ∀ D ∈ Cs, cubePairs C.edges C.base = cubePairs D.edges D.base := by
    intro D hD
    have hDP := hmatch D (List.mem_cons_of_mem C hD)
    exact hCP.trans hDP.symm
  have hprivate : JointPositionPrivate Cs U C.base :=
    jointPositionPrivate_of_retainedImageDiscrepancies C Cs htailmatch hsep
  exact Zpd.PaperM2.JointPositionCancellation.detected_eval_add_evalList_of_jointPrivate
    C Cs hC hCcover hCbase hprivate

/-- Four-cube form of detection by retained-image discrepancies. -/
theorem detected_fourCube_of_retainedImageDiscrepancies {q : ℕ}
    (C D E G : CubeTerm F (2 * q) 3) (P : Finset (Finset (Fin (2 * q))))
    (hCP : cubePairs C.edges C.base = P)
    (hDP : cubePairs D.edges D.base = P)
    (hEP : cubePairs E.edges E.base = P)
    (hGP : cubePairs G.edges G.base = P)
    (hC : C.coeff ≠ 0) {U : Finset (Fin (2 * q))} (hUP : PairCover P U)
    (hD : RetainedImageDiscrepancy C D U)
    (hE : RetainedImageDiscrepancy C E U)
    (hG : RetainedImageDiscrepancy C G U) :
    Detected (eval C + eval D + eval E + eval G) U := by
  have hmatch : ∀ X ∈ [C, D, E, G], cubePairs X.edges X.base = P := by
    intro X hX
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hX
    rcases hX with rfl | rfl | rfl | rfl
    · exact hCP
    · exact hDP
    · exact hEP
    · exact hGP
  have hsep : ∀ X ∈ [D, E, G], RetainedImageDiscrepancy C X U := by
    intro X hX
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hX
    rcases hX with rfl | rfl | rfl
    · exact hD
    · exact hE
    · exact hG
  have hdet := detected_eval_add_evalList_of_retainedImageDiscrepancies
    C [D, E, G] P hmatch hC hUP hsep
  have hsum : eval C + evalList [D, E, G] = eval C + eval D + eval E + eval G := by
    simp only [evalList_cons, evalList_nil, add_zero]
    abel
  rwa [hsum] at hdet

/-- **Middle connectivity from coverwise retained-image discrepancies.** The
same distinguished base word works on every middle cover carrying the fixed
forcing label. This is an explicit sufficient separator condition, not a claim
that every sharp residual realizes it. -/
theorem middleConnected_eval_add_evalList_of_retainedImageDiscrepancies {q t : ℕ}
    (C : CubeTerm F (2 * q) t) (Cs : List (CubeTerm F (2 * q) t))
    (P : Finset (Finset (Fin (2 * q)))) (a : Fin (2 * q))
    (hmatch : ∀ D ∈ C :: Cs, cubePairs D.edges D.base = P)
    (hcoeff : ∀ D ∈ C :: Cs, D.coeff ≠ 0)
    (hsep : ∀ U : Finset (Fin (2 * q)), U.card = q → PairCover P U → a ∈ U →
      ∀ D ∈ Cs, RetainedImageDiscrepancy C D U) :
    MiddleConnected (eval C + evalList Cs) q (q + 1) := by
  apply middleConnected_eval_add_evalList_of_recursivePositionTerms C Cs P a hmatch hcoeff
  intro U hUcard hUP haU
  have hCbase : cubeVec (F := F) C.edges C.base C.base ≠ 0 := by
    rw [cubeVec_base C.edges C.disjoint C.base]
    exact one_ne_zero
  refine ⟨C.base, U.toList, hCbase, ?_, ?_⟩
  · intro r hr
    exact Finset.mem_toList.mp hr
  · apply recursivePositionTerms_eq_nil_of_incompatible
    intro D hD
    have hCP : cubePairs C.edges C.base = P := hmatch C List.mem_cons_self
    have hDP : cubePairs D.edges D.base = P := hmatch D (List.mem_cons_of_mem C hD)
    have hCD : cubePairs C.edges C.base = cubePairs D.edges D.base := hCP.trans hDP.symm
    obtain ⟨r, hrU, hprivate⟩ := basePositionPrivate_of_retainedImageDiscrepancy
      C D hCD (hsep U hUcard hUP haU D hD)
    exact ⟨r, Finset.mem_toList.mpr hrU, hprivate⟩

/-- Four-cube middle connectivity with all three retained-image separators
available on each relevant cover. -/
theorem middleConnected_fourCube_of_retainedImageDiscrepancies {q : ℕ}
    (C D E G : CubeTerm F (2 * q) 3) (P : Finset (Finset (Fin (2 * q))))
    (a : Fin (2 * q))
    (hCP : cubePairs C.edges C.base = P)
    (hDP : cubePairs D.edges D.base = P)
    (hEP : cubePairs E.edges E.base = P)
    (hGP : cubePairs G.edges G.base = P)
    (hC : C.coeff ≠ 0) (hD : D.coeff ≠ 0) (hE : E.coeff ≠ 0) (hG : G.coeff ≠ 0)
    (hsep : ∀ U : Finset (Fin (2 * q)), U.card = q → PairCover P U → a ∈ U →
      RetainedImageDiscrepancy C D U ∧ RetainedImageDiscrepancy C E U ∧
        RetainedImageDiscrepancy C G U) :
    MiddleConnected (eval C + eval D + eval E + eval G) q (q + 1) := by
  have hmatch : ∀ X ∈ [C, D, E, G], cubePairs X.edges X.base = P := by
    intro X hX
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hX
    rcases hX with rfl | rfl | rfl | rfl
    · exact hCP
    · exact hDP
    · exact hEP
    · exact hGP
  have hcoeff : ∀ X ∈ [C, D, E, G], X.coeff ≠ 0 := by
    intro X hX
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hX
    rcases hX with rfl | rfl | rfl | rfl
    · exact hC
    · exact hD
    · exact hE
    · exact hG
  have hlistsep : ∀ U : Finset (Fin (2 * q)), U.card = q → PairCover P U → a ∈ U →
      ∀ X ∈ [D, E, G], RetainedImageDiscrepancy C X U := by
    intro U hUcard hUP haU X hX
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hX
    rcases hX with rfl | rfl | rfl
    · exact (hsep U hUcard hUP haU).1
    · exact (hsep U hUcard hUP haU).2.1
    · exact (hsep U hUcard hUP haU).2.2
  have hconn := middleConnected_eval_add_evalList_of_retainedImageDiscrepancies
    C [D, E, G] P a hmatch hcoeff hlistsep
  have hsum : eval C + evalList [D, E, G] = eval C + eval D + eval E + eval G := by
    simp only [evalList_cons, evalList_nil, add_zero]
    abel
  rwa [hsum] at hconn

/-- External-grid connectivity with its two cross-geometry separators realized
by retained position-image discrepancies. The opposite flipped mates and the
moved pair remain exactly those of the canonical grid. -/
theorem middleConnected_externalFlipGrid_of_retainedImageDiscrepancies {q : ℕ}
    (C D E G : CubeTerm F (2 * q) 3) {P : Finset (Finset (Fin (2 * q)))}
    {e : Edge (2 * q)} (hgrid : ExternalFlipGrid C D E G P e)
    (hC : C.coeff ≠ 0) (hE : E.coeff ≠ 0)
    (hsep : ∀ U : Finset (Fin (2 * q)),
      PairCover (insert (movedPair C e) P) U →
      RetainedImageDiscrepancy C E U ∧ RetainedImageDiscrepancy C G U) :
    MiddleConnected (eval C + eval D + eval E + eval G) q (q + 1) := by
  apply middleConnected_externalFlipGrid C D E G hgrid hC hE
  intro U hU
  have hCE : cubePairs C.edges C.base = cubePairs E.edges E.base :=
    hgrid.1.1.trans hgrid.1.2.2.1.symm
  have hCG : cubePairs C.edges C.base = cubePairs G.edges G.base :=
    hgrid.1.1.trans hgrid.1.2.2.2.symm
  exact gridSeparated_of_retainedImageDiscrepancy C E G hCE hCG
    (hsep U hU).1 (hsep U hU).2

/-- Retaining both endpoints of one cube edge gives `MateRetained` for its
first label. Disjointness prevents any other cube edge from containing that
label. -/
lemma mateRetained_of_edge_endpoints_mem {m t : ℕ}
    (C : CubeTerm F m t) {e : Edge m} (he : e ∈ C.edges)
    {U : Finset (Fin m)} (hU : C.base e.pos ∈ U ∧ C.base e.succ ∈ U) :
    MateRetained C (C.base e.pos) U := by
  intro f hf hrf
  by_cases hfe : f = e
  · subst f
    exact hU
  · have hdis := edgeDisjoint_of_disjointEdges_of_mem C.disjoint hf he hfe
    rcases hrf with hpos | hsucc
    · have hpositions : f.pos = e.pos := (C.base.injective hpos).symm
      exact (edgeDisjoint_pos_ne hdis hpositions).elim
    · have hpositions : f.succ = e.pos := (C.base.injective hsucc).symm
      exact (edgeDisjoint_succ_ne_pos hdis hpositions).elim

/-- The second endpoint form of `mateRetained_of_edge_endpoints_mem`. -/
lemma mateRetained_succ_of_edge_endpoints_mem {m t : ℕ}
    (C : CubeTerm F m t) {e : Edge m} (he : e ∈ C.edges)
    {U : Finset (Fin m)} (hU : C.base e.pos ∈ U ∧ C.base e.succ ∈ U) :
    MateRetained C (C.base e.succ) U := by
  intro f hf hrf
  by_cases hfe : f = e
  · subst f
    exact hU
  · have hdis := edgeDisjoint_of_disjointEdges_of_mem C.disjoint hf he hfe
    rcases hrf with hpos | hsucc
    · have hpositions : f.pos = e.succ := (C.base.injective hpos).symm
      exact (edgeDisjoint_pos_ne_succ hdis hpositions).elim
    · have hpositions : f.succ = e.succ := (C.base.injective hsucc).symm
      exact (edgeDisjoint_succ_ne_succ hdis hpositions).elim

/-- Base-position privacy together with mate retention constructs a retained
image discrepancy. This is the converse packaging step used by concrete
models with an already computed private position. -/
lemma retainedImageDiscrepancy_of_mateRetained_of_private {m t : ℕ}
    (C D : CubeTerm F m t) {U : Finset (Fin m)} {r : Fin m}
    (hrU : r ∈ U) (hmate : MateRetained C r U)
    (hprivate : (C.base.symm r).val ∉ posImage (F := F) D.edges D.base r) :
    RetainedImageDiscrepancy C D U := by
  exact ⟨r, hrU, hmate, image_ne_of_basePositionPrivate_at C D hprivate⟩

/-- Edge-level constructor for a retained image discrepancy. The two edges
carry the same labels but are unequal, and both labels of the distinguished
edge are retained. -/
lemma retainedImageDiscrepancy_of_edge_ne_of_retained {m t : ℕ}
    (C D : CubeTerm F m t) {e f : Edge m}
    (he : e ∈ C.edges) (hf : f ∈ D.edges)
    (hpair : edgeLabelPair C.base e = edgeLabelPair D.base f)
    (hne : e ≠ f) {U : Finset (Fin m)}
    (hU : C.base e.pos ∈ U ∧ C.base e.succ ∈ U) :
    RetainedImageDiscrepancy C D U := by
  have hposD : C.base e.pos = D.base f.pos ∨ C.base e.pos = D.base f.succ := by
    have hmem : C.base e.pos ∈ edgeLabelPair D.base f := by
      rw [← hpair, edgeLabelPair_eq_pair]
      exact Finset.mem_insert_self _ _
    rw [edgeLabelPair_eq_pair] at hmem
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hmem
  refine ⟨C.base e.pos, hU.1, mateRetained_of_edge_endpoints_mem C he hU, ?_⟩
  rw [posImage_eq_of_paired C.disjoint C.base he (Or.inl rfl),
    posImage_eq_of_paired D.disjoint D.base hf hposD]
  intro hsets
  exact hne (edge_eq_of_val_pair_eq hsets)

section MixedGridNonvacuity

open Zpd.PaperM2.FourCubeMixedGridObstruction

/-- In the canonical mixed grid, retaining `0` and `1` gives a retained image
discrepancy between the first cube and either second paired geometry. The
distinguishing pair lies on position edge `mixedEdge3` in the first cube and on
`mixedEdge1` in the second. -/
lemma mixed_retainedImageDiscrepancy_B {U : Finset (Fin 8)}
    (h0 : (0 : Fin 8) ∈ U) (h1 : (1 : Fin 8) ∈ U) :
    RetainedImageDiscrepancy mixedC mixedD U := by
  have he3 : mixedEdge3 ∈ mixedC.edges := by
    exact List.mem_cons_of_mem mixedEdge0
      (List.mem_cons_of_mem mixedEdge1 List.mem_cons_self)
  have he1 : mixedEdge1 ∈ mixedD.edges := by
    exact List.mem_cons_of_mem mixedEdge0 List.mem_cons_self
  have hpair : edgeLabelPair mixedC.base mixedEdge3 =
      edgeLabelPair mixedD.base mixedEdge1 := by
    exact of_decide_eq_true rfl
  have hne : mixedEdge3 ≠ mixedEdge1 := by
    exact of_decide_eq_false rfl
  have hendpoints : mixedC.base mixedEdge3.pos ∈ U ∧
      mixedC.base mixedEdge3.succ ∈ U := by
    constructor
    · change (1 : Fin 8) ∈ U
      exact h1
    · change (0 : Fin 8) ∈ U
      exact h0
  exact retainedImageDiscrepancy_of_edge_ne_of_retained mixedC mixedD
    he3 he1 hpair hne hendpoints

/-- The same retained pair separates the first cube from the flipped second
paired geometry. -/
lemma mixed_retainedImageDiscrepancy_BFlip {U : Finset (Fin 8)}
    (h0 : (0 : Fin 8) ∈ U) (h1 : (1 : Fin 8) ∈ U) :
    RetainedImageDiscrepancy mixedC mixedG U := by
  have hmate : MateRetained mixedC 0 U := by
    have he3 : mixedEdge3 ∈ mixedC.edges := by
      exact List.mem_cons_of_mem mixedEdge0
        (List.mem_cons_of_mem mixedEdge1 List.mem_cons_self)
    apply mateRetained_succ_of_edge_endpoints_mem mixedC he3
    constructor
    · change (1 : Fin 8) ∈ U
      exact h1
    · change (0 : Fin 8) ∈ U
      exact h0
  exact retainedImageDiscrepancy_of_mateRetained_of_private mixedC mixedG h0 hmate
    (baseA_not_mem_posImage_baseBFlip (Or.inl rfl))

/-- Retaining the moved free label `6` separates the first cube from its
external flip. Its mate condition is vacuous because `6` is unpaired. -/
lemma mixed_retainedImageDiscrepancy_AFlip {U : Finset (Fin 8)}
    (h6 : (6 : Fin 8) ∈ U) : RetainedImageDiscrepancy mixedC mixedE U := by
  have hmate : MateRetained mixedC 6 U := by
    intro e he hr
    have hfree := mixedBaseA_free (r := 6) (Or.inl rfl) e he
    rcases hr with hpos | hsucc
    · exact (hfree.1 hpos).elim
    · exact (hfree.2 hsucc).elim
  exact retainedImageDiscrepancy_of_mateRetained_of_private mixedC mixedE h6 hmate
    (baseA_not_mem_posImage_baseAFlip (Or.inl rfl))

/-- **Concrete nonvacuity.** On a cover of the original mixed matching that
retains `0`, `1`, and the moved label `6`, all three competitors have retained
image discrepancies, so the new general detection theorem detects the actual
sharp-residual sum. -/
theorem detected_mixedSum_of_pairCover_of_zero_one_six_mem {U : Finset (Fin 8)}
    (hUP : PairCover mixedCubePairs U)
    (h0 : (0 : Fin 8) ∈ U) (h1 : (1 : Fin 8) ∈ U) (h6 : (6 : Fin 8) ∈ U) :
    Detected mixedSum U := by
  have hdet := detected_fourCube_of_retainedImageDiscrepancies
    (F := ZMod 2) (q := 4) (U := U) mixedC mixedD mixedE mixedG mixedCubePairs
    cubePairs_mixedBaseA cubePairs_mixedBaseB cubePairs_mixedBaseAFlip
    cubePairs_mixedBaseBFlip one_ne_zero hUP
    (mixed_retainedImageDiscrepancy_B h0 h1)
    (mixed_retainedImageDiscrepancy_AFlip h6)
    (mixed_retainedImageDiscrepancy_BFlip h0 h1)
  rwa [← mixedSum_eq_four] at hdet

end MixedGridNonvacuity

end Zpd.PaperM2.FourCubeRetainedImageSeparator
