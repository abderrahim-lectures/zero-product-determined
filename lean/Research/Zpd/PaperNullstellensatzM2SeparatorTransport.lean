import Research.Zpd.PaperNullstellensatzM2UniformTarget

/-!
# Relabelling transport for the uniform-target separator

A permutation `ρ` acts on a word by left composition, hence by relabelling its
values while keeping all positions fixed.  This module proves the general
invariance facts for staircase blocks, isolation, run data and signed cubes.
No finite separator computation is assumed here.
-/

open scoped BigOperators
open Classical

namespace Zpd.PaperM2.SeparatorTransport

open Zpd.PaperM2.PartitionKernel
open Zpd.PaperM2.CubeFiltration
open Zpd.PaperM2.CubeFiltrationKernel

variable {m q : ℕ} {F : Type*} [Field F]

/-- Membership transport for the image of a label set under an equivalence. -/
lemma mem_image_relabel (ρ : Equiv.Perm (Fin m)) (T : Finset (Fin m)) (x : Fin m) :
    ρ x ∈ T.image ρ ↔ x ∈ T := by
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨y, hy, heq⟩
    have hxy : x = y := ρ.injective heq.symm
    rwa [hxy]
  · intro hx
    exact ⟨x, hx, rfl⟩

/-- Relabelling preserves the recursive run-cover cost. -/
lemma runCoverCost_map (ρ : Equiv.Perm (Fin m)) (T : Finset (Fin m)) :
    ∀ (l : List (Fin m)) (k : ℕ),
      runCoverCost (T.image ρ) (l.map ρ) k = runCoverCost T l k := by
  intro l
  induction l with
  | nil =>
      intro k
      rfl
  | cons x xs ih =>
      intro k
      by_cases hx : x ∈ T
      · have hρx : ρ x ∈ T.image ρ := (mem_image_relabel ρ T x).mpr hx
        rw [List.map_cons, runCoverCost, runCoverCost, if_pos hx, if_pos hρx, ih 0]
      · have hρx : ρ x ∉ T.image ρ := fun h => hx ((mem_image_relabel ρ T x).mp h)
        rw [List.map_cons, runCoverCost, runCoverCost, if_neg hx, if_neg hρx, ih (k + 1)]

/-- Left relabelling maps the word list by the same permutation. -/
lemma ofFn_relabel (ρ σ : Equiv.Perm (Fin m)) :
    List.ofFn (ρ * σ) = (List.ofFn σ).map ρ := by
  change List.ofFn (fun i => ρ (σ i)) = (List.ofFn σ).map ρ
  exact List.ofFn_comp' σ ρ

/-- Run-cover cost is invariant under simultaneous word and label relabelling. -/
theorem runCoverBound_relabel (ρ σ : Equiv.Perm (Fin m)) (T : Finset (Fin m)) :
    runCoverBound (ρ * σ) (T.image ρ) = runCoverBound σ T := by
  unfold runCoverBound
  rw [ofFn_relabel]
  exact runCoverCost_map ρ T (List.ofFn σ) 0

/-- The parity identity transfers odd-gap count without unfolding gap vectors. -/
theorem oddGapCount_relabel (ρ σ : Equiv.Perm (Fin m)) (T : Finset (Fin m)) :
    oddGapCount (T.image ρ) (ρ * σ) = oddGapCount T σ := by
  have h₁ := Zpd.PaperM2.RunGap.two_mul_runCoverBound_add_oddGapCount σ T
  have h₂ := Zpd.PaperM2.RunGap.two_mul_runCoverBound_add_oddGapCount
    (ρ * σ) (T.image ρ)
  rw [runCoverBound_relabel, Finset.card_image_of_injective _ ρ.injective] at h₂
  have hfinal : oddGapCount (T.image ρ) (ρ * σ) = oddGapCount T σ := by omega
  exact hfinal

/-- Images under an equivalence commute with complements. -/
lemma image_compl_relabel (ρ : Equiv.Perm (Fin m)) (T : Finset (Fin m)) :
    (Tᶜ).image ρ = (T.image ρ)ᶜ := by
  ext x
  simp only [Finset.mem_compl]
  constructor
  · intro hx hxi
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    have hyT : y ∈ T := (mem_image_relabel ρ T y).mp hxi
    exact (Finset.mem_compl.mp hy) hyT
  · intro hx
    refine Finset.mem_image.mpr ⟨ρ.symm x, Finset.mem_compl.mpr ?_, ρ.apply_symm_apply x⟩
    intro hmem
    apply hx
    exact Finset.mem_image.mpr ⟨ρ.symm x, hmem, ρ.apply_symm_apply x⟩

/-- Inverse positions transform exactly under left relabelling. -/
lemma relabel_symm_apply (ρ σ : Equiv.Perm (Fin m)) (x : Fin m) :
    (ρ * σ).symm (ρ x) = σ.symm x := by
  apply (ρ * σ).injective
  rw [(ρ * σ).apply_symm_apply]
  simp only [Equiv.Perm.mul_apply, Equiv.apply_symm_apply]

/-- The cardinality defining `before` is relabelling invariant. -/
lemma before_relabel (ρ σ : Equiv.Perm (Fin m)) (T : Finset (Fin m)) (x : Fin m) :
    before (T.image ρ) (ρ * σ) (ρ x) = before T σ x := by
  unfold before
  have hfilter :
      (T.image ρ).filter (fun u => ((ρ * σ).symm u).val < ((ρ * σ).symm (ρ x)).val) =
        (T.filter (fun u => (σ.symm u).val < (σ.symm x).val)).image ρ := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨z, hz, rfl⟩, hlt⟩
      refine ⟨z, ⟨hz, ?_⟩, rfl⟩
      simpa only [relabel_symm_apply] using hlt
    · rintro ⟨z, ⟨hz, hlt⟩, rfl⟩
      refine ⟨⟨z, hz, rfl⟩, ?_⟩
      simpa only [relabel_symm_apply] using hlt
  rw [hfilter, Finset.card_image_of_injective _ ρ.injective]

/-- Staircase-block equivalence is invariant under left relabelling. -/
theorem sameBlock_relabel (ρ : Equiv.Perm (Fin m)) {σ τ : Equiv.Perm (Fin m)}
    {T : Finset (Fin m)} (h : SameBlock T σ τ) :
    SameBlock (T.image ρ) (ρ * σ) (ρ * τ) := by
  constructor
  · intro x hx y hy
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
    simpa only [relabel_symm_apply] using h.1 u hu v hv
  · intro x hx
    have hx0 : ρ.symm x ∉ T := by
      intro hmem
      apply hx
      exact Finset.mem_image.mpr ⟨ρ.symm x, hmem, ρ.apply_symm_apply x⟩
    calc
      before (T.image ρ) (ρ * σ) x =
          before (T.image ρ) (ρ * σ) (ρ (ρ.symm x)) := by rw [ρ.apply_symm_apply]
      _ = before T σ (ρ.symm x) := before_relabel ρ σ T (ρ.symm x)
      _ = before T τ (ρ.symm x) := h.2 (ρ.symm x) hx0
      _ = before (T.image ρ) (ρ * τ) (ρ (ρ.symm x)) :=
        (before_relabel ρ τ T (ρ.symm x)).symm
      _ = before (T.image ρ) (ρ * τ) x := by rw [ρ.apply_symm_apply]

/-- Left multiplication by an inverse cancels the relabelling action. -/
lemma symm_mul_relabel (ρ σ : Equiv.Perm (Fin m)) : ρ.symm * (ρ * σ) = σ := by
  apply Equiv.ext
  intro x
  simp only [Equiv.Perm.mul_apply, Equiv.symm_apply_apply]

/-- Double image of a label set by an equivalence and its inverse is trivial. -/
lemma image_image_symm (ρ : Equiv.Perm (Fin m)) (T : Finset (Fin m)) :
    (T.image ρ).image ρ.symm = T := by
  ext x
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨y, ⟨z, hz, rfl⟩, heq⟩
    have hx : x = z := by
      calc
        x = ρ.symm (ρ z) := heq.symm
        _ = z := ρ.symm_apply_apply z
    rwa [hx]
  · intro hx
    exact ⟨ρ x, ⟨x, hx, rfl⟩, ρ.symm_apply_apply x⟩

/-- The forward relabelling formulation of block equivalence is reversible. -/
theorem sameBlock_relabel_iff (ρ : Equiv.Perm (Fin m)) (σ τ : Equiv.Perm (Fin m))
    (T : Finset (Fin m)) :
    SameBlock (T.image ρ) (ρ * σ) (ρ * τ) ↔ SameBlock T σ τ := by
  constructor
  · intro h
    have hi := sameBlock_relabel ρ.symm h
    rw [image_image_symm, symm_mul_relabel, symm_mul_relabel] at hi
    exact hi
  · intro h
    exact sameBlock_relabel ρ h

/-- Isolation of a word by a staircase partition is relabelling invariant. -/
theorem isolates_relabel (ρ : Equiv.Perm (Fin m)) {σ : Equiv.Perm (Fin m)}
    {U : Finset (Fin m)} (h : Isolates U σ) :
    Isolates (U.image ρ) (ρ * σ) := by
  intro τ hτ
  have hτform : ρ * (ρ.symm * τ) = τ := by
    apply Equiv.ext
    intro x
    simp only [Equiv.Perm.mul_apply, Equiv.apply_symm_apply]
  rw [← hτform] at hτ
  have hblock : SameBlock U σ (ρ.symm * τ) :=
    (sameBlock_relabel_iff ρ σ (ρ.symm * τ) U).mp hτ
  have heq : ρ.symm * τ = σ := h (ρ.symm * τ) hblock
  calc
    τ = ρ * (ρ.symm * τ) := hτform.symm
    _ = ρ * σ := by rw [heq]

/-- Signed cube vectors transport exactly under left relabelling. -/
theorem cubeVec_relabel (ρ : Equiv.Perm (Fin m)) (l : List (Edge m))
    (w σ : Equiv.Perm (Fin m)) :
    cubeVec (F := F) l (ρ * w) (ρ * σ) = cubeVec (F := F) l w σ := by
  induction l generalizing w σ with
  | nil =>
      simp only [cubeVec_nil]
      by_cases h : σ = w
      · rw [if_pos h, if_pos (congrArg (fun v => ρ * v) h)]
      · have hne : ρ * σ ≠ ρ * w := by
          intro heq
          apply h
          exact mul_left_cancel heq
        rw [if_neg h, if_neg hne]
  | cons e rest ih =>
      rw [cubeVec_cons, cubeVec_cons, ih, mul_assoc, ih]

/-- Standard top cubes transport exactly under left relabelling. -/
theorem topCube_relabel (ρ w σ : Equiv.Perm (Fin (2 * q))) :
    topCube (F := F) (ρ * w) (ρ * σ) = topCube (F := F) w σ := by
  exact cubeVec_relabel ρ (topEdgeList q) w σ

end Zpd.PaperM2.SeparatorTransport


namespace Zpd.PaperM2.SeparatorTransport

open Zpd.PaperM2.PartitionKernel
open Zpd.PaperM2.CubeFiltration
open Zpd.PaperM2.CubeFiltrationKernel

/-- Relabelling by an equivalence followed by its inverse returns the word. -/
lemma mul_symm_relabel {m : ℕ} (ρ σ : Equiv.Perm (Fin m)) :
    ρ * (ρ.symm * σ) = σ := by
  apply Equiv.ext
  intro x
  simp only [Equiv.Perm.mul_apply, Equiv.apply_symm_apply]

/-- The separator statement over every cube base.  Unlike `TopBase`, this
quantifier is closed under arbitrary value relabelling. -/
def AllBaseTopCubeSeparatorCertificate (F : Type*) [Field F]
    (A T : Finset (Fin 10)) : Prop :=
  ∀ w : Equiv.Perm (Fin 10),
    (∀ σ, topCube (q := 5) (F := F) w σ ≠ 0 →
      runCoverBound σ A = 7 ∧ oddGapCount A σ = 0) →
    ∀ τ : Equiv.Perm (Fin 10),
      runCoverBound τ T = 7 → oddGapCount T τ = 1 →
      runCoverBound τ Tᶜ = 7 → oddGapCount Tᶜ τ = 1 →
      ∃ (σ : Equiv.Perm (Fin 10)) (U : Finset (Fin 10)),
        topCube (q := 5) (F := F) w σ ≠ 0 ∧ U.card < 7 ∧
          Isolates U σ ∧ Isolates U τ

/-- The all-base separator certificate transports along an arbitrary `S₁₀`
relabelling.  All run, complement, cube and isolation witnesses are explicit. -/
theorem allBaseTopCubeSeparatorCertificate_relabel
    (F : Type*) [Field F] (ρ : Equiv.Perm (Fin 10)) (A T : Finset (Fin 10))
    (hcert : AllBaseTopCubeSeparatorCertificate F A T) :
    AllBaseTopCubeSeparatorCertificate F (A.image ρ) (T.image ρ) := by
  intro w hw τ hτT hτTodd hτTC hτTCodd
  have hw0 : ∀ σ, topCube (q := 5) (F := F) (ρ.symm * w) σ ≠ 0 →
      runCoverBound σ A = 7 ∧ oddGapCount A σ = 0 := by
    intro σ hσ
    have hcube : topCube (q := 5) (F := F) w (ρ * σ) ≠ 0 := by
      rw [← mul_symm_relabel ρ w, topCube_relabel]
      exact hσ
    have h := hw (ρ * σ) hcube
    rwa [runCoverBound_relabel, oddGapCount_relabel] at h
  have hτ0T : runCoverBound (ρ.symm * τ) T = 7 := by
    have h := runCoverBound_relabel ρ (ρ.symm * τ) T
    rw [mul_symm_relabel] at h
    rw [← h]
    exact hτT
  have hτ0Todd : oddGapCount T (ρ.symm * τ) = 1 := by
    have h := oddGapCount_relabel ρ (ρ.symm * τ) T
    rw [mul_symm_relabel] at h
    rw [← h]
    exact hτTodd
  have hτ0TC : runCoverBound (ρ.symm * τ) Tᶜ = 7 := by
    have h := runCoverBound_relabel ρ (ρ.symm * τ) Tᶜ
    rw [mul_symm_relabel, image_compl_relabel] at h
    rw [← h]
    exact hτTC
  have hτ0TCodd : oddGapCount Tᶜ (ρ.symm * τ) = 1 := by
    have h := oddGapCount_relabel ρ (ρ.symm * τ) Tᶜ
    rw [mul_symm_relabel, image_compl_relabel] at h
    rw [← h]
    exact hτTCodd
  obtain ⟨σ, U, hσ, hU, hσisol, hτisol⟩ :=
    hcert (ρ.symm * w) hw0 (ρ.symm * τ) hτ0T hτ0Todd hτ0TC hτ0TCodd
  refine ⟨ρ * σ, U.image ρ, ?_, ?_, isolates_relabel ρ hσisol, ?_⟩
  · rw [← mul_symm_relabel ρ w, topCube_relabel]
    exact hσ
  · rw [Finset.card_image_of_injective _ ρ.injective]
    exact hU
  · have hi := isolates_relabel ρ hτisol
    rwa [mul_symm_relabel] at hi

/-- The four membership regions determined by two label sets. -/
abbrev Regions {m : ℕ} (A T : Finset (Fin m)) :=
  (↥(A ∩ T) ⊕ ↥(A \ T)) ⊕ (↥(T \ A) ⊕ ↥((A ∪ T)ᶜ))

/-- Inclusion of the four source regions into the ambient label type. -/
def regionSourceMap {m : ℕ} (A T : Finset (Fin m)) : Regions A T → Fin m
  | Sum.inl (Sum.inl x) => x
  | Sum.inl (Sum.inr x) => x
  | Sum.inr (Sum.inl x) => x
  | Sum.inr (Sum.inr x) => x

/-- Map the four source regions through four prescribed target-region
bijections. -/
def regionTargetMap {m : ℕ} (A₀ T₀ A T : Finset (Fin m))
    (eI : ↥(A₀ ∩ T₀) ≃ ↥(A ∩ T)) (eX : ↥(A₀ \ T₀) ≃ ↥(A \ T))
    (eY : ↥(T₀ \ A₀) ≃ ↥(T \ A)) (eZ : ↥((A₀ ∪ T₀)ᶜ) ≃ ↥((A ∪ T)ᶜ)) :
    Regions A₀ T₀ → Fin m
  | Sum.inl (Sum.inl x) => eI x
  | Sum.inl (Sum.inr x) => eX x
  | Sum.inr (Sum.inl x) => eY x
  | Sum.inr (Sum.inr x) => eZ x

/-- The four source regions are pairwise disjoint, so their inclusion is
injective. -/
lemma regionSourceMap_injective {m : ℕ} (A T : Finset (Fin m)) :
    Function.Injective (regionSourceMap A T) := by
  intro a b hab
  rcases a with ((a | a) | (a | a)) <;> rcases b with ((b | b) | (b | b))
  all_goals
    have ha := a.property
    have hb := b.property
    simp_all [regionSourceMap, Finset.mem_inter, Finset.mem_sdiff,
      Finset.mem_compl, Finset.mem_union] <;> grind

/-- Region bijections into the corresponding four disjoint target regions also
have injective combined map. -/
lemma regionTargetMap_injective {m : ℕ} (A₀ T₀ A T : Finset (Fin m))
    (eI : ↥(A₀ ∩ T₀) ≃ ↥(A ∩ T)) (eX : ↥(A₀ \ T₀) ≃ ↥(A \ T))
    (eY : ↥(T₀ \ A₀) ≃ ↥(T \ A)) (eZ : ↥((A₀ ∪ T₀)ᶜ) ≃ ↥((A ∪ T)ᶜ)) :
    Function.Injective (regionTargetMap A₀ T₀ A T eI eX eY eZ) := by
  intro a b hab
  rcases a with ((a | a) | (a | a)) <;> rcases b with ((b | b) | (b | b))
  all_goals
    first
    | have ha := (eI a).property
    | have ha := (eX a).property
    | have ha := (eY a).property
    | have ha := (eZ a).property
    first
    | have hb := (eI b).property
    | have hb := (eX b).property
    | have hb := (eY b).property
    | have hb := (eZ b).property
    simp_all [regionTargetMap, Finset.mem_inter, Finset.mem_sdiff,
      Finset.mem_compl, Finset.mem_union] <;> grind

/-- Any two set pairs with equal total and intersection cardinalities are
simultaneously related by a permutation of the ambient finite label type. -/
theorem exists_relabel_pair {m : ℕ} (A₀ T₀ A T : Finset (Fin m))
    (hA : A₀.card = A.card) (hT : T₀.card = T.card)
    (hI : (A₀ ∩ T₀).card = (A ∩ T).card) :
    ∃ ρ : Equiv.Perm (Fin m), A₀.image ρ = A ∧ T₀.image ρ = T := by
  have hX : (A₀ \ T₀).card = (A \ T).card := by
    simp only [Finset.card_sdiff]
    rw [Finset.inter_comm T₀ A₀, Finset.inter_comm T A, hA, hI]
  have hY : (T₀ \ A₀).card = (T \ A).card := by
    rw [Finset.card_sdiff, Finset.card_sdiff, hT, hI]
  have hU : (A₀ ∪ T₀).card = (A ∪ T).card := by
    rw [Finset.card_union, Finset.card_union, hA, hT, hI]
  have hZ : ((A₀ ∪ T₀)ᶜ).card = ((A ∪ T)ᶜ).card := by
    rw [Finset.card_compl, Finset.card_compl, hU]
  let eI := Finset.equivOfCardEq hI
  let eX := Finset.equivOfCardEq hX
  let eY := Finset.equivOfCardEq hY
  let eZ := Finset.equivOfCardEq hZ
  obtain ⟨ρ, hρ⟩ := Equiv.Perm.exists_extending_pair
    (regionSourceMap A₀ T₀) (regionTargetMap A₀ T₀ A T eI eX eY eZ)
    (regionSourceMap_injective A₀ T₀) (regionTargetMap_injective A₀ T₀ A T eI eX eY eZ)
  have hρI : ∀ x : ↥(A₀ ∩ T₀), ρ x.val = (eI x).val := by
    intro x
    exact hρ (Sum.inl (Sum.inl x))
  have hρX : ∀ x : ↥(A₀ \ T₀), ρ x.val = (eX x).val := by
    intro x
    exact hρ (Sum.inl (Sum.inr x))
  have hρY : ∀ x : ↥(T₀ \ A₀), ρ x.val = (eY x).val := by
    intro x
    exact hρ (Sum.inr (Sum.inl x))
  refine ⟨ρ, ?_, ?_⟩
  · ext x
    constructor
    · intro hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      by_cases hyT : y ∈ T₀
      · have h := hρI ⟨y, Finset.mem_inter.mpr ⟨hy, hyT⟩⟩
        rw [h]
        exact (Finset.mem_inter.mp (eI ⟨y, Finset.mem_inter.mpr ⟨hy, hyT⟩⟩).property).1
      · have h := hρX ⟨y, Finset.mem_sdiff.mpr ⟨hy, hyT⟩⟩
        rw [h]
        exact (Finset.mem_sdiff.mp (eX ⟨y, Finset.mem_sdiff.mpr ⟨hy, hyT⟩⟩).property).1
    · intro hx
      by_cases hxT : x ∈ T
      · let z : ↥(A ∩ T) := ⟨x, Finset.mem_inter.mpr ⟨hx, hxT⟩⟩
        let y := eI.symm z
        refine Finset.mem_image.mpr ⟨y.val, (Finset.mem_inter.mp y.property).1, ?_⟩
        calc
          ρ y.val = (eI y).val := hρI y
          _ = x := by rw [show eI y = z from eI.apply_symm_apply z]
      · let z : ↥(A \ T) := ⟨x, Finset.mem_sdiff.mpr ⟨hx, hxT⟩⟩
        let y := eX.symm z
        refine Finset.mem_image.mpr ⟨y.val, (Finset.mem_sdiff.mp y.property).1, ?_⟩
        calc
          ρ y.val = (eX y).val := hρX y
          _ = x := by rw [show eX y = z from eX.apply_symm_apply z]
  · ext x
    constructor
    · intro hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      by_cases hyA : y ∈ A₀
      · have h := hρI ⟨y, Finset.mem_inter.mpr ⟨hyA, hy⟩⟩
        rw [h]
        exact (Finset.mem_inter.mp (eI ⟨y, Finset.mem_inter.mpr ⟨hyA, hy⟩⟩).property).2
      · have h := hρY ⟨y, Finset.mem_sdiff.mpr ⟨hy, hyA⟩⟩
        rw [h]
        exact (Finset.mem_sdiff.mp (eY ⟨y, Finset.mem_sdiff.mpr ⟨hy, hyA⟩⟩).property).1
    · intro hx
      by_cases hxA : x ∈ A
      · let z : ↥(A ∩ T) := ⟨x, Finset.mem_inter.mpr ⟨hxA, hx⟩⟩
        let y := eI.symm z
        refine Finset.mem_image.mpr ⟨y.val, (Finset.mem_inter.mp y.property).2, ?_⟩
        calc
          ρ y.val = (eI y).val := hρI y
          _ = x := by rw [show eI y = z from eI.apply_symm_apply z]
      · let z : ↥(T \ A) := ⟨x, Finset.mem_sdiff.mpr ⟨hx, hxA⟩⟩
        let y := eY.symm z
        refine Finset.mem_image.mpr ⟨y.val, (Finset.mem_sdiff.mp y.property).1, ?_⟩
        calc
          ρ y.val = (eY y).val := hρY y
          _ = x := by rw [show eY y = z from eY.apply_symm_apply z]

end Zpd.PaperM2.SeparatorTransport


namespace Zpd.PaperM2.SeparatorTransport

open Zpd.PaperM2.PartitionKernel
open Zpd.PaperM2.CubeFiltration
open Zpd.PaperM2.CubeFiltrationKernel
open Zpd.PaperM2.UniformTarget

/-- Labels at the left of exactly those slots which already have the required
strictly descending orientation. -/
def descentLabels {q : ℕ} (w : Equiv.Perm (Fin (2 * q))) : Finset (Fin (2 * q)) :=
  Finset.univ.filter (fun x => ∃ i, x = w (topLeft i) ∧ w (topRight i) < w (topLeft i))

/-- At a left slot label, membership in `descentLabels` is equivalent to that
slot already being a descent. -/
lemma mem_descentLabels_left {q : ℕ} (w : Equiv.Perm (Fin (2 * q))) (i : Fin q) :
    w (topLeft i) ∈ descentLabels w ↔ w (topRight i) < w (topLeft i) := by
  simp only [descentLabels, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨j, heq, hdesc⟩
    have hpos : topLeft i = topLeft j := w.injective heq
    have hij : i = j := (topSlots q).left_inj hpos
    rwa [hij]
  · intro hdesc
    exact ⟨i, rfl, hdesc⟩

/-- Flip precisely the non-descending slots of a cube base. -/
noncomputable def orientedBase {q : ℕ} (w : Equiv.Perm (Fin (2 * q))) :
    Equiv.Perm (Fin (2 * q)) :=
  privateBase w (descentLabels w)

/-- Explicit values of the oriented representative on the `i`th slot. -/
lemma orientedBase_on_slot {q : ℕ} (w : Equiv.Perm (Fin (2 * q))) (i : Fin q) :
    (orientedBase w (topLeft i) =
        if w (topLeft i) ∈ descentLabels w then w (topLeft i) else w (topRight i)) ∧
      (orientedBase w (topRight i) =
        if w (topLeft i) ∈ descentLabels w then w (topRight i) else w (topLeft i)) := by
  have h := privateWord_on_edge (topEdgeList q) (disjointEdges_topEdgeList q)
    w w (descentLabels w) (topEdge i) (List.mem_ofFn.mpr ⟨i, rfl⟩)
  exact h

/-- The selected flips make every top slot strictly descending. -/
theorem allDescents_orientedBase {q : ℕ} (w : Equiv.Perm (Fin (2 * q))) :
    AllDescents (orientedBase w) (topEdgeList q) := by
  intro e he
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp he
  have h := orientedBase_on_slot w i
  by_cases hd : w (topRight i) < w (topLeft i)
  · have hmem : w (topLeft i) ∈ descentLabels w := (mem_descentLabels_left w i).mpr hd
    simp only [hmem, ↓reduceIte] at h
    change orientedBase w (topRight i) < orientedBase w (topLeft i)
    rw [h.1, h.2]
    exact hd
  · have hmem : w (topLeft i) ∉ descentLabels w := by
      intro hm
      exact hd ((mem_descentLabels_left w i).mp hm)
    simp only [hmem, ↓reduceIte] at h
    change orientedBase w (topRight i) < orientedBase w (topLeft i)
    rw [h.1, h.2]
    have hle : w (topLeft i) ≤ w (topRight i) := Nat.le_of_not_gt hd
    have hne : w (topLeft i) ≠ w (topRight i) := by
      intro heq
      have hpos := w.injective heq
      exact (topSlots q).left_ne_right i i hpos
    exact lt_of_le_of_ne hle hne

/-- The oriented representative is a canonical triangular top base. -/
noncomputable def orientedTopBase {q : ℕ} (w : Equiv.Perm (Fin (2 * q))) : TopBase q :=
  ⟨orientedBase w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, allDescents_orientedBase w⟩⟩

/-- Orientation changes the whole cube only by its nonzero private sign. -/
theorem topCube_orientedBase {q : ℕ} {F : Type*} [Field F]
    (w σ : Equiv.Perm (Fin (2 * q))) :
    topCube (F := F) (orientedBase w) σ =
      privateSign (F := F) (topEdgeList q) w (descentLabels w) * topCube (F := F) w σ := by
  exact cubeVec_privateWord (topEdgeList q) (disjointEdges_topEdgeList q)
    w w (descentLabels w) σ

/-- Consequently the original and oriented bases have exactly the same support. -/
theorem topCube_orientedBase_ne_zero_iff {q : ℕ} {F : Type*} [Field F]
    (w σ : Equiv.Perm (Fin (2 * q))) :
    topCube (F := F) (orientedBase w) σ ≠ 0 ↔ topCube (F := F) w σ ≠ 0 := by
  rw [topCube_orientedBase]
  constructor
  · intro h
    exact (mul_ne_zero_iff.mp h).2
  · intro h
    exact mul_ne_zero (privateSign_ne_zero (topEdgeList q) w (descentLabels w)) h

/-- The original `TopBase` separator implies its relabelling-stable all-base
form, using the oriented representative of an arbitrary base. -/
theorem allBaseTopCubeSeparatorCertificate_of_topCubeSeparatorCertificate
    (F : Type*) [Field F] (A T : Finset (Fin 10))
    (hcert : TopCubeSeparatorCertificate F A T) :
    AllBaseTopCubeSeparatorCertificate F A T := by
  intro w hw τ hτT hτTodd hτTC hτTCodd
  have hv : ∀ σ, topCube (q := 5) (F := F) (orientedTopBase (q := 5) w).val σ ≠ 0 →
      runCoverBound σ A = 7 ∧ oddGapCount A σ = 0 := by
    intro σ hσ
    change topCube (q := 5) (F := F) (orientedBase w) σ ≠ 0 at hσ
    apply hw σ
    exact (topCube_orientedBase_ne_zero_iff (q := 5) (F := F) w σ).mp hσ
  obtain ⟨σ, U, hσ, hU, hσisol, hτisol⟩ :=
    hcert (orientedTopBase (q := 5) w) hv τ hτT hτTodd hτTC hτTCodd
  refine ⟨σ, U, ?_, hU, hσisol, hτisol⟩
  change topCube (q := 5) (F := F) (orientedBase w) σ ≠ 0 at hσ
  exact (topCube_orientedBase_ne_zero_iff (q := 5) (F := F) w σ).mp hσ

/-- An all-base separator immediately restricts to the canonical `TopBase`
separator used by the uniform-target reduction. -/
theorem topCubeSeparatorCertificate_of_allBase
    (F : Type*) [Field F] (A T : Finset (Fin 10))
    (hcert : AllBaseTopCubeSeparatorCertificate F A T) :
    TopCubeSeparatorCertificate F A T := by
  intro w hw τ hτT hτTodd hτTC hτTCodd
  exact hcert w.val hw τ hτT hτTodd hτTC hτTCodd

/-- **General separator transport.**  A canonical `TopBase` certificate at one
set pair yields the certificate at every set pair with the same three
cardinalities.  The only remaining input is the canonical certificate itself;
both the permutation construction and all semantic preservation steps are
proved here. -/
theorem topCubeSeparatorCertificate_of_canonical_of_card
    (F : Type*) [Field F] (A₀ T₀ A T : Finset (Fin 10))
    (hA : A₀.card = A.card) (hT : T₀.card = T.card)
    (hI : (A₀ ∩ T₀).card = (A ∩ T).card)
    (hcert : TopCubeSeparatorCertificate F A₀ T₀) :
    TopCubeSeparatorCertificate F A T := by
  obtain ⟨ρ, hρA, hρT⟩ := exists_relabel_pair A₀ T₀ A T hA hT hI
  have hall₀ := allBaseTopCubeSeparatorCertificate_of_topCubeSeparatorCertificate
    F A₀ T₀ hcert
  have hall := allBaseTopCubeSeparatorCertificate_relabel F ρ A₀ T₀ hall₀
  rw [hρA, hρT] at hall
  exact topCubeSeparatorCertificate_of_allBase F A T hall

end Zpd.PaperM2.SeparatorTransport


namespace Zpd.PaperM2.SeparatorTransport

open Zpd.PaperM2.PartitionKernel
open Zpd.PaperM2.CubeFiltrationKernel
open Zpd.PaperM2.ProperZeroSplit
open Zpd.PaperM2.UniformTarget

/-- Transport from the exact canonical pair `{0,1,2,3}` and
`{0,2,4,6,8}` already defined in `ScalarCocycle`. -/
theorem topCubeSeparatorCertificate_of_scalarCocycleCanonical
    (F : Type*) [Field F] (A T : Finset (Fin 10))
    (hA : A.card = 4) (hT : T.card = 5) (hI : (A ∩ T).card = 2)
    (hcert : TopCubeSeparatorCertificate F
      Zpd.PaperM2.ScalarCocycleCounterexample.A Zpd.PaperM2.ScalarCocycleCounterexample.T) :
    TopCubeSeparatorCertificate F A T := by
  have hA0 : Zpd.PaperM2.ScalarCocycleCounterexample.A.card = A.card :=
    Zpd.PaperM2.ScalarCocycleCounterexample.card_A.trans hA.symm
  have hT0 : Zpd.PaperM2.ScalarCocycleCounterexample.T.card = T.card :=
    Zpd.PaperM2.ScalarCocycleCounterexample.card_T.trans hT.symm
  have hI0 : (Zpd.PaperM2.ScalarCocycleCounterexample.A ∩ Zpd.PaperM2.ScalarCocycleCounterexample.T).card =
      (A ∩ T).card := Zpd.PaperM2.ScalarCocycleCounterexample.card_inter_A_T.trans hI.symm
  exact topCubeSeparatorCertificate_of_canonical_of_card F
    Zpd.PaperM2.ScalarCocycleCounterexample.A Zpd.PaperM2.ScalarCocycleCounterexample.T A T
    hA0 hT0 hI0 hcert

/-- The sole finite canonical separator premise closes the complete
uniform-target exclusion at every configuration with the `(4,5,2)` cardinals.
No general transport or cube-orientation hypothesis remains. -/
theorem false_of_uniform_target_of_scalarCocycleCanonical
    {F : Type*} [Field F] {α β : Equiv.Perm (Fin 10) → F}
    (hP : PartitionProp α β 7) (hK : LowMarginKernel α 4)
    {A T : Finset (Fin 10)} {mu : F}
    (hconfig : ZeroFourFiveConfigurationAt α β A T mu)
    (hno : ∀ B : Finset (Fin 10), MinimalDetected β B → B.card ≠ 4)
    (hcert : TopCubeSeparatorCertificate F
      Zpd.PaperM2.ScalarCocycleCounterexample.A Zpd.PaperM2.ScalarCocycleCounterexample.T) : False := by
  obtain ⟨hAmin, hAcard, hTmin, hTcard, hAzero, hT, hmu, hinter⟩ := hconfig
  have hc := topCubeSeparatorCertificate_of_scalarCocycleCanonical
    F A T hAcard hTcard hinter hcert
  exact false_of_uniform_target_of_topCubeSeparatorCertificate hP hK
    ⟨hAmin, hAcard, hTmin, hTcard, hAzero, hT, hmu, hinter⟩ hno hc

end Zpd.PaperM2.SeparatorTransport
