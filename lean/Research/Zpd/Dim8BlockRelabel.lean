import Research.Zpd.Dim8BlocksForward

/-!
# Coordinate-relabeling autoequivalences of `BlockQuot F t`

For the split block quotient `BlockQuot F t = M₂(F) × (Fin t → F)` and a
permutation `ρ` of the field coordinates `Fin t`, this module constructs the
`F`-algebra autoequivalence

`blockPermEquiv ρ : BlockQuot F t ≃ₐ[F] BlockQuot F t,  (M, f) ↦ (M, f ∘ ρ⁻¹)`

which fixes the matrix factor and permutes the `t` field factors.  It sends the
block idempotent `blockComp (some i)` to `blockComp (some (ρ i))` and fixes
`blockComp none`, hence fixes the lifted matrix units `bE i j` and the lifted
`Mat2Units` of a section.

The main consequence is the section-pullback construction: if
`σ : BlockQuot F t →ₐ[F] A` is a split section of `π : A →ₐ[F] BlockQuot F t`
(`π ∘ σ = id`) with radical kernel `J = ker π`, then

`π_ρ := (blockPermEquiv ρ)⁻¹ ∘ π`,  `σ_ρ := σ ∘ blockPermEquiv ρ`

is another split section with the same kernel `J`, and the Peirce corners of the
lifted block idempotents are relabeled by `Option.map ρ`:

`e_{σ_ρ}(p) = e_σ (Option.map ρ p)`.

Consequently the `F`-dimensions of the Peirce corners in `J` are transported
along `ρ`.  This is the coordinate-change utility used in the `t = 2` and
`t = 3` classification branches to normalize a nonzero corner `(some i, some j)`
to any fixed pair `(some a, some b)`.
-/

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

universe u

namespace Zpd
open Dim8BlocksFwd
namespace Dim8BlockRelabel

noncomputable section

variable {F : Type u} [Field F]

/-! ## The coordinate-permutation algebra homomorphism -/

/-- The underlying linear map of the coordinate-permutation homomorphism on
`BlockQuot F t = M₂(F) × (Fin t → F)`: the matrix component is kept and a
function `f : Fin t → F` is precomposed with `ρ.symm`. -/
def blockPermLin {t : ℕ} (ρ : Equiv.Perm (Fin t)) :
    BlockQuot F t →ₗ[F] BlockQuot F t where
  toFun x := (x.1, fun j => x.2 (ρ.symm j))
  map_add' x y := by
    apply Prod.ext
    · rfl
    · funext j
      rfl
  map_smul' c x := by
    apply Prod.ext
    · rfl
    · funext j
      rfl

/-- The coordinate-permutation algebra homomorphism on `BlockQuot F t`. -/
def blockPermHom {t : ℕ} (ρ : Equiv.Perm (Fin t)) :
    BlockQuot F t →ₐ[F] BlockQuot F t :=
  AlgHom.ofLinearMap (blockPermLin (F := F) ρ) (by
    apply Prod.ext
    · rfl
    · funext j
      rfl) (by
    intro x y
    apply Prod.ext
    · rfl
    · funext j
      rfl)

/-- `blockPermHom ρ` keeps the matrix component. -/
@[simp] lemma blockPermHom_fst {t : ℕ} (ρ : Equiv.Perm (Fin t))
    (x : BlockQuot F t) : (blockPermHom ρ x).1 = x.1 := rfl

/-- `blockPermHom ρ` acts on the field component by precomposition with
`ρ.symm`. -/
@[simp] lemma blockPermHom_snd {t : ℕ} (ρ : Equiv.Perm (Fin t))
    (x : BlockQuot F t) (j : Fin t) :
    (blockPermHom ρ x).2 j = x.2 (ρ.symm j) := rfl

/-- Applying `blockPermHom ρ` after `blockPermHom ρ.symm` is the identity. -/
lemma blockPermHom_symm_apply {t : ℕ} (ρ : Equiv.Perm (Fin t))
    (x : BlockQuot F t) :
    blockPermHom ρ (blockPermHom ρ.symm x) = x := by
  apply Prod.ext
  · rfl
  · funext j
    simp only [blockPermHom_snd, Equiv.symm_symm, Equiv.apply_symm_apply]

/-- Applying `blockPermHom ρ.symm` after `blockPermHom ρ` is the identity. -/
lemma blockPermHom_symm_apply_right {t : ℕ} (ρ : Equiv.Perm (Fin t))
    (x : BlockQuot F t) :
    blockPermHom ρ.symm (blockPermHom ρ x) = x := by
  apply Prod.ext
  · rfl
  · funext j
    simp only [blockPermHom_snd, Equiv.symm_symm, Equiv.symm_apply_apply]

/-- `blockPermHom ρ` is injective, with explicit inverse `blockPermHom ρ.symm`. -/
lemma blockPermHom_injective {t : ℕ} (ρ : Equiv.Perm (Fin t)) :
    Function.Injective (blockPermHom (F := F) ρ) := by
  intro x y hxy
  have h := congrArg (blockPermHom (F := F) ρ.symm) hxy
  rwa [blockPermHom_symm_apply_right, blockPermHom_symm_apply_right] at h

/-- `blockPermHom ρ` is surjective, with explicit inverse `blockPermHom ρ.symm`. -/
lemma blockPermHom_surjective {t : ℕ} (ρ : Equiv.Perm (Fin t)) :
    Function.Surjective (blockPermHom (F := F) ρ) := by
  intro y
  exact ⟨blockPermHom ρ.symm y, blockPermHom_symm_apply ρ y⟩

/-- The `F`-algebra autoequivalence of `BlockQuot F t` permuting the field
coordinates by `ρ` while fixing the matrix factor. -/
noncomputable def blockPermEquiv {t : ℕ} (ρ : Equiv.Perm (Fin t)) :
    BlockQuot F t ≃ₐ[F] BlockQuot F t :=
  AlgEquiv.ofBijective (blockPermHom ρ)
    ⟨blockPermHom_injective ρ, blockPermHom_surjective ρ⟩

/-- Evaluation of `blockPermEquiv ρ` on a pair `(M, f)`. -/
@[simp] lemma blockPermEquiv_apply {t : ℕ} (ρ : Equiv.Perm (Fin t))
    (x : BlockQuot F t) :
    blockPermEquiv ρ x = (x.1, fun j => x.2 (ρ.symm j)) := rfl

/-- `blockPermEquiv ρ` keeps the matrix component. -/
@[simp] lemma blockPermEquiv_fst {t : ℕ} (ρ : Equiv.Perm (Fin t))
    (x : BlockQuot F t) : (blockPermEquiv ρ x).1 = x.1 := rfl

/-- `blockPermEquiv ρ` acts on the field component by precomposition with
`ρ.symm`. -/
@[simp] lemma blockPermEquiv_snd {t : ℕ} (ρ : Equiv.Perm (Fin t))
    (x : BlockQuot F t) (j : Fin t) :
    (blockPermEquiv ρ x).2 j = x.2 (ρ.symm j) := rfl

/-- The inverse of `blockPermEquiv ρ` is `blockPermEquiv ρ.symm`. -/
lemma blockPermEquiv_symm_apply {t : ℕ} (ρ : Equiv.Perm (Fin t))
    (x : BlockQuot F t) :
    (blockPermEquiv ρ).symm x = blockPermEquiv ρ.symm x := by
  apply (blockPermEquiv (F := F) ρ).injective
  rw [AlgEquiv.apply_symm_apply]
  exact (blockPermHom_symm_apply ρ x).symm

/-- As algebra equivalences, the inverse of `blockPermEquiv ρ` is
`blockPermEquiv ρ.symm`. -/
lemma blockPermEquiv_symm {t : ℕ} (ρ : Equiv.Perm (Fin t)) :
    (blockPermEquiv (F := F) ρ).symm = blockPermEquiv ρ.symm := by
  apply AlgEquiv.ext
  intro x
  exact blockPermEquiv_symm_apply ρ x

/-- The identity permutation induces the identity algebra equivalence. -/
lemma blockPermEquiv_refl {t : ℕ} :
    blockPermEquiv (F := F) (Equiv.refl (Fin t)) = AlgEquiv.refl := by
  apply AlgEquiv.ext
  intro x
  apply Prod.ext
  · rfl
  · funext j
    rfl

/-- Composition of coordinate-permutation autoequivalences corresponds to
composition of permutations. -/
lemma blockPermEquiv_trans {t : ℕ} (ρ τ : Equiv.Perm (Fin t)) :
    (blockPermEquiv (F := F) ρ).trans (blockPermEquiv τ) =
      blockPermEquiv (ρ.trans τ) := by
  apply AlgEquiv.ext
  intro x
  apply Prod.ext
  · rfl
  · funext j
    change x.2 (ρ.symm (τ.symm j)) = x.2 ((ρ.trans τ).symm j)
    rw [Equiv.symm_trans_apply]

/-! ## Action on block idempotents, matrix units, and corners -/

/-- `blockPermEquiv ρ` fixes the matrix-block identity `blockComp none`. -/
lemma blockPermEquiv_blockComp_none {t : ℕ} (ρ : Equiv.Perm (Fin t)) :
    blockPermEquiv ρ (blockComp (F := F) t none) =
      blockComp (F := F) t none := by
  apply Prod.ext
  · rfl
  · funext j
    rfl

/-- `blockPermEquiv ρ` sends the field idempotent `blockComp (some i)` to
`blockComp (some (ρ i))`. -/
lemma blockPermEquiv_blockComp_some {t : ℕ} (ρ : Equiv.Perm (Fin t))
    (i : Fin t) :
    blockPermEquiv ρ (blockComp (F := F) t (some i)) =
      blockComp (F := F) t (some (ρ i)) := by
  apply Prod.ext
  · rfl
  · funext j
    change fieldOne (F := F) t i (ρ.symm j) =
      fieldOne (F := F) t (ρ i) j
    simp only [fieldOne_apply]
    by_cases h : ρ.symm j = i
    · have h' : j = ρ i := by
        have hρ := congrArg ρ h
        simpa only [Equiv.apply_symm_apply] using hρ
      rw [if_pos h, if_pos h']
    · have h' : ¬ j = ρ i := by
        intro hj
        apply h
        calc ρ.symm j = ρ.symm (ρ i) := by rw [hj]
          _ = i := Equiv.symm_apply_apply ρ i
      rw [if_neg h, if_neg h']

/-- `blockPermEquiv ρ` sends `blockComp (some (ρ.symm i))` to
`blockComp (some i)`. -/
lemma blockPermEquiv_blockComp_some_symm {t : ℕ} (ρ : Equiv.Perm (Fin t))
    (i : Fin t) :
    blockPermEquiv ρ (blockComp (F := F) t (some (ρ.symm i))) =
      blockComp (F := F) t (some i) := by
  have h := blockPermEquiv_blockComp_some (F := F) ρ (ρ.symm i)
  rw [Equiv.apply_symm_apply] at h
  exact h

/-- `blockPermEquiv ρ` fixes every matrix unit `bE i j` of the matrix factor. -/
lemma blockPermEquiv_bE {t : ℕ} (ρ : Equiv.Perm (Fin t)) (i j : Fin 2) :
    blockPermEquiv (F := F) ρ
        (Dim8Blocks.bE (F := F) (ι := Fin t) i j) =
      Dim8Blocks.bE (F := F) (ι := Fin t) i j := by
  apply Prod.ext
  · rfl
  · funext k
    rfl

/-! ## Section pullback and Peirce-corner relabeling -/

section SectionRelabel

variable {A : Type u} [Ring A] [Algebra F A] {t : ℕ}

/-- The quotient map relabeled by a coordinate permutation `ρ`:
`π_ρ = (blockPermEquiv ρ)⁻¹ ∘ π`. -/
def blockQuotRelabel (π : A →ₐ[F] BlockQuot F t)
    (ρ : Equiv.Perm (Fin t)) : A →ₐ[F] BlockQuot F t :=
  (blockPermEquiv (F := F) ρ).symm.toAlgHom.comp π

/-- The section relabeled by a coordinate permutation `ρ`:
`σ_ρ = σ ∘ blockPermEquiv ρ`. -/
def blockSectionRelabel (σ : BlockQuot F t →ₐ[F] A)
    (ρ : Equiv.Perm (Fin t)) : BlockQuot F t →ₐ[F] A :=
  σ.comp (blockPermEquiv (F := F) ρ).toAlgHom

/-- The relabeled quotient map applied to the relabeled section is the
identity whenever `π ∘ σ = id`. -/
lemma blockQuotRelabel_blockSectionRelabel
    (π : A →ₐ[F] BlockQuot F t) (σ : BlockQuot F t →ₐ[F] A)
    (hπσ : ∀ b, π (σ b) = b) (ρ : Equiv.Perm (Fin t)) :
    ∀ b : BlockQuot F t,
      blockQuotRelabel π ρ (blockSectionRelabel σ ρ b) = b := by
  intro b
  change (blockPermEquiv (F := F) ρ).symm
      (π (σ (blockPermEquiv (F := F) ρ b))) = b
  rw [hπσ ((blockPermEquiv (F := F) ρ) b)]
  exact (blockPermEquiv (F := F) ρ).symm_apply_apply b

/-- Relabeling the quotient map does not change its kernel. -/
lemma blockQuotRelabel_ker (π : A →ₐ[F] BlockQuot F t)
    (ρ : Equiv.Perm (Fin t)) :
    RingHom.ker (blockQuotRelabel π ρ : A →+* BlockQuot F t) =
      RingHom.ker (π : A →+* BlockQuot F t) := by
  ext a
  change (blockPermEquiv (F := F) ρ).symm (π a) = 0 ↔ π a = 0
  constructor
  · intro h
    have h' := congrArg (blockPermEquiv (F := F) ρ) h
    rw [map_zero, AlgEquiv.apply_symm_apply] at h'
    exact h'
  · intro h
    rw [h, map_zero]

/-- The relabeled section's block idempotent at `none` is unchanged. -/
lemma blockSectionRelabel_blockComp_none
    (σ : BlockQuot F t →ₐ[F] A) (ρ : Equiv.Perm (Fin t)) :
    blockSectionRelabel σ ρ (blockComp (F := F) t none) =
      σ (blockComp (F := F) t none) := by
  change σ (blockPermEquiv (F := F) ρ (blockComp (F := F) t none)) = _
  rw [blockPermEquiv_blockComp_none]

/-- The relabeled section's block idempotent at `some i` is the original one
at `some (ρ i)`. -/
lemma blockSectionRelabel_blockComp_some
    (σ : BlockQuot F t →ₐ[F] A) (ρ : Equiv.Perm (Fin t)) (i : Fin t) :
    blockSectionRelabel σ ρ (blockComp (F := F) t (some i)) =
      σ (blockComp (F := F) t (some (ρ i))) := by
  change σ (blockPermEquiv (F := F) ρ (blockComp (F := F) t (some i))) = _
  rw [blockPermEquiv_blockComp_some]

/-- Joint form of `blockSectionRelabel_blockComp_none` and
`blockSectionRelabel_blockComp_some`: the lifted idempotents of the relabeled
section are those of the original section relabeled by `Option.map ρ`. -/
lemma blockSectionRelabel_blockComp
    (σ : BlockQuot F t →ₐ[F] A) (ρ : Equiv.Perm (Fin t))
    (o : Option (Fin t)) :
    blockSectionRelabel σ ρ (blockComp (F := F) t o) =
      σ (blockComp (F := F) t (Option.map ρ o)) := by
  cases o with
  | none => exact blockSectionRelabel_blockComp_none σ ρ
  | some i => exact blockSectionRelabel_blockComp_some σ ρ i

/-- Relabeling a section does not change its lifted matrix units `liftE`. -/
lemma liftE_blockSectionRelabel
    (σ : BlockQuot F t →ₐ[F] A) (ρ : Equiv.Perm (Fin t)) (i j : Fin 2) :
    liftE (blockSectionRelabel σ ρ) i j = liftE σ i j := by
  change σ (blockPermEquiv (F := F) ρ
      (Dim8Blocks.bE (F := F) (ι := Fin t) i j)) =
    σ (Dim8Blocks.bE (F := F) (ι := Fin t) i j)
  rw [blockPermEquiv_bE]

/-- The Peirce corners of an ideal with respect to the lifted block idempotents
of the relabeled section are the original corners at `Option.map ρ`-relabeled
indices. -/
lemma peirceSub_blockSectionRelabel
    (σ : BlockQuot F t →ₐ[F] A) (I : Ideal A) [I.IsTwoSided]
    (ρ : Equiv.Perm (Fin t)) (p q : Option (Fin t)) :
    peirceSub (F := F)
        (fun o => blockSectionRelabel σ ρ (blockComp (F := F) t o)) I p q =
      peirceSub (F := F)
        (fun o => σ (blockComp (F := F) t o)) I
        (Option.map ρ p) (Option.map ρ q) := by
  ext x
  simp only [peirceSub, blockSectionRelabel_blockComp]

/-- The `F`-dimensions of the Peirce corners of the relabeled section equal
those of the original section at relabeled indices. -/
lemma finrank_peirceSub_blockSectionRelabel
    (σ : BlockQuot F t →ₐ[F] A) (I : Ideal A) [I.IsTwoSided]
    (ρ : Equiv.Perm (Fin t)) (p q : Option (Fin t)) :
    Module.finrank F (peirceSub (F := F)
        (fun o => blockSectionRelabel σ ρ (blockComp (F := F) t o)) I p q) =
      Module.finrank F (peirceSub (F := F)
        (fun o => σ (blockComp (F := F) t o)) I
        (Option.map ρ p) (Option.map ρ q)) := by
  rw [peirceSub_blockSectionRelabel]

/-- Bundled statement: relabeling a split section by `ρ` gives another split
section of the relabeled quotient map with the same kernel. -/
lemma relabel_split_section
    (π : A →ₐ[F] BlockQuot F t) (σ : BlockQuot F t →ₐ[F] A)
    (hπσ : ∀ b, π (σ b) = b) (ρ : Equiv.Perm (Fin t)) :
    (∀ b, blockQuotRelabel π ρ (blockSectionRelabel σ ρ b) = b) ∧
      RingHom.ker (blockQuotRelabel π ρ : A →+* BlockQuot F t) =
        RingHom.ker (π : A →+* BlockQuot F t) :=
  ⟨blockQuotRelabel_blockSectionRelabel π σ hπσ ρ, blockQuotRelabel_ker π ρ⟩

/-- If `ker π` is the Jacobson radical, then relabeling `π` keeps the kernel
equal to the Jacobson radical. -/
lemma blockQuotRelabel_jacobson_eq (π : A →ₐ[F] BlockQuot F t)
    (ρ : Equiv.Perm (Fin t))
    (hker : RingHom.ker (π : A →+* BlockQuot F t) = Ring.jacobson A) :
    RingHom.ker (blockQuotRelabel π ρ : A →+* BlockQuot F t) =
      Ring.jacobson A := by
  rw [blockQuotRelabel_ker, hker]

/-- Relabeling a section by the identity permutation does nothing. -/
lemma blockSectionRelabel_refl (σ : BlockQuot F t →ₐ[F] A) :
    blockSectionRelabel σ (Equiv.refl (Fin t)) = σ := by
  apply AlgHom.ext
  intro b
  change σ (blockPermEquiv (F := F) (Equiv.refl (Fin t)) b) = σ b
  rw [blockPermEquiv_refl]
  rfl

/-- Relabeling a section by `ρ` and then by `ρ.symm` recovers the original
section. -/
lemma blockSectionRelabel_inv (σ : BlockQuot F t →ₐ[F] A)
    (ρ : Equiv.Perm (Fin t)) :
    blockSectionRelabel (blockSectionRelabel σ ρ) ρ.symm = σ := by
  apply AlgHom.ext
  intro b
  change σ (blockPermEquiv (F := F) ρ
    (blockPermEquiv (F := F) ρ.symm b)) = σ b
  rw [show blockPermEquiv (F := F) ρ
      (blockPermEquiv (F := F) ρ.symm b) = b from
    blockPermHom_symm_apply ρ b]

/-! ## Moving field coordinates -/

/-- Any single field coordinate `i` can be sent to any other coordinate `a`
by a permutation of `Fin t`. -/
lemma exists_perm_map_single {t : ℕ} (i a : Fin t) :
    ∃ ρ : Equiv.Perm (Fin t), ρ i = a :=
  ⟨Equiv.swap i a, Equiv.swap_apply_left i a⟩

/-- Any ordered pair of distinct indices can be sent to any other ordered pair
of distinct indices by a permutation of `Fin t`. -/
lemma exists_perm_map_pair {t : ℕ} {i j a b : Fin t}
    (hij : i ≠ j) (hab : a ≠ b) :
    ∃ ρ : Equiv.Perm (Fin t), ρ i = a ∧ ρ j = b := by
  classical
  let s : Equiv.Perm (Fin t) := Equiv.swap i a
  let c : Fin t := s j
  have hc_a : c ≠ a := by
    intro h
    have hsi : s i = a := Equiv.swap_apply_left i a
    have hsj : s j = a := h
    have : s j = s i := hsj.trans hsi.symm
    exact hij (s.injective this).symm
  let r : Equiv.Perm (Fin t) := Equiv.swap c b
  have hra : r a = a := by
    dsimp only [r]
    rw [Equiv.swap_apply_def]
    rw [if_neg (Ne.symm hc_a), if_neg hab]
  have hsc : r c = b := by
    dsimp only [r]
    exact Equiv.swap_apply_left c b
  refine ⟨s.trans r, ?_, ?_⟩
  · change r (s i) = a
    rw [Equiv.swap_apply_left i a]
    exact hra
  · change r (s j) = b
    exact hsc

/-- Given a nonzero/arbitrary pair of distinct field coordinates `(a, b)`, there
is a coordinate permutation `ρ` such that the relabeled section's corner at
`(some a, some b)` is exactly the original section's corner at `(some i, some j)`.
-/
lemma exists_blockSectionRelabel_corner_eq
    (σ : BlockQuot F t →ₐ[F] A) (I : Ideal A) [I.IsTwoSided]
    {i j a b : Fin t} (hij : i ≠ j) (hab : a ≠ b) :
    ∃ ρ : Equiv.Perm (Fin t),
      Option.map ρ (some a) = some i ∧
      Option.map ρ (some b) = some j ∧
      peirceSub (F := F)
          (fun o => blockSectionRelabel σ ρ (blockComp (F := F) t o))
          I (some a) (some b) =
        peirceSub (F := F)
          (fun o => σ (blockComp (F := F) t o))
          I (some i) (some j) := by
  obtain ⟨ρ, hρa, hρb⟩ := exists_perm_map_pair (i := a) (j := b)
    (a := i) (b := j) hab hij
  refine ⟨ρ, ?_, ?_, ?_⟩
  · simp only [Option.map_some, hρa]
  · simp only [Option.map_some, hρb]
  · rw [peirceSub_blockSectionRelabel]
    simp only [Option.map_some, hρa, hρb]

/-- General corner transport: if `Option.map ρ p = p'` and `Option.map ρ q = q'`,
then the relabeled section's `(p, q)`-corner is the original section's
`(p', q')`-corner. -/
lemma peirceSub_blockSectionRelabel_eq_of_map
    (σ : BlockQuot F t →ₐ[F] A) (I : Ideal A) [I.IsTwoSided]
    (ρ : Equiv.Perm (Fin t)) {p q p' q' : Option (Fin t)}
    (hp : Option.map ρ p = p') (hq : Option.map ρ q = q') :
    peirceSub (F := F)
        (fun o => blockSectionRelabel σ ρ (blockComp (F := F) t o)) I p q =
      peirceSub (F := F)
        (fun o => σ (blockComp (F := F) t o)) I p' q' := by
  rw [peirceSub_blockSectionRelabel, hp, hq]

/-- A `(none, some i)` corner can be moved to `(none, some a)` by relabeling
the section. -/
lemma exists_blockSectionRelabel_corner_none_left
    (σ : BlockQuot F t →ₐ[F] A) (I : Ideal A) [I.IsTwoSided]
    {i a : Fin t} :
    ∃ ρ : Equiv.Perm (Fin t),
      Option.map ρ (some a) = some i ∧
      peirceSub (F := F)
          (fun o => blockSectionRelabel σ ρ (blockComp (F := F) t o))
          I none (some a) =
        peirceSub (F := F)
          (fun o => σ (blockComp (F := F) t o)) I none (some i) := by
  obtain ⟨ρ, hρ⟩ := exists_perm_map_single (t := t) a i
  refine ⟨ρ, ?_, ?_⟩
  · simp only [Option.map_some, hρ]
  · exact peirceSub_blockSectionRelabel_eq_of_map (F := F) σ I ρ
      (p := none) (q := some a) (p' := none) (q' := some i)
      rfl (by simp only [Option.map_some, hρ])

/-- A `(some i, none)` corner can be moved to `(some a, none)` by relabeling
the section. -/
lemma exists_blockSectionRelabel_corner_none_right
    (σ : BlockQuot F t →ₐ[F] A) (I : Ideal A) [I.IsTwoSided]
    {i a : Fin t} :
    ∃ ρ : Equiv.Perm (Fin t),
      Option.map ρ (some a) = some i ∧
      peirceSub (F := F)
          (fun o => blockSectionRelabel σ ρ (blockComp (F := F) t o))
          I (some a) none =
        peirceSub (F := F)
          (fun o => σ (blockComp (F := F) t o)) I (some i) none := by
  obtain ⟨ρ, hρ⟩ := exists_perm_map_single (t := t) a i
  refine ⟨ρ, ?_, ?_⟩
  · simp only [Option.map_some, hρ]
  · exact peirceSub_blockSectionRelabel_eq_of_map (F := F) σ I ρ
      (p := some a) (q := none) (p' := some i) (q' := none)
      (by simp only [Option.map_some, hρ]) rfl

/-- A diagonal `(some i, some i)` corner can be moved to
`(some a, some a)` by relabeling the section. -/
lemma exists_blockSectionRelabel_corner_diag
    (σ : BlockQuot F t →ₐ[F] A) (I : Ideal A) [I.IsTwoSided]
    {i a : Fin t} :
    ∃ ρ : Equiv.Perm (Fin t),
      Option.map ρ (some a) = some i ∧
      peirceSub (F := F)
          (fun o => blockSectionRelabel σ ρ (blockComp (F := F) t o))
          I (some a) (some a) =
        peirceSub (F := F)
          (fun o => σ (blockComp (F := F) t o)) I (some i) (some i) := by
  obtain ⟨ρ, hρ⟩ := exists_perm_map_single (t := t) a i
  refine ⟨ρ, ?_, ?_⟩
  · simp only [Option.map_some, hρ]
  · exact peirceSub_blockSectionRelabel_eq_of_map (F := F) σ I ρ
      (p := some a) (q := some a) (p' := some i) (q' := some i)
      (by simp only [Option.map_some, hρ])
      (by simp only [Option.map_some, hρ])

/-- Specialized Peirce-corner transport for the Jacobson radical of `A`. -/
lemma peirceSub_blockSectionRelabel_jacobson
    (σ : BlockQuot F t →ₐ[F] A) (ρ : Equiv.Perm (Fin t))
    (p q : Option (Fin t)) :
    peirceSub (F := F)
        (fun o => blockSectionRelabel σ ρ (blockComp (F := F) t o))
        (Ring.jacobson A) p q =
      peirceSub (F := F)
        (fun o => σ (blockComp (F := F) t o))
        (Ring.jacobson A) (Option.map ρ p) (Option.map ρ q) :=
  peirceSub_blockSectionRelabel (F := F) σ (Ring.jacobson A) ρ p q

/-- `F`-dimension form of `peirceSub_blockSectionRelabel_jacobson`. -/
lemma finrank_peirceSub_blockSectionRelabel_jacobson
    (σ : BlockQuot F t →ₐ[F] A) (ρ : Equiv.Perm (Fin t))
    (p q : Option (Fin t)) :
    Module.finrank F (peirceSub (F := F)
        (fun o => blockSectionRelabel σ ρ (blockComp (F := F) t o))
        (Ring.jacobson A) p q) =
      Module.finrank F (peirceSub (F := F)
        (fun o => σ (blockComp (F := F) t o))
        (Ring.jacobson A) (Option.map ρ p) (Option.map ρ q)) := by
  rw [peirceSub_blockSectionRelabel_jacobson]

/-- For `t = 2`, any ordered pair of distinct field indices can be normalized to
the canonical pair `(0, 1)`. -/
lemma exists_blockSectionRelabel_corner_eq_fin2
    (σ : BlockQuot F 2 →ₐ[F] A) (I : Ideal A) [I.IsTwoSided]
    {i j : Fin 2} (hij : i ≠ j) :
    ∃ ρ : Equiv.Perm (Fin 2),
      Option.map ρ (some (0 : Fin 2)) = some i ∧
      Option.map ρ (some (1 : Fin 2)) = some j ∧
      peirceSub (F := F)
          (fun o => blockSectionRelabel σ ρ (blockComp (F := F) 2 o))
          I (some (0 : Fin 2)) (some (1 : Fin 2)) =
        peirceSub (F := F)
          (fun o => σ (blockComp (F := F) 2 o)) I (some i) (some j) := by
  refine exists_blockSectionRelabel_corner_eq (F := F) σ I
    (i := i) (j := j) (a := (0 : Fin 2)) (b := (1 : Fin 2)) hij ?_
  intro h
  have hv : (0 : Fin 2).val = (1 : Fin 2).val := congrArg Fin.val h
  simp only [Fin.val_zero, Fin.val_one] at hv
  norm_num at hv

/-- For `t = 3`, any ordered pair of distinct field indices can be normalized to
the canonical pair `(0, 1)`. -/
lemma exists_blockSectionRelabel_corner_eq_fin3
    (σ : BlockQuot F 3 →ₐ[F] A) (I : Ideal A) [I.IsTwoSided]
    {i j : Fin 3} (hij : i ≠ j) :
    ∃ ρ : Equiv.Perm (Fin 3),
      Option.map ρ (some (0 : Fin 3)) = some i ∧
      Option.map ρ (some (1 : Fin 3)) = some j ∧
      peirceSub (F := F)
          (fun o => blockSectionRelabel σ ρ (blockComp (F := F) 3 o))
          I (some (0 : Fin 3)) (some (1 : Fin 3)) =
        peirceSub (F := F)
          (fun o => σ (blockComp (F := F) 3 o)) I (some i) (some j) := by
  refine exists_blockSectionRelabel_corner_eq (F := F) σ I
    (i := i) (j := j) (a := (0 : Fin 3)) (b := (1 : Fin 3)) hij ?_
  intro h
  have hv : (0 : Fin 3).val = (1 : Fin 3).val := congrArg Fin.val h
  simp only [Fin.val_zero, Fin.val_one] at hv
  norm_num at hv

/-- The one-dimensional-matrix-block corner `(none, none)` is unchanged by
relabeling a section. -/
lemma peirceSub_blockSectionRelabel_none_none
    (σ : BlockQuot F t →ₐ[F] A) (I : Ideal A) [I.IsTwoSided]
    (ρ : Equiv.Perm (Fin t)) :
    peirceSub (F := F)
        (fun o => blockSectionRelabel σ ρ (blockComp (F := F) t o))
        I none none =
      peirceSub (F := F)
        (fun o => σ (blockComp (F := F) t o)) I none none := by
  rw [peirceSub_blockSectionRelabel]
  rfl

end SectionRelabel

end

end Dim8BlockRelabel
end Zpd
