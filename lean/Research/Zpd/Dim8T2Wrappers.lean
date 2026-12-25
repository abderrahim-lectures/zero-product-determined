import Research.Zpd.Dim8T2FieldField
import Research.Zpd.Dim8TriMixed
import Research.Zpd.Dim8TriMixedOp
import Research.Zpd.Dim8BlockModelsExtra
import Research.Zpd.Dim8LoopSupport
import Research.Zpd.Dim8BlockRelabel

/-!
# General `t = 2` wrappers and the opposite model

This module turns the support-dimension alternatives of
`Dim8LoopSupport.block_t2_support_cases` into the four exact algebra
isomorphisms with the models of Table 3.1.
-/

open scoped RightActions
open LinearMap

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option maxHeartbeats 800000

universe u v

namespace Zpd
namespace Dim8T2Classification

open Dim8BlocksFwd Dim8BlocksMain Dim8BlocksHigh Dim8BlockModels Dim8BlockInvariants
open Dim8BlockRelabel Dim8SplitExtension Dim8LoopSupport Dim8T2Field
open Dim8TriMixed Dim8TriMixedOp

noncomputable section

variable {F : Type u} [Field F]

/-! ## From support dimensions to Peirce corner membership -/

lemma idealSubmodule_eq_peirceSub_of_support_single
    {A : Type v} [Ring A] [Algebra F A] [FiniteDimensional F A]
    {κ : Type*} [Fintype κ] [DecidableEq κ]
    {e : κ → A} {J : Ideal A} [J.IsTwoSided]
    (hmul : ∀ p q : κ, e p * e q = if p = q then e p else 0)
    (hsum : ∑ p : κ, e p = 1)
    {p q : κ}
    (hzero : ∀ a b : κ, (a, b) ≠ (p, q) →
      Module.finrank F (peirceSub (F := F) e J a b) = 0) :
    idealSubmoduleF (F := F) J = peirceSub (F := F) e J p q := by
  classical
  apply le_antisymm
  · intro z hz
    let zJ : idealSubmoduleF (F := F) J := ⟨z, hz⟩
    let S : κ → κ → Prop := fun a b => a = p ∧ b = q
    have hzeroS : ∀ a b : κ, ¬ S a b →
        Module.finrank F (peirceSub (F := F) e J a b) = 0 := by
      intro a b hab
      apply hzero a b
      intro h
      exact hab ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
    have hdec := eq_sum_surviving_peirceComponents (F := F) (e := e)
      hmul hsum S hzeroS zJ
    have heval :
        (∑ a : κ, ∑ b : κ,
          if S a b then
            ((peirceComponent (F := F) e J hmul a b zJ :
              peirceSub (F := F) e J a b) : A)
          else 0) = e p * z * e q := by
      rw [Finset.sum_eq_single p]
      · rw [Finset.sum_eq_single q]
        · rw [if_pos ⟨rfl, rfl⟩]
          rfl
        · intro b _ hb
          rw [if_neg]
          intro hS
          exact hb hS.2
        · intro hq
          exact absurd (Finset.mem_univ q) hq
      · intro a _ ha
        apply Finset.sum_eq_zero
        intro b _
        rw [if_neg]
        intro hS
        exact ha hS.1
      · intro hp
        exact absurd (Finset.mem_univ p) hp
    rw [heval] at hdec
    exact ⟨hz, hdec.symm⟩
  · intro z hz
    exact hz.1

lemma hsupp_two_canonical
    {A : Type v} [Ring A] [Algebra F A] [FiniteDimensional F A]
    (σ : BlockQuot F 2 →ₐ[F] A) (J : Ideal A) [J.IsTwoSided]
    (hzero : ∀ a b : Option (Fin 2),
      (a, b) ≠ (some 0, some 1) → (a, b) ≠ (some 1, some 0) →
      Module.finrank F (peirceSub (F := F)
        (fun o : Option (Fin 2) => σ (blockComp (F := F) 2 o)) J a b) = 0)
    (z : idealSubmoduleF (F := F) J) :
    σ (blockComp (F := F) 2 (some 0)) * (z : A) *
        σ (blockComp (F := F) 2 (some 1)) +
      σ (blockComp (F := F) 2 (some 1)) * (z : A) *
        σ (blockComp (F := F) 2 (some 0)) = (z : A) := by
  classical
  let e : Option (Fin 2) → A := fun o => σ (blockComp (F := F) 2 o)
  have hmul : ∀ p q : Option (Fin 2), e p * e q = if p = q then e p else 0 := by
    intro p q
    dsimp only [e]
    rw [← map_mul, blockComp_mul]
    split_ifs with h
    · rfl
    · exact map_zero σ
  have hsum : ∑ p : Option (Fin 2), e p = 1 := by
    dsimp only [e]
    rw [← map_sum, blockComp_sum, map_one]
  let S : Option (Fin 2) → Option (Fin 2) → Prop := fun a b =>
    (a = some 0 ∧ b = some 1) ∨ (a = some 1 ∧ b = some 0)
  have hzeroS : ∀ a b, ¬ S a b →
      Module.finrank F (peirceSub (F := F) e J a b) = 0 := by
    intro a b hab
    apply hzero a b
    · intro h
      exact hab (Or.inl ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩)
    · intro h
      exact hab (Or.inr ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩)
  have hdec := eq_sum_surviving_peirceComponents (F := F) (e := e)
    hmul hsum S hzeroS z
  have h01ne : (some 0 : Option (Fin 2)) ≠ some 1 := by
    intro h
    exact absurd (congrArg Fin.val (Option.some.inj h)) (by norm_num)
  let comp : Option (Fin 2) → Option (Fin 2) → A := fun a b =>
    if S a b then
      ((peirceComponent (F := F) e J hmul a b z :
        peirceSub (F := F) e J a b) : A)
    else 0
  have hrow_none : (∑ b : Option (Fin 2), comp none b) = 0 := by
    apply Finset.sum_eq_zero
    intro b _
    dsimp only [comp]
    rw [if_neg]
    intro hS
    rcases hS with ⟨h, _⟩ | ⟨h, _⟩
    · cases h
    · cases h
  have hrow0 : (∑ b : Option (Fin 2), comp (some 0) b) =
      e (some 0) * (z : A) * e (some 1) := by
    rw [Finset.sum_eq_single (some 1)]
    · dsimp only [comp]
      rw [if_pos (Or.inl ⟨rfl, rfl⟩)]
      rfl
    · intro b _ hb
      dsimp only [comp]
      rw [if_neg]
      intro hS
      rcases hS with ⟨_, h⟩ | ⟨h, _⟩
      · exact hb h
      · exact absurd h h01ne
    · intro hb
      exact absurd (Finset.mem_univ (some 1)) hb
  have hrow1 : (∑ b : Option (Fin 2), comp (some 1) b) =
      e (some 1) * (z : A) * e (some 0) := by
    rw [Finset.sum_eq_single (some 0)]
    · dsimp only [comp]
      rw [if_pos (Or.inr ⟨rfl, rfl⟩)]
      rfl
    · intro b _ hb
      dsimp only [comp]
      rw [if_neg]
      intro hS
      rcases hS with ⟨h, _⟩ | ⟨_, h⟩
      · exact absurd h h01ne.symm
      · exact hb h
    · intro hb
      exact absurd (Finset.mem_univ (some 0)) hb
  have hsum_eval :
      (∑ a : Option (Fin 2), ∑ b : Option (Fin 2), comp a b) =
        e (some 0) * (z : A) * e (some 1) +
          e (some 1) * (z : A) * e (some 0) := by
    rw [Fintype.sum_option, Fin.sum_univ_two]
    change (∑ b, comp none b) + ((∑ b, comp (some 0) b) +
      (∑ b, comp (some 1) b)) = _
    rw [hrow_none, hrow0, hrow1, zero_add]
  rw [hsum_eval] at hdec
  exact hdec.symm

/-! ## General `t = 2` model isomorphisms from support data -/

/-- Local coordinate relabeling of a quotient map. -/
def blockQuotRelabelLocal {A : Type v} [Ring A] [Algebra F A]
    (π : A →ₐ[F] BlockQuot F 2) (ρ : Equiv.Perm (Fin 2)) : A →ₐ[F] BlockQuot F 2 :=
  (blockPermEquiv (F := F) ρ).symm.toAlgHom.comp π

/-- Local coordinate relabeling of a section. -/
def blockSectionRelabelLocal {A : Type v} [Ring A] [Algebra F A]
    (σ : BlockQuot F 2 →ₐ[F] A) (ρ : Equiv.Perm (Fin 2)) : BlockQuot F 2 →ₐ[F] A :=
  σ.comp (blockPermEquiv (F := F) ρ).toAlgHom

lemma blockQuotRelabelLocal_blockSectionRelabelLocal {A : Type v} [Ring A] [Algebra F A]
    (π : A →ₐ[F] BlockQuot F 2) (σ : BlockQuot F 2 →ₐ[F] A)
    (hπσ : ∀ b, π (σ b) = b) (ρ : Equiv.Perm (Fin 2)) :
    ∀ b, blockQuotRelabelLocal π ρ (blockSectionRelabelLocal σ ρ b) = b := by
  intro b
  change (blockPermEquiv (F := F) ρ).symm (π (σ (blockPermEquiv (F := F) ρ b))) = b
  rw [hπσ ((blockPermEquiv (F := F) ρ) b)]
  exact (blockPermEquiv (F := F) ρ).symm_apply_apply b

lemma blockQuotRelabelLocal_ker {A : Type v} [Ring A] [Algebra F A]
    (π : A →ₐ[F] BlockQuot F 2) (ρ : Equiv.Perm (Fin 2)) :
    RingHom.ker (blockQuotRelabelLocal π ρ : A →+* BlockQuot F 2) =
      RingHom.ker (π : A →+* BlockQuot F 2) := by
  ext a
  change (blockPermEquiv (F := F) ρ).symm (π a) = 0 ↔ π a = 0
  constructor
  · intro h
    have h' := congrArg (blockPermEquiv (F := F) ρ) h
    rw [map_zero, AlgEquiv.apply_symm_apply] at h'
    exact h'
  · intro h
    rw [h, map_zero]

lemma blockSectionRelabelLocal_blockComp_some {A : Type v} [Ring A] [Algebra F A]
    (σ : BlockQuot F 2 →ₐ[F] A) (ρ : Equiv.Perm (Fin 2)) (i : Fin 2) :
    blockSectionRelabelLocal σ ρ (blockComp (F := F) 2 (some i)) =
      σ (blockComp (F := F) 2 (some (ρ i))) := by
  change σ (blockPermEquiv (F := F) ρ (blockComp (F := F) 2 (some i))) = _
  rw [blockPermEquiv_blockComp_some]

lemma blockSectionRelabelLocal_blockComp_none {A : Type v} [Ring A] [Algebra F A]
    (σ : BlockQuot F 2 →ₐ[F] A) (ρ : Equiv.Perm (Fin 2)) :
    blockSectionRelabelLocal σ ρ (blockComp (F := F) 2 none) =
      σ (blockComp (F := F) 2 none) := by
  change σ (blockPermEquiv (F := F) ρ (blockComp (F := F) 2 none)) = _
  rw [blockPermEquiv_blockComp_none]

lemma peirceSub_relabelLocal {A : Type v} [Ring A] [Algebra F A]
    (σ : BlockQuot F 2 →ₐ[F] A) (I : Ideal A) [I.IsTwoSided]
    (ρ : Equiv.Perm (Fin 2)) (p q : Option (Fin 2)) :
    peirceSub (F := F)
        (fun o : Option (Fin 2) => blockSectionRelabelLocal σ ρ (blockComp (F := F) 2 o))
        I p q =
      peirceSub (F := F)
        (fun o : Option (Fin 2) => σ (blockComp (F := F) 2 o)) I
        (Option.map ρ p) (Option.map ρ q) := by
  ext x
  cases p <;> cases q <;>
    simp only [peirceSub, Set.mem_setOf_eq, Option.map_none, Option.map_some,
      blockSectionRelabelLocal_blockComp_none, blockSectionRelabelLocal_blockComp_some]

lemma finrank_peirceSub_relabelLocal {A : Type v} [Ring A] [Algebra F A]
    (σ : BlockQuot F 2 →ₐ[F] A) (I : Ideal A) [I.IsTwoSided]
    (ρ : Equiv.Perm (Fin 2)) (p q : Option (Fin 2)) :
    Module.finrank F (peirceSub (F := F)
        (fun o : Option (Fin 2) => blockSectionRelabelLocal σ ρ (blockComp (F := F) 2 o))
        I p q) =
      Module.finrank F (peirceSub (F := F)
        (fun o : Option (Fin 2) => σ (blockComp (F := F) 2 o)) I
        (Option.map ρ p) (Option.map ρ q)) := by
  rw [peirceSub_relabelLocal]

/-- For `Fin 2`, every ordered pair of distinct coordinates is either
`(0,1)` or `(1,0)`. -/
lemma fin2_pair_cases {i j : Fin 2} (hij : i ≠ j) :
    (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) := by
  fin_cases i <;> fin_cases j <;> simp_all

/-- Field-field single corner of dimension two gives `M₂(F) × B_parallel(F)`. -/
theorem t2_bpar_of_section
    {A : Type v} [Ring A] [Algebra F A] [FiniteDimensional F A]
    (σ : BlockQuot F 2 →ₐ[F] A) (π : A →ₐ[F] BlockQuot F 2)
    (hπσ : ∀ b, π (σ b) = b)
    (hker : RingHom.ker (π : A →+* BlockQuot F 2) = Ring.jacobson A)
    (hdim : Module.finrank F A = 8)
    (hJ2 : Ring.jacobson A * Ring.jacobson A = ⊥)
    (hJdim : Module.finrank F (idealSubmoduleF (F := F) (Ring.jacobson A)) = 2)
    {i j : Fin 2} (hij : i ≠ j)
    (hcorner : Module.finrank F (peirceSub (F := F)
      (fun o : Option (Fin 2) => σ (blockComp (F := F) 2 o))
      (Ring.jacobson A) (some i) (some j)) = 2)
    (hzero : ∀ a b : Option (Fin 2), (a, b) ≠ (some i, some j) →
      Module.finrank F (peirceSub (F := F)
        (fun o : Option (Fin 2) => σ (blockComp (F := F) 2 o))
        (Ring.jacobson A) a b) = 0) :
    Nonempty (A ≃ₐ[F] (Matrix (Fin 2) (Fin 2) F × BParallel F)) := by
  classical
  let J : Ideal A := Ring.jacobson A
  rcases fin2_pair_cases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have he_mul : ∀ p q : Option (Fin 2),
        (fun o : Option (Fin 2) => σ (blockComp (F := F) 2 o)) p *
          (fun o : Option (Fin 2) => σ (blockComp (F := F) 2 o)) q =
          if p = q then
            (fun o : Option (Fin 2) => σ (blockComp (F := F) 2 o)) p else 0 := by
      intro p q
      dsimp only
      rw [← map_mul, blockComp_mul]
      split_ifs with h
      · rfl
      · exact map_zero σ
    have he_sum : ∑ p : Option (Fin 2),
        (fun o : Option (Fin 2) => σ (blockComp (F := F) 2 o)) p = 1 := by
      dsimp only
      rw [← map_sum, blockComp_sum, map_one]
    have hsub : idealSubmoduleF (F := F) J = peirceSub (F := F)
        (fun o : Option (Fin 2) => σ (blockComp (F := F) 2 o)) J
        (some 0) (some 1) := by
      apply idealSubmodule_eq_peirceSub_of_support_single (F := F) he_mul he_sum
      intro a b hab
      exact hzero a b hab
    exact t2_bpar_canonical_of_section (F := F) σ π hπσ hker hdim hJ2 hJdim hsub
  · let ρ : Equiv.Perm (Fin 2) := Equiv.swap 0 1
    let σ' : BlockQuot F 2 →ₐ[F] A := blockSectionRelabelLocal σ ρ
    let π' : A →ₐ[F] BlockQuot F 2 := blockQuotRelabelLocal π ρ
    have hπσ' : ∀ b, π' (σ' b) = b :=
      blockQuotRelabelLocal_blockSectionRelabelLocal π σ hπσ ρ
    have hker' : RingHom.ker (π' : A →+* BlockQuot F 2) = Ring.jacobson A := by
      rw [blockQuotRelabelLocal_ker (F := F) π ρ, hker]
    have hρ0 : ρ 0 = 1 := Equiv.swap_apply_left 0 1
    have hρ1 : ρ 1 = 0 := Equiv.swap_apply_right 0 1
    have hmap_to_one : ∀ x : Option (Fin 2),
        Option.map ρ x = some 1 ↔ x = some 0 := by
      intro x
      cases x with
      | none =>
        constructor
        · intro h; cases h
        · intro h; cases h
      | some k =>
        constructor
        · intro h
          have hk : ρ k = 1 := Option.some.inj h
          have hk0 : k = 0 := ρ.injective (hk.trans hρ0.symm)
          rw [hk0]
        · intro h
          rw [h]
          simp only [Option.map_some, hρ0]
    have hmap_to_zero : ∀ x : Option (Fin 2),
        Option.map ρ x = some 0 ↔ x = some 1 := by
      intro x
      cases x with
      | none =>
        constructor
        · intro h; cases h
        · intro h; cases h
      | some k =>
        constructor
        · intro h
          have hk : ρ k = 0 := Option.some.inj h
          have hk1 : k = 1 := ρ.injective (hk.trans hρ1.symm)
          rw [hk1]
        · intro h
          rw [h]
          simp only [Option.map_some, hρ1]
    have hsub : idealSubmoduleF (F := F) J = peirceSub (F := F)
        (fun o : Option (Fin 2) => σ' (blockComp (F := F) 2 o)) J
        (some 0) (some 1) := by
      have he_mul : ∀ p q : Option (Fin 2),
          (fun o : Option (Fin 2) => σ' (blockComp (F := F) 2 o)) p *
            (fun o : Option (Fin 2) => σ' (blockComp (F := F) 2 o)) q =
            if p = q then
              (fun o : Option (Fin 2) => σ' (blockComp (F := F) 2 o)) p else 0 := by
        intro p q
        dsimp only
        rw [← map_mul, blockComp_mul]
        split_ifs with h
        · rfl
        · exact map_zero σ'
      have he_sum : ∑ p : Option (Fin 2),
          (fun o : Option (Fin 2) => σ' (blockComp (F := F) 2 o)) p = 1 := by
        dsimp only
        rw [← map_sum, blockComp_sum, map_one]
      apply idealSubmodule_eq_peirceSub_of_support_single (F := F) he_mul he_sum
      intro a b hab
      rw [finrank_peirceSub_relabelLocal (F := F) σ J ρ]
      have hmaps : (Option.map ρ a, Option.map ρ b) ≠ (some 1, some 0) := by
        intro h
        have h1 : Option.map ρ a = some 1 := (Prod.ext_iff.mp h).1
        have h2 : Option.map ρ b = some 0 := (Prod.ext_iff.mp h).2
        exact hab (Prod.ext ((hmap_to_one a).mp h1) ((hmap_to_zero b).mp h2))
      exact hzero _ _ hmaps
    exact t2_bpar_canonical_of_section (F := F) σ' π' hπσ' hker' hdim hJ2 hJdim hsub

/-- Field-field two opposite corners of dimension one each give
`M₂(F) × A₄(F)`. -/
theorem t2_a4_of_section
    {A : Type v} [Ring A] [Algebra F A] [FiniteDimensional F A]
    (σ : BlockQuot F 2 →ₐ[F] A) (π : A →ₐ[F] BlockQuot F 2)
    (hπσ : ∀ b, π (σ b) = b)
    (hker : RingHom.ker (π : A →+* BlockQuot F 2) = Ring.jacobson A)
    (hdim : Module.finrank F A = 8)
    (hJ2 : Ring.jacobson A * Ring.jacobson A = ⊥)
    (hJdim : Module.finrank F (idealSubmoduleF (F := F) (Ring.jacobson A)) = 2)
    {i j : Fin 2} (hij : i ≠ j)
    (h01 : Module.finrank F (peirceSub (F := F)
      (fun o : Option (Fin 2) => σ (blockComp (F := F) 2 o))
      (Ring.jacobson A) (some i) (some j)) = 1)
    (h10 : Module.finrank F (peirceSub (F := F)
      (fun o : Option (Fin 2) => σ (blockComp (F := F) 2 o))
      (Ring.jacobson A) (some j) (some i)) = 1)
    (hzero : ∀ a b : Option (Fin 2),
      (a, b) ≠ (some i, some j) → (a, b) ≠ (some j, some i) →
      Module.finrank F (peirceSub (F := F)
        (fun o : Option (Fin 2) => σ (blockComp (F := F) 2 o))
        (Ring.jacobson A) a b) = 0) :
    Nonempty (A ≃ₐ[F] (Matrix (Fin 2) (Fin 2) F × A4 F)) := by
  classical
  let J : Ideal A := Ring.jacobson A
  rcases fin2_pair_cases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have hsupp : ∀ z ∈ J,
        σ (blockComp (F := F) 2 (some 0)) * z * σ (blockComp (F := F) 2 (some 1)) +
          σ (blockComp (F := F) 2 (some 1)) * z * σ (blockComp (F := F) 2 (some 0)) = z := by
      intro z hz
      exact hsupp_two_canonical (F := F) σ J hzero ⟨z, hz⟩
    exact t2_a4_canonical_of_section (F := F) σ π hπσ hker hdim hJ2 hJdim
      h01 h10 hsupp
  · let ρ : Equiv.Perm (Fin 2) := Equiv.swap 0 1
    let σ' : BlockQuot F 2 →ₐ[F] A := blockSectionRelabelLocal σ ρ
    let π' : A →ₐ[F] BlockQuot F 2 := blockQuotRelabelLocal π ρ
    have hπσ' : ∀ b, π' (σ' b) = b :=
      blockQuotRelabelLocal_blockSectionRelabelLocal π σ hπσ ρ
    have hker' : RingHom.ker (π' : A →+* BlockQuot F 2) = Ring.jacobson A := by
      rw [blockQuotRelabelLocal_ker (F := F) π ρ, hker]
    have hρ0 : ρ 0 = 1 := Equiv.swap_apply_left 0 1
    have hρ1 : ρ 1 = 0 := Equiv.swap_apply_right 0 1
    have hmap_to_one : ∀ x : Option (Fin 2),
        Option.map ρ x = some 1 ↔ x = some 0 := by
      intro x
      cases x with
      | none =>
        constructor
        · intro h; cases h
        · intro h; cases h
      | some k =>
        constructor
        · intro h
          have hk : ρ k = 1 := Option.some.inj h
          have hk0 : k = 0 := ρ.injective (hk.trans hρ0.symm)
          rw [hk0]
        · intro h
          rw [h]
          simp only [Option.map_some, hρ0]
    have hmap_to_zero : ∀ x : Option (Fin 2),
        Option.map ρ x = some 0 ↔ x = some 1 := by
      intro x
      cases x with
      | none =>
        constructor
        · intro h; cases h
        · intro h; cases h
      | some k =>
        constructor
        · intro h
          have hk : ρ k = 0 := Option.some.inj h
          have hk1 : k = 1 := ρ.injective (hk.trans hρ1.symm)
          rw [hk1]
        · intro h
          rw [h]
          simp only [Option.map_some, hρ1]
    have h01' : Module.finrank F (peirceSub (F := F)
        (fun o : Option (Fin 2) => σ' (blockComp (F := F) 2 o))
        J (some 0) (some 1)) = 1 := by
      rw [finrank_peirceSub_relabelLocal (F := F) σ J ρ]
      dsimp only [J]
      rw [show Option.map ρ (some 0) = some 1 from by
            simp only [Option.map_some, hρ0],
        show Option.map ρ (some 1) = some 0 from by
            simp only [Option.map_some, hρ1]]
      exact h01
    have h10' : Module.finrank F (peirceSub (F := F)
        (fun o : Option (Fin 2) => σ' (blockComp (F := F) 2 o))
        J (some 1) (some 0)) = 1 := by
      rw [finrank_peirceSub_relabelLocal (F := F) σ J ρ]
      dsimp only [J]
      rw [show Option.map ρ (some 1) = some 0 from by
            simp only [Option.map_some, hρ1],
        show Option.map ρ (some 0) = some 1 from by
            simp only [Option.map_some, hρ0]]
      exact h10
    have hzero' : ∀ a b : Option (Fin 2),
        (a, b) ≠ (some 0, some 1) → (a, b) ≠ (some 1, some 0) →
        Module.finrank F (peirceSub (F := F)
          (fun o : Option (Fin 2) => σ' (blockComp (F := F) 2 o)) J a b) = 0 := by
      intro a b hab0 hab1
      rw [finrank_peirceSub_relabelLocal (F := F) σ J ρ]
      apply hzero
      · intro h
        apply hab0
        have h1 : Option.map ρ a = some 1 := (Prod.ext_iff.mp h).1
        have h2 : Option.map ρ b = some 0 := (Prod.ext_iff.mp h).2
        exact Prod.ext ((hmap_to_one a).mp h1) ((hmap_to_zero b).mp h2)
      · intro h
        apply hab1
        have h1 : Option.map ρ a = some 0 := (Prod.ext_iff.mp h).1
        have h2 : Option.map ρ b = some 1 := (Prod.ext_iff.mp h).2
        exact Prod.ext ((hmap_to_zero a).mp h1) ((hmap_to_one b).mp h2)
    have hsupp' : ∀ z ∈ J,
        σ' (blockComp (F := F) 2 (some 0)) * z *
            σ' (blockComp (F := F) 2 (some 1)) +
          σ' (blockComp (F := F) 2 (some 1)) * z *
            σ' (blockComp (F := F) 2 (some 0)) = z := by
      intro z hz
      exact hsupp_two_canonical (F := F) σ' J hzero' ⟨z, hz⟩
    exact t2_a4_canonical_of_section (F := F) σ' π' hπσ' hker' hdim hJ2 hJdim
      h01' h10' hsupp'

/-- Mixed `none → some i` branch: `TriM2 F × F`. -/
theorem t2_triM2_of_section
    {A : Type v} [Ring A] [Algebra F A] [FiniteDimensional F A]
    (σ : BlockQuot F 2 →ₐ[F] A) (π : A →ₐ[F] BlockQuot F 2)
    (hπσ : ∀ b, π (σ b) = b)
    (hker : RingHom.ker (π : A →+* BlockQuot F 2) = Ring.jacobson A)
    (hdim : Module.finrank F A = 8)
    (hJ2 : Ring.jacobson A * Ring.jacobson A = ⊥)
    (hJdim : Module.finrank F (idealSubmoduleF (F := F) (Ring.jacobson A)) = 2)
    {i : Fin 2}
    (hcorner : Module.finrank F (peirceSub (F := F)
      (fun o : Option (Fin 2) => σ (blockComp (F := F) 2 o))
      (Ring.jacobson A) none (some i)) = 2)
    (hzero : ∀ a b : Option (Fin 2), (a, b) ≠ (none, some i) →
      Module.finrank F (peirceSub (F := F)
        (fun o : Option (Fin 2) => σ (blockComp (F := F) 2 o))
        (Ring.jacobson A) a b) = 0) :
    Nonempty (A ≃ₐ[F] (Dim8BlockModels.TriM2 F × F)) := by
  classical
  let J : Ideal A := Ring.jacobson A
  let e : Option (Fin 2) → A := fun o => σ (blockComp (F := F) 2 o)
  have he_mul : ∀ p q : Option (Fin 2), e p * e q = if p = q then e p else 0 := by
    intro p q
    dsimp only [e]
    rw [← map_mul, blockComp_mul]
    split_ifs with h
    · rfl
    · exact map_zero σ
  have he_sum : ∑ p : Option (Fin 2), e p = 1 := by
    dsimp only [e]
    rw [← map_sum, blockComp_sum, map_one]
  have hsub : idealSubmoduleF (F := F) J = peirceSub (F := F) e J none (some i) := by
    apply idealSubmodule_eq_peirceSub_of_support_single (F := F) he_mul he_sum
    intro a b hab
    exact hzero a b hab
  exact triM2_of_section_cross (F := F) σ π hπσ J hker hJ2 hdim hJdim i hsub


/-! ## The opposite mixed model `TriM2OpExt` and its Table 3.1 row -/

/-- The opposite mixed model is two-sided zero product determined. -/
theorem triM2OpExt_isTwoSidedZPDAlgebra :
    IsTwoSidedZPDAlgebra (K := F) (A := TriM2OpExt F) := by
  have hR2 : IsTwoSidedZPDAlgebra (K := F) (A := BlockQuot F 2) :=
    blockQuot_isTwoSidedZPDAlgebra (F := F) 2
  refine isTwoSidedZPDAlgebra_trivSqZeroExt_of_mixed_pair
    (F := F) (R := BlockQuot F 2) (M := Fin 2 → F) hR2
    (blockComp (F := F) 2) ?_ ?_ ?_ ?_
  · exact blockComp_sum (F := F) 2
  · intro i j
    exact blockComp_mul (F := F) 2 i j
  · intro i j hij r
    exact blockComp_cross_zero (F := F) hij r
  · intro o m
    cases o with
    | none =>
      rw [opExt_left_smul]
      have h0 : (blockComp (F := F) 2 none).2 0 = 0 := rfl
      rw [h0, zero_smul]
    | some k =>
      by_cases hk : k = 0
      · subst hk
        rw [opExt_left_smul, opExt_right_smul]
        have h1 : (blockComp (F := F) 2 (some 0)).2 0 = 1 := rfl
        have hm : (MulOpposite.unop (MulOpposite.op
            (blockComp (F := F) 2 (some 0)))).1 = 0 := rfl
        rw [h1, hm, Matrix.transpose_zero, zero_smul, one_smul]
      · have hk1 : k = 1 := by
          fin_cases k
          · exact absurd rfl hk
          · rfl
        subst hk1
        rw [opExt_left_smul]
        have h0 : (blockComp (F := F) 2 (some 1)).2 0 = 0 := rfl
        rw [h0, zero_smul]

/-- For the opposite mixed model the bimodule commutator subspace is the full
radical layer. -/
lemma triM2OpExt_bimoduleCommutatorSubspace_eq_top :
    bimoduleCommutatorSubspace F (BlockQuot F 2) (Fin 2 → F) = ⊤ := by
  apply top_unique
  intro m _
  have h := mem_bimoduleCommutatorSubspace (F := F)
    (blockComp (F := F) 2 (some 0)) m
  have hm_eq : (blockComp (F := F) 2 (some 0)) • m -
      MulOpposite.op (blockComp (F := F) 2 (some 0)) • m = m := by
    rw [opExt_left_smul, opExt_right_smul]
    have h1 : (blockComp (F := F) 2 (some 0)).2 0 = 1 := rfl
    have hm : (MulOpposite.unop (MulOpposite.op
        (blockComp (F := F) 2 (some 0)))).1 = 0 := rfl
    rw [h1, hm, Matrix.transpose_zero, zero_smul, one_smul, sub_zero]
  rw [← hm_eq]
  exact h

/-- The opposite mixed model has commutator dimension five. -/
lemma finrank_commutator_triM2OpExt :
    Module.finrank F (ZpdPaper.commutatorSubspace F (TriM2OpExt F)) = 5 := by
  rw [finrank_commutatorSubspace_trivSqZeroExt_of_top
    triM2OpExt_bimoduleCommutatorSubspace_eq_top]
  have hc : Module.finrank F (ZpdPaper.commutatorSubspace F (BlockQuot F 2)) = 3 := by
    change Module.finrank F (ZpdPaper.commutatorSubspace F
      (Matrix (Fin 2) (Fin 2) F × (Fin 2 → F))) = 3
    rw [finrank_commutatorSubspace_prod,
      PaperDim8.finrank_commutator_matrix2_field,
      finrank_commutatorSubspace_of_commutative]
  rw [hc, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]

/-- Table 3.1, opposite mixed row: rank `T = 13` and `dim ker T = 51`. -/
theorem triM2OpExt_rank_data :
    Module.finrank F (LinearMap.range (ZpdPaper.TA F (TriM2OpExt F))) = 13 ∧
      Module.finrank F (LinearMap.ker (ZpdPaper.TA F (TriM2OpExt F))) = 51 := by
  have h := ZpdPaper.lem_rank_identity (F := F) (A := TriM2OpExt F)
  rw [finrank_triM2OpExt, finrank_commutator_triM2OpExt] at h
  norm_num at h
  exact h

/-- Table 3.1, opposite mixed row: `dim W₀ = 51`. -/
theorem triM2OpExt_finrank_W0 :
    Module.finrank F (ZpdPaper.W0 F (TriM2OpExt F)) = 51 := by
  have hW : ZpdPaper.W0 F (TriM2OpExt F) =
      LinearMap.ker (ZpdPaper.TA F (TriM2OpExt F)) :=
    ZpdPaper.lem_two_sided_criterion.mp triM2OpExt_isTwoSidedZPDAlgebra
  rw [hW, triM2OpExt_rank_data.2]

/-- Combined Table 3.1 data for the opposite mixed model. -/
theorem triM2OpExt_table_data :
    Module.finrank F (LinearMap.range (ZpdPaper.TA F (TriM2OpExt F))) = 13 ∧
      Module.finrank F (LinearMap.ker (ZpdPaper.TA F (TriM2OpExt F))) = 51 ∧
      Module.finrank F (ZpdPaper.W0 F (TriM2OpExt F)) = 51 :=
  ⟨triM2OpExt_rank_data.1, triM2OpExt_rank_data.2, triM2OpExt_finrank_W0⟩

/-- Mixed `some i → none` branch: the opposite mixed model `TriM2OpExt F`. -/
theorem t2_triM2OpExt_of_section
    {A : Type v} [Ring A] [Algebra F A] [FiniteDimensional F A]
    (σ : BlockQuot F 2 →ₐ[F] A) (π : A →ₐ[F] BlockQuot F 2)
    (hπσ : ∀ b, π (σ b) = b)
    (hker : RingHom.ker (π : A →+* BlockQuot F 2) = Ring.jacobson A)
    (hdim : Module.finrank F A = 8)
    (hJ2 : Ring.jacobson A * Ring.jacobson A = ⊥)
    (hJdim : Module.finrank F (idealSubmoduleF (F := F) (Ring.jacobson A)) = 2)
    {i : Fin 2}
    (hcorner : Module.finrank F (peirceSub (F := F)
      (fun o : Option (Fin 2) => σ (blockComp (F := F) 2 o))
      (Ring.jacobson A) (some i) none) = 2)
    (hzero : ∀ a b : Option (Fin 2), (a, b) ≠ (some i, none) →
      Module.finrank F (peirceSub (F := F)
        (fun o : Option (Fin 2) => σ (blockComp (F := F) 2 o))
        (Ring.jacobson A) a b) = 0) :
    Nonempty (A ≃ₐ[F] TriM2OpExt F) := by
  classical
  let J : Ideal A := Ring.jacobson A
  by_cases hi : i = 0
  · subst hi
    let e : Option (Fin 2) → A := fun o => σ (blockComp (F := F) 2 o)
    have he_mul : ∀ p q : Option (Fin 2), e p * e q = if p = q then e p else 0 := by
      intro p q
      dsimp only [e]
      rw [← map_mul, blockComp_mul]
      split_ifs with h
      · rfl
      · exact map_zero σ
    have he_sum : ∑ p : Option (Fin 2), e p = 1 := by
      dsimp only [e]
      rw [← map_sum, blockComp_sum, map_one]
    have hsub : idealSubmoduleF (F := F) J = peirceSub (F := F) e J (some 0) none := by
      apply idealSubmodule_eq_peirceSub_of_support_single (F := F) he_mul he_sum
      intro a b hab
      exact hzero a b hab
    exact triM2OpExt_of_section_cross_zero (F := F) σ π hπσ J hker hJ2 hJdim hsub
  · have hi1 : i = 1 := by
      fin_cases i
      · exact absurd rfl hi
      · rfl
    subst hi1
    let ρ : Equiv.Perm (Fin 2) := Equiv.swap 0 1
    let σ' : BlockQuot F 2 →ₐ[F] A := blockSectionRelabelLocal σ ρ
    let π' : A →ₐ[F] BlockQuot F 2 := blockQuotRelabelLocal π ρ
    have hπσ' : ∀ b, π' (σ' b) = b :=
      blockQuotRelabelLocal_blockSectionRelabelLocal π σ hπσ ρ
    have hker' : RingHom.ker (π' : A →+* BlockQuot F 2) = Ring.jacobson A := by
      rw [blockQuotRelabelLocal_ker (F := F) π ρ, hker]
    have hρ0 : ρ 0 = 1 := Equiv.swap_apply_left 0 1
    have hsub : idealSubmoduleF (F := F) J = peirceSub (F := F)
        (fun o : Option (Fin 2) => σ' (blockComp (F := F) 2 o)) J
        (some 0) none := by
      have he_mul : ∀ p q : Option (Fin 2),
          (fun o : Option (Fin 2) => σ' (blockComp (F := F) 2 o)) p *
            (fun o : Option (Fin 2) => σ' (blockComp (F := F) 2 o)) q =
            if p = q then
              (fun o : Option (Fin 2) => σ' (blockComp (F := F) 2 o)) p else 0 := by
        intro p q
        dsimp only
        rw [← map_mul, blockComp_mul]
        split_ifs with h
        · rfl
        · exact map_zero σ'
      have he_sum : ∑ p : Option (Fin 2),
          (fun o : Option (Fin 2) => σ' (blockComp (F := F) 2 o)) p = 1 := by
        dsimp only
        rw [← map_sum, blockComp_sum, map_one]
      apply idealSubmodule_eq_peirceSub_of_support_single (F := F) he_mul he_sum
      intro a b hab
      rw [finrank_peirceSub_relabelLocal (F := F) σ J ρ]
      have hmaps : (Option.map ρ a, Option.map ρ b) ≠ (some 1, none) := by
        intro h
        apply hab
        have h1 : Option.map ρ a = some 1 := (Prod.ext_iff.mp h).1
        have h2 : Option.map ρ b = none := (Prod.ext_iff.mp h).2
        have ha : a = some 0 := by
          cases a with
          | none => cases h1
          | some k =>
            have hk : ρ k = 1 := Option.some.inj h1
            have hk0 : k = 0 := ρ.injective (hk.trans hρ0.symm)
            rw [hk0]
        have hb : b = none := by
          cases b with
          | none => rfl
          | some k => cases h2
        rw [ha, hb]
      exact hzero _ _ hmaps
    exact triM2OpExt_of_section_cross_zero (F := F) σ' π' hπσ' J hker' hJ2 hJdim hsub

end
end Dim8T2Classification
end Zpd
