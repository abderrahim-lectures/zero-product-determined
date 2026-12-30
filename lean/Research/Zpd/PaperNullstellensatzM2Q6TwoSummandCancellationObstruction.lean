import Research.Zpd.PaperNullstellensatzM2Q6TransportedColorCancellation
import Research.Zpd.PaperNullstellensatzM2StaircaseBlocks
import Research.Zpd.PaperNullstellensatzM2TopStratum

/-!
# A two-summand `V/R` cancellation obstruction at `q = 6`

This module constructs two actual transported blocks, one containing `V`
and the other containing `(T ∪ V)ᶜ`.  The second staircase subgroup has
exactly two elements.  Source coefficients are chosen so that both individual
residual terms are nonzero but their full double-coset sum is zero.  Each
block is pure in its own non-root color.  The model is scoped coefficient
data, not a global `PartitionProp` model and not a counterexample to the paper.
-/

open scoped BigOperators
open Classical

namespace Zpd.PaperM2.Q6TwoSummandCancellationObstruction

open Zpd.PaperM2.PartitionKernel
open Zpd.PaperM2.GroupAlgebra
open Zpd.PaperM2.CubeFiltration
open Zpd.PaperM2.Q6TransportedCertificate
open Zpd.PaperM2.Q6TransportedColorCancellation
open Zpd.PaperM2.StaircasePencil

universe u
variable {F : Type u} [Field F]

/-- The second retained-label set.  Its two omitted labels are adjacent at
the end of the identity word. -/
def cancelB : Finset (Fin 12) := {0, 1, 2, 3, 4, 5, 6, 7, 8, 9}

/-- The first retained-label set, of cardinality seven. -/
def cancelU : Finset (Fin 12) := {0, 1, 2, 3, 4, 5, 10}

/-- The root color class in the explicit tripartition. -/
def cancelT : Finset (Fin 12) := {6, 7, 8, 9}

/-- The first non-root color class in the explicit tripartition. -/
def cancelV : Finset (Fin 12) := {0, 1, 2, 10}

/-- The nontrivial label transposition in the second block subgroup. -/
def cancelK : Equiv.Perm (Fin 12) := Equiv.swap 10 11

/-- Membership in `cancelB` is exactly exclusion of the last two labels. -/
theorem mem_cancelB_iff (x : Fin 12) : x ∈ cancelB ↔ x ≠ 10 ∧ x ≠ 11 := by
  fin_cases x <;> exact of_decide_eq_true rfl

/-- A retained `cancelB` label has numerical value below ten. -/
theorem val_lt_ten_of_mem_cancelB {x : Fin 12} (hx : x ∈ cancelB) : x.val < 10 := by
  have hne := (mem_cancelB_iff x).mp hx
  fin_cases x <;>
    first
    | exact of_decide_eq_true rfl
    | exact (hne.1 rfl).elim
    | exact (hne.2 rfl).elim

/-- An omitted `cancelB` label is one of the last two labels. -/
theorem eq_ten_or_eleven_of_not_mem_cancelB {x : Fin 12}
    (hx : x ∉ cancelB) : x = 10 ∨ x = 11 := by
  by_cases hx10 : x = 10
  · exact Or.inl hx10
  · right
    by_contra hx11
    exact hx ((mem_cancelB_iff x).mpr ⟨hx10, hx11⟩)

/-- The two omitted labels are not retained. -/
theorem ten_not_mem_cancelB : (10 : Fin 12) ∉ cancelB := by
  exact of_decide_eq_false rfl

/-- The second omitted label is not retained. -/
theorem eleven_not_mem_cancelB : (11 : Fin 12) ∉ cancelB := by
  exact of_decide_eq_false rfl

/-- The second retained set has ten labels. -/
theorem cancelB_card : cancelB.card = 10 := by
  exact of_decide_eq_true rfl

/-- Both omitted labels have ten retained labels before them in the identity
word. -/
theorem before_cancelB_one_ten :
    before cancelB (1 : Equiv.Perm (Fin 12)) 10 = 10 := by
  exact of_decide_eq_true rfl

/-- The same gap count at the second omitted label. -/
theorem before_cancelB_one_eleven :
    before cancelB (1 : Equiv.Perm (Fin 12)) 11 = 10 := by
  exact of_decide_eq_true rfl

/-- The transposition is in the second staircase block. -/
theorem cancelK_sameBlock : SameBlock cancelB 1 cancelK := by
  unfold SameBlock before cancelB cancelK
  exact of_decide_eq_true rfl

/-- The transposition belongs to the second block subgroup. -/
theorem cancelK_mem_blockSubgroup : cancelK ∈ blockSubgroup cancelB 1 := by
  apply (mem_blockSubgroup_iff cancelB 1 cancelK).mpr
  simpa only [one_mul] using cancelK_sameBlock

/-- The transposition is involutive. -/
theorem cancelK_mul_cancelK : cancelK * cancelK = 1 := by
  exact Equiv.swap_mul_self 10 11

/-- A word in the explicit second block with `10` before `11` is the identity.
All retained labels keep their identity order, and the two gap equations put
both omitted labels after every retained label. -/
theorem eq_one_of_sameBlock_cancelB_of_order {η : Equiv.Perm (Fin 12)}
    (hblock : SameBlock cancelB 1 η)
    (horder : (η.symm 10).val < (η.symm 11).val) : η = 1 := by
  have htenRaw := hblock.2 10 ten_not_mem_cancelB
  have helevenRaw := hblock.2 11 eleven_not_mem_cancelB
  rw [before_cancelB_one_ten] at htenRaw
  rw [before_cancelB_one_eleven] at helevenRaw
  have hten : before cancelB η 10 = 10 := htenRaw.symm
  have heleven : before cancelB η 11 = 10 := helevenRaw.symm
  have hretainedTen : ∀ x ∈ cancelB,
      (η.symm x).val < (η.symm 10).val := by
    intro x hx
    apply (lt_iff_before_lt (U := cancelB) (σ := η) hx ten_not_mem_cancelB).mpr
    have hrank := before_lt_card_of_mem (σ := η) hx
    rw [hten, ← cancelB_card]
    exact hrank
  have hretainedEleven : ∀ x ∈ cancelB,
      (η.symm x).val < (η.symm 11).val := by
    intro x hx
    apply (lt_iff_before_lt (U := cancelB) (σ := η) hx eleven_not_mem_cancelB).mpr
    have hrank := before_lt_card_of_mem (σ := η) hx
    rw [heleven, ← cancelB_card]
    exact hrank
  apply perm_eq_of_lt_iff
  intro y x
  by_cases hy : y ∈ cancelB <;> by_cases hx : x ∈ cancelB
  · exact (hblock.1 y hy x hx).symm
  · rcases eq_ten_or_eleven_of_not_mem_cancelB hx with rfl | rfl
    · change (η.symm y).val < (η.symm 10).val ↔ y.val < 10
      exact iff_of_true (hretainedTen y hy) (val_lt_ten_of_mem_cancelB hy)
    · change (η.symm y).val < (η.symm 11).val ↔ y.val < 11
      have hyval := val_lt_ten_of_mem_cancelB hy
      have hyeleven : y.val < 11 := Nat.lt_succ_of_lt hyval
      exact iff_of_true (hretainedEleven y hy) hyeleven
  · rcases eq_ten_or_eleven_of_not_mem_cancelB hy with rfl | rfl
    · change (η.symm 10).val < (η.symm x).val ↔ 10 < x.val
      have hxpos := hretainedTen x hx
      have hxval := val_lt_ten_of_mem_cancelB hx
      have hleft : ¬ (η.symm 10).val < (η.symm x).val :=
        Nat.not_lt_of_ge (Nat.le_of_lt hxpos)
      have hright : ¬ (10 : ℕ) < x.val :=
        Nat.not_lt_of_ge (Nat.le_of_lt hxval)
      exact iff_of_false hleft hright
    · change (η.symm 11).val < (η.symm x).val ↔ 11 < x.val
      have hxpos := hretainedEleven x hx
      have hxval := val_lt_ten_of_mem_cancelB hx
      have hleft : ¬ (η.symm 11).val < (η.symm x).val :=
        Nat.not_lt_of_ge (Nat.le_of_lt hxpos)
      have hxleEleven : x.val ≤ 11 :=
        Nat.le_trans (Nat.le_of_lt hxval) (Nat.le_succ 10)
      have hright : ¬ (11 : ℕ) < x.val := Nat.not_lt_of_ge hxleEleven
      exact iff_of_false hleft hright
  · rcases eq_ten_or_eleven_of_not_mem_cancelB hy with rfl | rfl
    · rcases eq_ten_or_eleven_of_not_mem_cancelB hx with rfl | rfl
      · exact iff_of_false (Nat.lt_irrefl _) (Nat.lt_irrefl _)
      · change (η.symm 10).val < (η.symm 11).val ↔ 10 < 11
        exact iff_of_true horder (of_decide_eq_true rfl)
    · rcases eq_ten_or_eleven_of_not_mem_cancelB hx with rfl | rfl
      · change (η.symm 11).val < (η.symm 10).val ↔ 11 < 10
        have hleft : ¬ (η.symm 11).val < (η.symm 10).val :=
          Nat.not_lt_of_ge (Nat.le_of_lt horder)
        exact iff_of_false hleft (of_decide_eq_false rfl)
      · exact iff_of_false (Nat.lt_irrefl _) (Nat.lt_irrefl _)

/-- **Exact second-subgroup classification.**  Reversing the order of the two
omitted labels is the only nontrivial possibility. -/
theorem eq_one_or_cancelK_of_mem_blockSubgroup {η : Equiv.Perm (Fin 12)}
    (hη : η ∈ blockSubgroup cancelB 1) : η = 1 ∨ η = cancelK := by
  have hblockRaw := (mem_blockSubgroup_iff cancelB 1 η).mp hη
  have hblock : SameBlock cancelB 1 η := by
    simpa only [one_mul] using hblockRaw
  by_cases horder : (η.symm 10).val < (η.symm 11).val
  · exact Or.inl (eq_one_of_sameBlock_cancelB_of_order hblock horder)
  · right
    have hθmem : cancelK * η ∈ blockSubgroup cancelB 1 :=
      mul_mem cancelK_mem_blockSubgroup hη
    have hθblockRaw := (mem_blockSubgroup_iff cancelB 1 (cancelK * η)).mp hθmem
    have hθblock : SameBlock cancelB 1 (cancelK * η) := by
      simpa only [one_mul] using hθblockRaw
    have hposNe : η.symm 10 ≠ η.symm 11 := by
      intro heq
      have hlabels : (10 : Fin 12) = 11 := η.symm.injective heq
      exact of_decide_eq_false rfl hlabels
    have hreverse : (η.symm 11).val < (η.symm 10).val := by
      rcases lt_trichotomy (η.symm 10).val (η.symm 11).val with hlt | heq | hgt
      · exact (horder hlt).elim
      · exact (hposNe (Fin.ext heq)).elim
      · exact hgt
    have hθorder : ((cancelK * η).symm 10).val <
        ((cancelK * η).symm 11).val := by
      change (((cancelK * η)⁻¹) 10).val < (((cancelK * η)⁻¹) 11).val
      rw [mul_inv_rev, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
      change (η.symm (cancelK⁻¹ 10)).val < (η.symm (cancelK⁻¹ 11)).val
      have hKinv : cancelK⁻¹ = cancelK := Equiv.swap_inv 10 11
      rw [hKinv]
      change (η.symm (cancelK 10)).val < (η.symm (cancelK 11)).val
      rw [show cancelK 10 = 11 from Equiv.swap_apply_left 10 11,
        show cancelK 11 = 10 from Equiv.swap_apply_right 10 11]
      exact hreverse
    have hθone : cancelK * η = 1 :=
      eq_one_of_sameBlock_cancelB_of_order hθblock hθorder
    calc
      η = 1 * η := by group
      _ = (cancelK * cancelK) * η := by rw [cancelK_mul_cancelK]
      _ = cancelK * (cancelK * η) := by group
      _ = cancelK * 1 := by rw [hθone]
      _ = cancelK := by group

/-- The second block subgroup is literally the displayed two-element set. -/
theorem blockSubgroup_cancelB_eq_pair :
    (Finset.univ : Finset (blockSubgroup cancelB 1)) =
      {1, ⟨cancelK, cancelK_mem_blockSubgroup⟩} := by
  ext η
  simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro _hη
    rcases eq_one_or_cancelK_of_mem_blockSubgroup η.property with heq | heq
    · exact Or.inl (Subtype.ext heq)
    · exact Or.inr (Subtype.ext heq)
  · intro _hη
    trivial

/-- The two subtype elements are distinct. -/
theorem one_ne_cancelK_subtype :
    (1 : blockSubgroup cancelB 1) ≠ ⟨cancelK, cancelK_mem_blockSubgroup⟩ := by
  intro heq
  have hword : (1 : Equiv.Perm (Fin 12)) = cancelK := congrArg Subtype.val heq
  have hvalue := congrArg (fun σ : Equiv.Perm (Fin 12) => σ 10) hword
  change (10 : Fin 12) = 11 at hvalue
  exact of_decide_eq_false rfl hvalue

/-- The complementary second non-root class is explicit. -/
def cancelR : Finset (Fin 12) := {3, 4, 5, 11}

/-- The explicit classes satisfy the canonical complement relation. -/
theorem cancelR_eq_compl : (cancelT ∪ cancelV)ᶜ = cancelR := by
  exact of_decide_eq_true rfl

/-- Transporting `cancelU` by the transposition replaces `10` by `11`. -/
theorem cancelU_image_cancelK :
    cancelU.image cancelK = {0, 1, 2, 3, 4, 5, 11} := by
  exact of_decide_eq_true rfl

/-- The first retained set is allowed at depth eight. -/
theorem cancelU_card : cancelU.card = 7 := by
  exact of_decide_eq_true rfl

/-- The transposition changes the first staircase block. -/
theorem not_sameBlock_cancelU_one_cancelK : ¬ SameBlock cancelU 1 cancelK := by
  unfold SameBlock before cancelU cancelK
  exact of_decide_eq_false rfl

/-- The transposition is not the identity permutation. -/
theorem cancelK_ne_one : cancelK ≠ 1 := by
  intro heq
  have hvalue := congrArg (fun σ : Equiv.Perm (Fin 12) => σ 10) heq
  change (11 : Fin 12) = 10 at hvalue
  exact of_decide_eq_false rfl hvalue

/-- Source coefficients supported on the two subgroup evaluation words. -/
noncomputable def cancelAlpha (lamT lamV lamR : F)
    (τ : Equiv.Perm (Fin 12)) : F :=
  if τ = 1 then lamR - lamT else if τ = cancelK then -(lamV - lamT) else 0

/-- Target coefficients with ratio `lamV` on the first word and ratio `lamR`
on the second. -/
noncomputable def cancelBeta (lamT lamV lamR : F)
    (τ : Equiv.Perm (Fin 12)) : F :=
  if τ = 1 then lamV * (lamR - lamT)
    else if τ = cancelK then lamR * (-(lamV - lamT)) else 0

/-- Support bound for the source model. -/
theorem cancelAlpha_support (lamT lamV lamR : F)
    (τ : Equiv.Perm (Fin 12)) (hτ : cancelAlpha lamT lamV lamR τ ≠ 0) :
    τ = 1 ∨ τ = cancelK := by
  by_cases hone : τ = 1
  · exact Or.inl hone
  · by_cases hK : τ = cancelK
    · exact Or.inr hK
    · unfold cancelAlpha at hτ
      rw [ite_eq_right hone, ite_eq_right hK] at hτ
      exact (hτ rfl).elim

/-- Support bound for the target model. -/
theorem cancelBeta_support (lamT lamV lamR : F)
    (τ : Equiv.Perm (Fin 12)) (hτ : cancelBeta lamT lamV lamR τ ≠ 0) :
    τ = 1 ∨ τ = cancelK := by
  by_cases hone : τ = 1
  · exact Or.inl hone
  · by_cases hK : τ = cancelK
    · exact Or.inr hK
    · unfold cancelBeta at hτ
      rw [ite_eq_right hone, ite_eq_right hK] at hτ
      exact (hτ rfl).elim

/-- The first source block sum is its first supported coefficient. -/
theorem partSum_cancelAlpha_one (lamT lamV lamR : F) :
    partSum (cancelAlpha lamT lamV lamR) cancelU 1 = lamR - lamT := by
  rw [partSum_eq_base_of_support_unique]
  · unfold cancelAlpha
    rw [ite_eq_left rfl]
  · intro σ hblock hα
    rcases cancelAlpha_support lamT lamV lamR σ hα with rfl | rfl
    · rfl
    · exact (not_sameBlock_cancelU_one_cancelK hblock).elim

/-- The second source block sum is its second supported coefficient. -/
theorem partSum_cancelAlpha_cancelK (lamT lamV lamR : F) :
    partSum (cancelAlpha lamT lamV lamR) (cancelU.image cancelK) cancelK =
      -(lamV - lamT) := by
  rw [partSum_eq_base_of_support_unique]
  · unfold cancelAlpha
    rw [ite_eq_right cancelK_ne_one, ite_eq_left rfl]
  · intro σ hblock hα
    rcases cancelAlpha_support lamT lamV lamR σ hα with rfl | rfl
    · exfalso
      have hrel := Zpd.PaperM2.SeparatorTransport.sameBlock_relabel cancelK hblock
      have hKsymm : cancelK.symm = cancelK := Equiv.symm_swap 10 11
      have himage : (cancelU.image cancelK).image cancelK = cancelU := by
        have h := Zpd.PaperM2.SeparatorTransport.image_image_symm cancelK cancelU
        rw [hKsymm] at h
        exact h
      have hKone : cancelK * (1 : Equiv.Perm (Fin 12)) = cancelK := by group
      rw [himage, cancelK_mul_cancelK, hKone] at hrel
      exact not_sameBlock_cancelU_one_cancelK hrel
    · rfl

/-- The first target block sum has the `lamV` ratio. -/
theorem partSum_cancelBeta_one (lamT lamV lamR : F) :
    partSum (cancelBeta lamT lamV lamR) cancelU 1 = lamV * (lamR - lamT) := by
  rw [partSum_eq_base_of_support_unique]
  · unfold cancelBeta
    rw [ite_eq_left rfl]
  · intro σ hblock hβ
    rcases cancelBeta_support lamT lamV lamR σ hβ with rfl | rfl
    · rfl
    · exact (not_sameBlock_cancelU_one_cancelK hblock).elim

/-- The second target block sum has the `lamR` ratio. -/
theorem partSum_cancelBeta_cancelK (lamT lamV lamR : F) :
    partSum (cancelBeta lamT lamV lamR) (cancelU.image cancelK) cancelK =
      lamR * (-(lamV - lamT)) := by
  rw [partSum_eq_base_of_support_unique]
  · unfold cancelBeta
    rw [ite_eq_right cancelK_ne_one, ite_eq_left rfl]
  · intro σ hblock hβ
    rcases cancelBeta_support lamT lamV lamR σ hβ with rfl | rfl
    · exfalso
      have hrel := Zpd.PaperM2.SeparatorTransport.sameBlock_relabel cancelK hblock
      have hKsymm : cancelK.symm = cancelK := Equiv.symm_swap 10 11
      have himage : (cancelU.image cancelK).image cancelK = cancelU := by
        have h := Zpd.PaperM2.SeparatorTransport.image_image_symm cancelK cancelU
        rw [hKsymm] at h
        exact h
      have hKone : cancelK * (1 : Equiv.Perm (Fin 12)) = cancelK := by group
      rw [himage, cancelK_mul_cancelK, hKone] at hrel
      exact not_sameBlock_cancelU_one_cancelK hrel
    · rfl

/-- Every source-supported word in the first block has the first non-root
ratio. -/
theorem cancelBeta_eq_ratioV_of_sameBlock_one (lamT lamV lamR : F)
    (τ : Equiv.Perm (Fin 12)) (hblock : SameBlock cancelU 1 τ)
    (hα : cancelAlpha lamT lamV lamR τ ≠ 0) :
    cancelBeta lamT lamV lamR τ = lamV * cancelAlpha lamT lamV lamR τ := by
  rcases cancelAlpha_support lamT lamV lamR τ hα with rfl | rfl
  · unfold cancelAlpha cancelBeta
    rw [ite_eq_left rfl, ite_eq_left rfl]
  · exact (not_sameBlock_cancelU_one_cancelK hblock).elim

/-- Every source-supported word in the second block has the second non-root
ratio. -/
theorem cancelBeta_eq_ratioR_of_sameBlock_cancelK (lamT lamV lamR : F)
    (τ : Equiv.Perm (Fin 12))
    (hblock : SameBlock (cancelU.image cancelK) cancelK τ)
    (hα : cancelAlpha lamT lamV lamR τ ≠ 0) :
    cancelBeta lamT lamV lamR τ = lamR * cancelAlpha lamT lamV lamR τ := by
  rcases cancelAlpha_support lamT lamV lamR τ hα with rfl | rfl
  · exfalso
    have hrel := Zpd.PaperM2.SeparatorTransport.sameBlock_relabel cancelK hblock
    have hKsymm : cancelK.symm = cancelK := Equiv.symm_swap 10 11
    have himage : (cancelU.image cancelK).image cancelK = cancelU := by
      have h := Zpd.PaperM2.SeparatorTransport.image_image_symm cancelK cancelU
      rw [hKsymm] at h
      exact h
    have hKone : cancelK * (1 : Equiv.Perm (Fin 12)) = cancelK := by group
    rw [himage, cancelK_mul_cancelK, hKone] at hrel
    exact not_sameBlock_cancelU_one_cancelK hrel
  · unfold cancelAlpha cancelBeta
    rw [ite_eq_right cancelK_ne_one, ite_eq_left rfl,
      ite_eq_right cancelK_ne_one, ite_eq_left rfl]

/-- The first right-symmetrized source coefficient. -/
theorem coeff_cancelAlpha_one (lamT lamV lamR : F) :
    ((toPermAlgebra (cancelAlpha lamT lamV lamR)) *
      blockSymmetrizer F cancelU 1).coeff 1 = lamR - lamT := by
  rw [coeff_mul_blockSymmetrizer_at_anchor_eq_partSum]
  exact partSum_cancelAlpha_one lamT lamV lamR

/-- The second right-symmetrized source coefficient. -/
theorem coeff_cancelAlpha_cancelK (lamT lamV lamR : F) :
    ((toPermAlgebra (cancelAlpha lamT lamV lamR)) *
      blockSymmetrizer F cancelU 1).coeff cancelK = -(lamV - lamT) := by
  have h := coeff_mul_blockSymmetrizer_at_eq_partSum_image
    (cancelAlpha lamT lamV lamR) cancelU 1 cancelK
  have hword : cancelK * (1 : Equiv.Perm (Fin 12))⁻¹ = cancelK := by group
  rw [hword] at h
  exact h.trans (partSum_cancelAlpha_cancelK lamT lamV lamR)

/-- The first right-symmetrized target coefficient. -/
theorem coeff_cancelBeta_one (lamT lamV lamR : F) :
    ((toPermAlgebra (cancelBeta lamT lamV lamR)) *
      blockSymmetrizer F cancelU 1).coeff 1 = lamV * (lamR - lamT) := by
  rw [coeff_mul_blockSymmetrizer_at_anchor_eq_partSum]
  exact partSum_cancelBeta_one lamT lamV lamR

/-- The second right-symmetrized target coefficient. -/
theorem coeff_cancelBeta_cancelK (lamT lamV lamR : F) :
    ((toPermAlgebra (cancelBeta lamT lamV lamR)) *
      blockSymmetrizer F cancelU 1).coeff cancelK = lamR * (-(lamV - lamT)) := by
  have h := coeff_mul_blockSymmetrizer_at_eq_partSum_image
    (cancelBeta lamT lamV lamR) cancelU 1 cancelK
  have hword : cancelK * (1 : Equiv.Perm (Fin 12))⁻¹ = cancelK := by group
  rw [hword] at h
  exact h.trans (partSum_cancelBeta_cancelK lamT lamV lamR)

/-- The first individual residual coefficient is the product of the two
scalar gaps. -/
theorem coeff_cancelResidual_one (lamT lamV lamR : F) :
    ((toPermAlgebra (residual (cancelAlpha lamT lamV lamR)
      (cancelBeta lamT lamV lamR) lamT)) *
        blockSymmetrizer F cancelU 1).coeff 1 =
      (lamV - lamT) * (lamR - lamT) := by
  rw [coeff_mul_blockSymmetrizer_at_anchor_eq_partSum, partSum_residual,
    partSum_cancelAlpha_one, partSum_cancelBeta_one]
  ring

/-- The second individual residual coefficient is the negative of the first. -/
theorem coeff_cancelResidual_cancelK (lamT lamV lamR : F) :
    ((toPermAlgebra (residual (cancelAlpha lamT lamV lamR)
      (cancelBeta lamT lamV lamR) lamT)) *
        blockSymmetrizer F cancelU 1).coeff cancelK =
      -((lamV - lamT) * (lamR - lamT)) := by
  have h := coeff_mul_blockSymmetrizer_at_eq_partSum_image
    (residual (cancelAlpha lamT lamV lamR) (cancelBeta lamT lamV lamR) lamT)
    cancelU 1 cancelK
  have hword : cancelK * (1 : Equiv.Perm (Fin 12))⁻¹ = cancelK := by group
  rw [hword] at h
  rw [h, partSum_residual, partSum_cancelAlpha_cancelK, partSum_cancelBeta_cancelK]
  ring

/-- The explicit two-element second subgroup reduces any full double-coset
coefficient to the sum of the coefficients at `1` and `cancelK`. -/
theorem doubleCoset_coeff_cancelB (γ : Equiv.Perm (Fin 12) → F) :
    (((toPermAlgebra γ) * blockSymmetrizer F cancelU 1) *
      blockSymmetrizer F cancelB 1).coeff 1 =
    ((toPermAlgebra γ) * blockSymmetrizer F cancelU 1).coeff 1 +
      ((toPermAlgebra γ) * blockSymmetrizer F cancelU 1).coeff cancelK := by
  rw [Zpd.PaperM2.DoubleCosetCertificate.coeff_mul_blockSymmetrizer_at_element,
    blockSubgroup_cancelB_eq_pair, Finset.sum_pair one_ne_cancelK_subtype]
  have hone : (1 : Equiv.Perm (Fin 12)) * (1 : Equiv.Perm (Fin 12))⁻¹ = 1 := by
    group
  have hKinv : cancelK⁻¹ = cancelK := Equiv.swap_inv 10 11
  have hKword : (1 : Equiv.Perm (Fin 12)) * cancelK⁻¹ = cancelK := by
    rw [hKinv]
    group
  change ((toPermAlgebra γ) * blockSymmetrizer F cancelU 1).coeff
      ((1 : Equiv.Perm (Fin 12)) * (1 : Equiv.Perm (Fin 12))⁻¹) +
    ((toPermAlgebra γ) * blockSymmetrizer F cancelU 1).coeff
      ((1 : Equiv.Perm (Fin 12)) * cancelK⁻¹) = _
  rw [hone, hKword]

/-- The full source double-coset coefficient is nonzero exactly when the two
non-root scalars differ. -/
theorem doubleCoset_cancelAlpha (lamT lamV lamR : F) :
    (((toPermAlgebra (cancelAlpha lamT lamV lamR)) *
      blockSymmetrizer F cancelU 1) * blockSymmetrizer F cancelB 1).coeff 1 =
      lamR - lamV := by
  rw [doubleCoset_coeff_cancelB, coeff_cancelAlpha_one, coeff_cancelAlpha_cancelK]
  ring

/-- The full target double-coset coefficient has the displayed scalar-weighted
form. -/
theorem doubleCoset_cancelBeta (lamT lamV lamR : F) :
    (((toPermAlgebra (cancelBeta lamT lamV lamR)) *
      blockSymmetrizer F cancelU 1) * blockSymmetrizer F cancelB 1).coeff 1 =
      lamV * (lamR - lamT) + lamR * (-(lamV - lamT)) := by
  rw [doubleCoset_coeff_cancelB, coeff_cancelBeta_one, coeff_cancelBeta_cancelK]

/-- **Exact two-summand cancellation.**  The two nonzero individual residual
terms cancel in the full double-coset coefficient. -/
theorem doubleCoset_cancelResidual (lamT lamV lamR : F) :
    (((toPermAlgebra (residual (cancelAlpha lamT lamV lamR)
      (cancelBeta lamT lamV lamR) lamT)) * blockSymmetrizer F cancelU 1) *
        blockSymmetrizer F cancelB 1).coeff 1 = 0 := by
  rw [doubleCoset_coeff_cancelB, coeff_cancelResidual_one,
    coeff_cancelResidual_cancelK]
  ring

/-- **Sharp scoped obstruction to summandwise noncancellation.**  Both
transported blocks have exclusive non-root geometry and are pure in their own
non-root ratio.  Both individual source and residual coefficients are nonzero,
and the full source double-coset coefficient is nonzero, yet the full residual
vanishes.  Global partition and minimality hypotheses are deliberately not
part of this finite coefficient model. -/
theorem twoSummand_vr_cancellation_obstruction
    {lamT lamV lamR : F} (hne : lamT ≠ lamV) (hRneT : lamR ≠ lamT)
    (hRneV : lamR ≠ lamV) :
    cancelU.card < 8 ∧ cancelV ⊆ cancelU ∧
      cancelR ⊆ cancelU.image cancelK ∧ ¬ cancelR ⊆ cancelU ∧
      ¬ cancelV ⊆ cancelU.image cancelK ∧
      (∀ τ, SameBlock cancelU 1 τ → cancelAlpha lamT lamV lamR τ ≠ 0 →
        cancelBeta lamT lamV lamR τ = lamV * cancelAlpha lamT lamV lamR τ) ∧
      (∀ τ, SameBlock (cancelU.image cancelK) cancelK τ →
        cancelAlpha lamT lamV lamR τ ≠ 0 →
        cancelBeta lamT lamV lamR τ = lamR * cancelAlpha lamT lamV lamR τ) ∧
      ((toPermAlgebra (cancelAlpha lamT lamV lamR)) *
        blockSymmetrizer F cancelU 1).coeff 1 ≠ 0 ∧
      ((toPermAlgebra (cancelAlpha lamT lamV lamR)) *
        blockSymmetrizer F cancelU 1).coeff cancelK ≠ 0 ∧
      ((toPermAlgebra (residual (cancelAlpha lamT lamV lamR)
        (cancelBeta lamT lamV lamR) lamT)) *
          blockSymmetrizer F cancelU 1).coeff 1 ≠ 0 ∧
      ((toPermAlgebra (residual (cancelAlpha lamT lamV lamR)
        (cancelBeta lamT lamV lamR) lamT)) *
          blockSymmetrizer F cancelU 1).coeff cancelK ≠ 0 ∧
      (((toPermAlgebra (cancelAlpha lamT lamV lamR)) *
        blockSymmetrizer F cancelU 1) * blockSymmetrizer F cancelB 1).coeff 1 ≠ 0 ∧
      (((toPermAlgebra (residual (cancelAlpha lamT lamV lamR)
        (cancelBeta lamT lamV lamR) lamT)) * blockSymmetrizer F cancelU 1) *
          blockSymmetrizer F cancelB 1).coeff 1 = 0 := by
  have hVsub : cancelV ⊆ cancelU := by exact of_decide_eq_true rfl
  have hRsub : cancelR ⊆ cancelU.image cancelK := by
    rw [cancelU_image_cancelK]
    exact of_decide_eq_true rfl
  have hRnot : ¬ cancelR ⊆ cancelU := by exact of_decide_eq_false rfl
  have hVnot : ¬ cancelV ⊆ cancelU.image cancelK := by
    rw [cancelU_image_cancelK]
    exact of_decide_eq_false rfl
  have hαone : ((toPermAlgebra (cancelAlpha lamT lamV lamR)) *
      blockSymmetrizer F cancelU 1).coeff 1 ≠ 0 := by
    rw [coeff_cancelAlpha_one]
    exact sub_ne_zero.mpr hRneT
  have hαK : ((toPermAlgebra (cancelAlpha lamT lamV lamR)) *
      blockSymmetrizer F cancelU 1).coeff cancelK ≠ 0 := by
    rw [coeff_cancelAlpha_cancelK]
    exact neg_ne_zero.mpr (sub_ne_zero.mpr hne.symm)
  have hresOne : ((toPermAlgebra (residual (cancelAlpha lamT lamV lamR)
      (cancelBeta lamT lamV lamR) lamT)) *
        blockSymmetrizer F cancelU 1).coeff 1 ≠ 0 := by
    rw [coeff_cancelResidual_one]
    exact mul_ne_zero (sub_ne_zero.mpr hne.symm) (sub_ne_zero.mpr hRneT)
  have hresK : ((toPermAlgebra (residual (cancelAlpha lamT lamV lamR)
      (cancelBeta lamT lamV lamR) lamT)) *
        blockSymmetrizer F cancelU 1).coeff cancelK ≠ 0 := by
    rw [coeff_cancelResidual_cancelK]
    exact neg_ne_zero.mpr
      (mul_ne_zero (sub_ne_zero.mpr hne.symm) (sub_ne_zero.mpr hRneT))
  have hαdouble : (((toPermAlgebra (cancelAlpha lamT lamV lamR)) *
      blockSymmetrizer F cancelU 1) * blockSymmetrizer F cancelB 1).coeff 1 ≠ 0 := by
    rw [doubleCoset_cancelAlpha]
    exact sub_ne_zero.mpr hRneV
  exact ⟨by rw [cancelU_card]; exact Nat.lt_succ_self 7,
    hVsub, hRsub, hRnot, hVnot,
    cancelBeta_eq_ratioV_of_sameBlock_one lamT lamV lamR,
    cancelBeta_eq_ratioR_of_sameBlock_cancelK lamT lamV lamR,
    hαone, hαK, hresOne, hresK, hαdouble,
    doubleCoset_cancelResidual lamT lamV lamR⟩

end Zpd.PaperM2.Q6TwoSummandCancellationObstruction
