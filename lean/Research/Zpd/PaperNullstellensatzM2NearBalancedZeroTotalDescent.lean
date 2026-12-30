import Research.Zpd.PaperNullstellensatzM2BalancedZeroTotalInduction
import Research.Zpd.PaperNullstellensatzM2PairedResidualComplement

/- Named arithmetic certificates have an explicit terminal `done`. -/
set_option linter.unusedTactic false

/-!
# Residual descent through an allowed complement

The balanced deletion theorem uses only half of the available complement
geometry.  In fact, a detecting block of an inclusion-minimal detected set has
nonzero successor gaps.  Every word in that block isolates the complement.
If the complement is allowed for the partition relation, its scalar equation
therefore kills the residual at every source-support word in the block.

At the even boundary this strengthens balanced deletion to cardinality `q - 1`
as well as `q`.  Cardinality `q - 2` is exactly outside the argument, since its
complement has the disallowed cardinality `q + 2`.
-/

open scoped BigOperators
open Classical

namespace Zpd.PaperM2.NearBalancedZeroTotalDescent

open Zpd.PaperM2.PartitionKernel
open Zpd.PaperM2.CubeFiltrationKernel

universe u

variable {F : Type u} [Field F]

/-- A minimal detecting block contains a genuine source-support word killed by
any scalar coming from an allowed complement.  The same word isolates the
complement, so the scalar equation is pointwise rather than merely a block
identity. -/
theorem exists_sourceWord_residual_eq_zero_of_minimalDetected_compl_allowed
    {m : ℕ} {α β : Equiv.Perm (Fin m) → F}
    {T : Finset (Fin m)} (hTmin : MinimalDetected α T)
    {lam : F}
    (hC : ∀ σ, partSum β Tᶜ σ = lam * partSum α Tᶜ σ) :
    ∃ σ τ : Equiv.Perm (Fin m),
      SameBlock T σ τ ∧ Isolates Tᶜ τ ∧ partSum α T σ ≠ 0 ∧
        α τ ≠ 0 ∧ residual α β lam τ = 0 := by
  obtain ⟨σ, hσdet, hsucc, _hmass⟩ :=
    Zpd.PaperM2.ComplementBoundary.exists_detectingBlock_succ_ne_zero
      hTmin.1
      (Zpd.PaperM2.ComplementBoundary.not_detected_erase_of_minimalDetected hTmin)
  have hsum := hσdet
  unfold partSum at hsum
  obtain ⟨τ, hτmem, hατ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum
  have hblock : SameBlock T σ τ := (Finset.mem_filter.mp hτmem).2
  have hgap := Zpd.PaperM2.ComplementBoundary.gapVector_congr_of_sameBlock hblock
  have hsuccτ : ∀ i : Fin T.card, gapVector T τ i.succ ≠ 0 := by
    intro i
    rw [← hgap]
    exact hsucc i
  have hCisol : Isolates Tᶜ τ :=
    Zpd.PaperM2.ComplementBoundary.isolates_compl_of_gapVector_succ_ne_zero hsuccτ
  have hcoeff := hC τ
  rw [partSum_of_singleton β hCisol, partSum_of_singleton α hCisol] at hcoeff
  have hres : residual α β lam τ = 0 := by
    change β τ - lam * α τ = 0
    rw [hcoeff, sub_self]
  exact ⟨σ, τ, hblock, hCisol, hσdet, hατ, hres⟩

/-- Strict residual support descent needs only an allowed complement, not a
balanced set.  Source-range support inclusion supplies the ambient subset and
the killed block word proves strictness. -/
theorem wordSupport_residual_ssubset_of_minimalDetected_compl_allowed
    {m d : ℕ} (hd : 2 ≤ d) (hsource : m < 2 * d - 3)
    {α β : Equiv.Perm (Fin m) → F} (hP : PartitionProp α β d)
    {T : Finset (Fin m)} (hTmin : MinimalDetected α T)
    {lam : F}
    (hC : ∀ σ, partSum β Tᶜ σ = lam * partSum α Tᶜ σ) :
    wordSupport (residual α β lam) ⊂ wordSupport α := by
  obtain ⟨_σ, τ, _hblock, _hCisol, _hσdet, hατ, hres⟩ :=
    exists_sourceWord_residual_eq_zero_of_minimalDetected_compl_allowed
      hTmin hC
  have hsupport :=
    Zpd.PaperM2.SupportFiberAudit.wordSupport_residual_eq_sdiff_sourceRatioFiber
      hd hsource hP lam
  apply Finset.ssubset_iff_subset_ne.mpr
  constructor
  · rw [hsupport]
    exact Finset.sdiff_subset
  · intro heq
    have hτmem : τ ∈ wordSupport (residual α β lam) := by
      rw [heq]
      exact mem_wordSupport.mpr hατ
    exact (mem_wordSupport.mp hτmem) hres

/-- Near-balanced existential form at the even boundary.  Both `q - 1` and
`q` make the complement allowed.  The selected scalar is supplied by the
partition relation on that complement. -/
theorem exists_residual_ssubset_of_minimalDetected_nearBalanced
    {q : ℕ} (hq : 2 ≤ q) {α β : Equiv.Perm (Fin (2 * q)) → F}
    (hP : PartitionProp α β (q + 2)) {T : Finset (Fin (2 * q))}
    (hTmin : MinimalDetected α T) (hlower : q - 1 ≤ T.card)
    (hupper : T.card ≤ q) :
    ∃ lam : F, wordSupport (residual α β lam) ⊂ wordSupport α := by
  have hCcard : Tᶜ.card < q + 2 := by
    rw [Finset.card_compl, Fintype.card_fin]
    omega; done
  obtain ⟨lam, hC⟩ := hP Tᶜ hCcard
  have hd : 2 ≤ q + 2 := by omega; done
  have hsource : 2 * q < 2 * (q + 2) - 3 := by omega; done
  exact ⟨lam, wordSupport_residual_ssubset_of_minimalDetected_compl_allowed
    hd hsource hP hTmin hC⟩

/-- Zero-total residual descent at a near-balanced minimal detected set.  This
is the deficiency-one strengthening of the canonical balanced package; no
reverse residual partition relation or residual nondegeneracy is asserted. -/
theorem exists_zeroTotal_residual_descent_of_minimalDetected_nearBalanced
    {q : ℕ} (hq : 2 ≤ q) {α β : Equiv.Perm (Fin (2 * q)) → F}
    (hP : PartitionProp α β (q + 2)) (hK : LowMarginKernel α 4)
    {T : Finset (Fin (2 * q))} (hTmin : MinimalDetected α T)
    (hlower : q - 1 ≤ T.card) (hupper : T.card ≤ q)
    (hsumα : (∑ σ, α σ) = 0) (hsumβ : (∑ σ, β σ) = 0)
    (hnot : ¬ ∃ lam : F, β = lam • α) :
    ∃ γ : Equiv.Perm (Fin (2 * q)) → F,
      γ ≠ 0 ∧ wordSupport γ ⊂ wordSupport α ∧ (∑ σ, γ σ) = 0 ∧
      LowMarginKernel γ 4 ∧ PartitionProp α γ (q + 2) ∧
      ¬ ∃ mu : F, γ = mu • α := by
  obtain ⟨lam, hssub⟩ := exists_residual_ssubset_of_minimalDetected_nearBalanced
    hq hP hTmin hlower hupper
  let γ : Equiv.Perm (Fin (2 * q)) → F := residual α β lam
  have hγne : γ ≠ 0 := by
    intro hzero
    apply hnot
    refine ⟨lam, ?_⟩
    funext σ
    have hσ := congrFun hzero σ
    change β σ - lam * α σ = 0 at hσ
    change β σ = lam * α σ
    exact sub_eq_zero.mp hσ
  have hγproper : wordSupport γ ⊂ wordSupport α := by
    dsimp only [γ]
    exact hssub
  have hsumγ : (∑ σ, γ σ) = 0 := by
    dsimp only [γ]
    rw [PartitionKernel.sum_residual, hsumα, hsumβ]
    ring
  have ht : 4 ≤ q + 2 := by omega; done
  have hKγ : LowMarginKernel γ 4 := by
    dsimp only [γ]
    exact Zpd.PaperM2.DepthFourResidualDescent.lowMarginKernel_residual_of_partitionProp
      ht hP hK lam
  have hPγ : PartitionProp α γ (q + 2) := by
    dsimp only [γ]
    exact partitionProp_residual hP lam
  have hγnot : ¬ ∃ mu : F, γ = mu • α := by
    rintro ⟨mu, hmu⟩
    apply hnot
    refine ⟨lam + mu, ?_⟩
    funext σ
    have hμσ := congrFun hmu σ
    simp only [Pi.smul_apply, smul_eq_mul] at hμσ
    change β σ = (lam + mu) * α σ
    calc
      β σ = γ σ + lam * α σ := by
        dsimp only [γ]
        change β σ = (β σ - lam * α σ) + lam * α σ
        exact (sub_add_cancel _ _).symm
      _ = mu * α σ + lam * α σ := by rw [hμσ]
      _ = (lam + mu) * α σ := by ring
  exact ⟨γ, hγne, hγproper, hsumγ, hKγ, hPγ, hγnot⟩

/-- A source witness for which the new complement deletion applies.  The upper
bound is automatic for minimal detected sets, but is retained to expose the
exact rank interval used by the induction. -/
def NearBalancedMinimalDetected {q : ℕ}
    (α : Equiv.Perm (Fin (2 * q)) → F) : Prop :=
  ∃ T : Finset (Fin (2 * q)),
    MinimalDetected α T ∧ q - 1 ≤ T.card ∧ T.card ≤ q

/-- The large proper-support premise with the weakened near-balanced source
witness.  It is deliberately explicit and is not proved by this module. -/
def LargeProperSupportNearBalancedZeroTotalDepthFourPartitionProperty
    (F : Type u) [Field F] (q : ℕ) : Prop :=
  ∀ α β : Equiv.Perm (Fin (2 * q)) → F,
    PartitionProp α β (q + 2) → LowMarginKernel α 4 →
      NearBalancedMinimalDetected α →
        (∑ σ, α σ) = 0 → (∑ σ, β σ) = 0 →
          wordSupport β ⊂ wordSupport α → 16 ≤ (wordSupport β).card →
            ∃ lam : F, β = lam • α

/-- Zero-total depth-four proportionality for sources having a minimal detected
set of cardinality `q - 1` or `q`. -/
def NearBalancedZeroTotalDepthFourPartitionProperty
    (F : Type u) [Field F] (q : ℕ) : Prop :=
  ∀ α β : Equiv.Perm (Fin (2 * q)) → F,
    PartitionProp α β (q + 2) → LowMarginKernel α 4 →
      (∑ σ, α σ) = 0 → (∑ σ, β σ) = 0 →
        NearBalancedMinimalDetected α → ∃ lam : F, β = lam • α

/-- Well-founded induction using the strengthened deletion theorem.  The source
and its near-balanced witness stay fixed; only the target residual changes.
No balanced witness is needed in the equal-support branch. -/
theorem exists_smul_of_largeProperSupport_of_minimalDetected_nearBalanced
    {q : ℕ} (hq : 2 ≤ q)
    (hlarge : LargeProperSupportNearBalancedZeroTotalDepthFourPartitionProperty F q)
    {α β : Equiv.Perm (Fin (2 * q)) → F}
    (hP : PartitionProp α β (q + 2)) (hK : LowMarginKernel α 4)
    (hnear : NearBalancedMinimalDetected α)
    (hsumα : (∑ σ, α σ) = 0) (hsumβ : (∑ σ, β σ) = 0) :
    ∃ lam : F, β = lam • α := by
  obtain ⟨T, hTmin, hTlower, hTupper⟩ := hnear
  have hd : 2 ≤ q + 2 := by omega; done
  have hsource : 2 * q < 2 * (q + 2) - 3 := by omega; done
  have hmain : ∀ n : ℕ, ∀ δ : Equiv.Perm (Fin (2 * q)) → F,
      (wordSupport δ).card = n → PartitionProp α δ (q + 2) →
        (∑ σ, δ σ) = 0 → ∃ lam : F, δ = lam • α := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
        intro δ hδcard hPδ hsumδ
        have hδsub : wordSupport δ ⊆ wordSupport α :=
          Zpd.PaperM2.ForwardResidualInduction.coeffSupport_subset_of_partitionProp_source
            hd hsource hPδ
        by_cases hcardlt : (wordSupport δ).card < (wordSupport α).card
        · have hδproper : wordSupport δ ⊂ wordSupport α := by
            apply Finset.ssubset_iff_subset_ne.mpr
            refine ⟨hδsub, ?_⟩
            intro heq
            rw [heq] at hcardlt
            exact lt_irrefl _ hcardlt
          by_cases hδlarge : 16 ≤ (wordSupport δ).card
          · exact hlarge α δ hPδ hK ⟨T, hTmin, hTlower, hTupper⟩
              hsumα hsumδ hδproper hδlarge
          · have hδsmall : (wordSupport δ).card < 16 := Nat.lt_of_not_ge hδlarge
            have ht : 4 ≤ q + 2 := by omega; done
            exact Zpd.PaperM2.ProperSupportBase.exists_smul_of_target_support_card_lt_sixteen
              ht hPδ hK hδsmall
        · have hδeq : wordSupport δ = wordSupport α :=
            Finset.eq_of_subset_of_card_le hδsub (Nat.le_of_not_gt hcardlt)
          obtain ⟨lam, hγproper⟩ :=
            exists_residual_ssubset_of_minimalDetected_nearBalanced
              hq hPδ hTmin hTlower hTupper
          let γ : Equiv.Perm (Fin (2 * q)) → F := residual α δ lam
          have hγcardlt : (wordSupport γ).card < n := by
            rw [← hδcard, hδeq]
            exact Finset.card_lt_card hγproper
          have hPγ : PartitionProp α γ (q + 2) := by
            dsimp only [γ]
            exact partitionProp_residual hPδ lam
          have hsumγ : (∑ σ, γ σ) = 0 := by
            dsimp only [γ]
            rw [PartitionKernel.sum_residual, hsumα, hsumδ]
            ring
          obtain ⟨mu, hmu⟩ := ih (wordSupport γ).card hγcardlt γ rfl hPγ hsumγ
          refine ⟨lam + mu, ?_⟩
          funext σ
          have hμσ := congrFun hmu σ
          simp only [Pi.smul_apply, smul_eq_mul] at hμσ
          change δ σ = (lam + mu) * α σ
          calc
            δ σ = γ σ + lam * α σ := by
              dsimp only [γ]
              change δ σ = (δ σ - lam * α σ) + lam * α σ
              exact (sub_add_cancel _ _).symm
            _ = mu * α σ + lam * α σ := by rw [hμσ]
            _ = (lam + mu) * α σ := by ring
  exact hmain (wordSupport β).card β rfl hP hsumβ

/-- Exact scoped reduction for the strengthened induction.  Termination is
unconditional; only the displayed large proper-support premise remains. -/
theorem nearBalancedZeroTotalDepthFourPartitionProperty_iff_largeProperSupport
    {q : ℕ} (hq : 2 ≤ q) :
    NearBalancedZeroTotalDepthFourPartitionProperty F q ↔
      LargeProperSupportNearBalancedZeroTotalDepthFourPartitionProperty F q := by
  constructor
  · intro h α β hP hK hnear hsumα hsumβ _hproper _hlarge
    exact h α β hP hK hsumα hsumβ hnear
  · intro h α β hP hK hsumα hsumβ hnear
    exact exists_smul_of_largeProperSupport_of_minimalDetected_nearBalanced
      hq h hP hK hnear hsumα hsumβ

/-- The strengthened scoped property specializes to the canonical balanced
property: a cardinality-`q` witness is in particular near-balanced. -/
theorem balancedZeroTotalDepthFourPartitionProperty_of_nearBalanced
    {q : ℕ} (h : NearBalancedZeroTotalDepthFourPartitionProperty F q) :
    Zpd.PaperM2.BalancedZeroTotalInduction.BalancedZeroTotalDepthFourPartitionProperty
      F q := by
  intro α β hP hK hsumα hsumβ hbalanced
  obtain ⟨T, hTmin, hTcard⟩ := hbalanced
  apply h α β hP hK hsumα hsumβ
  refine ⟨T, hTmin, ?_, hTcard.le⟩
  rw [hTcard]
  omega; done

/-- The exact residual configuration left when neither top-band partner is
near-balanced.  Both partners are residual-minimal, source-minimal and carry a
scalar different from the four-set scalar.  Their deficiencies and the cover
identity force `A = (C ∪ D)ᶜ`; both individual complements lie exactly outside
the allowed partition range. -/
def DeficiencyTwoResidualTripartition {q : ℕ}
    (α β : Equiv.Perm (Fin (2 * q)) → F) (A : Finset (Fin (2 * q))) : Prop :=
  ∃ (C D : Finset (Fin (2 * q))) (lamA lamC lamD : F),
    MinimalDetected (residual α β lamA) C ∧
    MinimalDetected (residual α β lamA) D ∧
    MinimalDetected α C ∧ MinimalDetected α D ∧ Disjoint C D ∧
    (∀ σ, partSum β A σ = lamA * partSum α A σ) ∧
    (∀ σ, partSum β C σ = lamC * partSum α C σ) ∧
    (∀ σ, partSum β D σ = lamD * partSum α D σ) ∧
    lamC ≠ lamA ∧ lamD ≠ lamA ∧
    C.card + 2 = q ∧ D.card + 2 = q ∧
    Disjoint A C ∧ Disjoint A D ∧ A = (C ∪ D)ᶜ ∧
    Cᶜ.card = q + 2 ∧ Dᶜ.card = q + 2

/-- A minimal four-set supplies either a near-balanced source witness or the
full deficiency-two residual tripartition.  No scalar equality between the two
partners is assumed in the second alternative. -/
theorem nearBalanced_or_deficiencyTwoResidualTripartition_of_minimalDetected_four
    {q : ℕ} {α β : Equiv.Perm (Fin (2 * q)) → F}
    (hP : PartitionProp α β (q + 2)) {A : Finset (Fin (2 * q))}
    (hAmin : MinimalDetected α A) (hAcard : A.card = 4)
    (hnot : ¬ ∃ lam : F, β = lam • α) :
    NearBalancedMinimalDetected α ∨ DeficiencyTwoResidualTripartition α β A := by
  obtain ⟨C, D, lamA, lamC, lamD, hCminRes, hDminRes, hCmin, hDmin,
    hCD, hCcard, hDcard, hCtop, hDtop, hA, hC, hD, hCne, hDne,
    hWsub, _hcover, hCinter, hDinter⟩ :=
    Zpd.PaperM2.PairedResidualComplement.exists_disjoint_topBand_residual_pair_of_minimalDetected_four
      hP hAmin hAcard hnot
  by_cases hCnear : q - 1 ≤ C.card
  · exact Or.inl ⟨C, hCmin, hCnear, hCcard⟩
  by_cases hDnear : q - 1 ≤ D.card
  · exact Or.inl ⟨D, hDmin, hDnear, hDcard⟩
  have hCdef : C.card + 2 = q := by omega; done
  have hDdef : D.card + 2 = q := by omega; done
  have hACinter : (A ∩ C).card = 0 := by omega; done
  have hADinter : (A ∩ D).card = 0 := by omega; done
  have hACdisj : Disjoint A C :=
    Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp hACinter)
  have hADdisj : Disjoint A D :=
    Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp hADinter)
  have hAeq : A = (C ∪ D)ᶜ := by
    apply Finset.Subset.antisymm
    · intro x hxA
      apply Finset.mem_compl.mpr
      intro hxU
      rcases Finset.mem_union.mp hxU with hxC | hxD
      · exact (Finset.disjoint_left.mp hACdisj hxA) hxC
      · exact (Finset.disjoint_left.mp hADdisj hxA) hxD
    · exact hWsub
  have hCcompl : Cᶜ.card = q + 2 := by
    rw [Finset.card_compl, Fintype.card_fin]
    omega; done
  have hDcompl : Dᶜ.card = q + 2 := by
    rw [Finset.card_compl, Fintype.card_fin]
    omega; done
  exact Or.inr ⟨C, D, lamA, lamC, lamD, hCminRes, hDminRes, hCmin, hDmin,
    hCD, hA, hC, hD, hCne, hDne, hCdef, hDdef, hACdisj, hADdisj,
    hAeq, hCcompl, hDcompl⟩

/-- **Sharp zero-total descent alternative.**  Under a source-minimal four-set,
a non-proportional pair either has a nonzero zero-total residual supported
strictly inside the source, with all forward depth-four interfaces retained,
or it has the exact deficiency-two tripartition.  Thus only the latter blocks
the strengthened deletion mechanism. -/
theorem zeroTotal_descent_or_deficiencyTwoResidualTripartition_of_minimalDetected_four
    {q : ℕ} (hq : 2 ≤ q) {α β : Equiv.Perm (Fin (2 * q)) → F}
    (hP : PartitionProp α β (q + 2)) (hK : LowMarginKernel α 4)
    {A : Finset (Fin (2 * q))} (hAmin : MinimalDetected α A)
    (hAcard : A.card = 4) (hsumα : (∑ σ, α σ) = 0)
    (hsumβ : (∑ σ, β σ) = 0) (hnot : ¬ ∃ lam : F, β = lam • α) :
    (∃ γ : Equiv.Perm (Fin (2 * q)) → F,
      γ ≠ 0 ∧ wordSupport γ ⊂ wordSupport α ∧ (∑ σ, γ σ) = 0 ∧
      LowMarginKernel γ 4 ∧ PartitionProp α γ (q + 2) ∧
      ¬ ∃ mu : F, γ = mu • α) ∨ DeficiencyTwoResidualTripartition α β A := by
  rcases nearBalanced_or_deficiencyTwoResidualTripartition_of_minimalDetected_four
      hP hAmin hAcard hnot with hnear | hdef
  · obtain ⟨T, hTmin, hTlower, hTupper⟩ := hnear
    exact Or.inl (exists_zeroTotal_residual_descent_of_minimalDetected_nearBalanced
      hq hP hK hTmin hTlower hTupper hsumα hsumβ hnot)
  · exact Or.inr hdef

/-- Combined scoped reduction.  If the near-balanced large proper-support
premise is available, every zero-total depth-four pair with a source-minimal
four-set is either proportional or retains only the explicit deficiency-two
residual tripartition.  This is not an unconditional source-theorem claim. -/
theorem exists_smul_or_deficiencyTwoResidualTripartition_of_largeProperSupport_of_minimalDetected_four
    {q : ℕ} (hq : 2 ≤ q)
    (hlarge : LargeProperSupportNearBalancedZeroTotalDepthFourPartitionProperty F q)
    {α β : Equiv.Perm (Fin (2 * q)) → F}
    (hP : PartitionProp α β (q + 2)) (hK : LowMarginKernel α 4)
    {A : Finset (Fin (2 * q))} (hAmin : MinimalDetected α A)
    (hAcard : A.card = 4) (hsumα : (∑ σ, α σ) = 0)
    (hsumβ : (∑ σ, β σ) = 0) :
    (∃ lam : F, β = lam • α) ∨ DeficiencyTwoResidualTripartition α β A := by
  by_cases hdone : ∃ lam : F, β = lam • α
  · exact Or.inl hdone
  rcases nearBalanced_or_deficiencyTwoResidualTripartition_of_minimalDetected_four
      hP hAmin hAcard hdone with hnear | hdef
  · apply Or.inl
    exact exists_smul_of_largeProperSupport_of_minimalDetected_nearBalanced
      hq hlarge hP hK hnear hsumα hsumβ
  · exact Or.inr hdef

end Zpd.PaperM2.NearBalancedZeroTotalDescent
