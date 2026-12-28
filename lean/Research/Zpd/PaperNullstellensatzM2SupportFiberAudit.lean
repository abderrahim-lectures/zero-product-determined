import Mathlib.Algebra.Order.Chebyshev
import Research.Zpd.PaperNullstellensatzM2MinimalSupportAudit
import Research.Zpd.PaperNullstellensatzM2NonzeroFourElimination

/-!
# Residual ratio fibers and support-count consequences

The support of `β - lam • α` is obtained from the source support by deleting
exactly those words at which the pointwise ratio is `lam`. Thus the minimum
support theorem bounds every ratio fiber, not merely one residual's support.
At seventeen source words this makes the pointwise ratio injective whenever
the pair is not globally proportional.

The second part combines P135's target/residual support partition with its B4
elimination. A normalized zero-four/nonzero-five configuration with a
zero-scalar four-set complement bridge has at least 48 source support words.
Below 48, every such complement bridge therefore has five labels.
-/

open scoped BigOperators
open Classical

namespace Zpd.PaperM2.SupportFiberAudit

open Zpd.PaperM2.PartitionKernel
open Zpd.PaperM2.CubeFiltrationKernel
open Zpd.PaperM2.ProperZeroSplit

universe u

variable {F : Type u} [Field F]

/-- A one-intersecting family of four-subsets of a ten-element type has at
most five members. The proof double-counts incidences and applies Cauchy. -/
theorem card_le_five_of_card_four_of_inter_one {ι : Type*} [Fintype ι]
    [DecidableEq ι] (hten : Fintype.card ι = 10) (S : Finset (Finset ι))
    (hcard : ∀ A ∈ S, A.card = 4)
    (hinter : ∀ A ∈ S, ∀ B ∈ S, A ≠ B → (A ∩ B).card = 1) :
    S.card ≤ 5 := by
  let r : ι → ℝ := fun x => ∑ A ∈ S, if x ∈ A then (1 : ℝ) else 0
  have hsum : (∑ x, r x) = 4 * (S.card : ℝ) := by
    calc
      (∑ x, r x) = ∑ x, ∑ A ∈ S, if x ∈ A then (1 : ℝ) else 0 := rfl
      _ = ∑ A ∈ S, ∑ x, if x ∈ A then (1 : ℝ) else 0 := by
        rw [Finset.sum_comm]
      _ = ∑ A ∈ S, (A.card : ℝ) := by
        apply Finset.sum_congr rfl
        intro A hA
        simp only [Finset.sum_boole, Finset.filter_mem_eq_inter,
          Finset.univ_inter]
      _ = ∑ _A ∈ S, (4 : ℝ) := by
        apply Finset.sum_congr rfl
        intro A hA
        rw [hcard A hA, Nat.cast_ofNat]
      _ = 4 * (S.card : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        ring
  have hsq : (∑ x, (r x) ^ 2) = (S.card : ℝ) ^ 2 + 3 * S.card := by
    calc
      (∑ x, (r x) ^ 2) = ∑ x, (∑ A ∈ S, if x ∈ A then (1 : ℝ) else 0) *
          (∑ B ∈ S, if x ∈ B then (1 : ℝ) else 0) := by
        simp only [r, pow_two]
      _ = ∑ x, ∑ A ∈ S, ∑ B ∈ S,
          (if x ∈ A then (1 : ℝ) else 0) * (if x ∈ B then (1 : ℝ) else 0) := by
        simp_rw [Finset.sum_mul, Finset.mul_sum]
      _ = ∑ A ∈ S, ∑ B ∈ S, ∑ x,
          (if x ∈ A then (1 : ℝ) else 0) * (if x ∈ B then (1 : ℝ) else 0) := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro A hA
        rw [Finset.sum_comm]
      _ = ∑ A ∈ S, ∑ B ∈ S, ((A ∩ B).card : ℝ) := by
        apply Finset.sum_congr rfl
        intro A hA
        apply Finset.sum_congr rfl
        intro B hB
        calc
          (∑ x, (if x ∈ A then (1 : ℝ) else 0) *
              (if x ∈ B then (1 : ℝ) else 0)) =
              ∑ x, if x ∈ A ∩ B then (1 : ℝ) else 0 := by
            apply Finset.sum_congr rfl
            intro x hx
            by_cases hxA : x ∈ A <;> by_cases hxB : x ∈ B <;>
              simp [hxA, hxB]
          _ = (A ∩ B).card := by
            simp only [Finset.sum_boole, Finset.filter_mem_eq_inter,
              Finset.univ_inter]
      _ = ∑ A ∈ S, ∑ B ∈ S, if A = B then (4 : ℝ) else 1 := by
        apply Finset.sum_congr rfl
        intro A hA
        apply Finset.sum_congr rfl
        intro B hB
        by_cases hAB : A = B
        · subst B
          simp only [Finset.inter_self, hcard A hA, Nat.cast_ofNat, ↓reduceIte]
        · simp only [hAB, ↓reduceIte, hinter A hA B hB hAB, Nat.cast_one]
      _ = (S.card : ℝ) ^ 2 + 3 * S.card := by
        have hrow : ∀ A ∈ S, (∑ B ∈ S, if A = B then (4 : ℝ) else 1) =
            S.card + 3 := by
          intro A hA
          calc
            (∑ B ∈ S, if A = B then (4 : ℝ) else 1) =
                (∑ B ∈ S, (1 : ℝ)) + ∑ B ∈ S, if A = B then 3 else 0 := by
              rw [← Finset.sum_add_distrib]
              apply Finset.sum_congr rfl
              intro B hB
              by_cases hAB : A = B <;> norm_num [hAB]
            _ = S.card + 3 := by
              rw [Finset.sum_ite_eq]
              simp only [hA, ↓reduceIte, Finset.sum_const, nsmul_eq_mul, mul_one]
        rw [Finset.sum_congr rfl hrow]
        simp only [Finset.sum_const, nsmul_eq_mul]
        ring
  have hC := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := r)
  rw [hsum, hsq, Finset.card_univ, hten, Nat.cast_ofNat] at hC
  have hNR : (S.card : ℝ) ≤ 5 := by
    by_contra hnot
    have hgt : (5 : ℝ) < S.card := lt_of_not_ge hnot
    have hposN : (0 : ℝ) < S.card := by linarith
    have hpos : 0 < (S.card : ℝ) * ((S.card : ℝ) - 5) :=
      mul_pos hposN (sub_pos.mpr hgt)
    nlinarith
  exact_mod_cast hNR

/-- The source-support words at which `β` has the pointwise scalar `lam`
relative to `α`. No division is needed in this definition. -/
noncomputable def sourceRatioFiber {m : ℕ}
    (α β : Equiv.Perm (Fin m) → F) (lam : F) :
    Finset (Equiv.Perm (Fin m)) :=
  (wordSupport α).filter (fun σ => β σ = lam * α σ)

/-- The residual support is exactly the source support with one ratio fiber
removed. The source-range hypothesis rules out new target support words. -/
theorem wordSupport_residual_eq_sdiff_sourceRatioFiber {m d : ℕ}
    (hd : 2 ≤ d) (hsource : m < 2 * d - 3)
    {α β : Equiv.Perm (Fin m) → F} (hP : PartitionProp α β d) (lam : F) :
    wordSupport (residual α β lam) =
      wordSupport α \ sourceRatioFiber α β lam := by
  ext σ
  constructor
  · intro hσ
    have hres : residual α β lam σ ≠ 0 := mem_wordSupport.mp hσ
    have hαmem : σ ∈ wordSupport α := by
      apply mem_wordSupport.mpr
      intro hαzero
      have hβzero : β σ = 0 :=
        Zpd.PaperM2.TranspositionSync.support_subset_of_partitionProp_source
          hd hsource hP hαzero
      apply hres
      change β σ - lam * α σ = 0
      rw [hαzero, hβzero, mul_zero, sub_zero]
    apply Finset.mem_sdiff.mpr
    refine ⟨hαmem, ?_⟩
    intro hfiber
    have heq : β σ = lam * α σ := (Finset.mem_filter.mp hfiber).2
    apply hres
    exact sub_eq_zero.mpr heq
  · intro hσ
    have hαmem : σ ∈ wordSupport α := (Finset.mem_sdiff.mp hσ).1
    have hnotfiber : σ ∉ sourceRatioFiber α β lam := (Finset.mem_sdiff.mp hσ).2
    apply mem_wordSupport.mpr
    change β σ - lam * α σ ≠ 0
    intro hzero
    have heq : β σ = lam * α σ := sub_eq_zero.mp hzero
    apply hnotfiber
    exact Finset.mem_filter.mpr ⟨hαmem, heq⟩

/-- Double-counting the source support by one ratio fiber and its complementary
residual support. -/
theorem card_sourceRatioFiber_add_card_residual {m d : ℕ}
    (hd : 2 ≤ d) (hsource : m < 2 * d - 3)
    {α β : Equiv.Perm (Fin m) → F} (hP : PartitionProp α β d) (lam : F) :
    (sourceRatioFiber α β lam).card +
        (wordSupport (residual α β lam)).card = (wordSupport α).card := by
  rw [wordSupport_residual_eq_sdiff_sourceRatioFiber hd hsource hP lam,
    Nat.add_comm]
  exact Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)

/-- Every ratio fiber, together with the exponential lower bound for the
corresponding nonzero residual, fits inside the source support. -/
theorem two_pow_add_card_sourceRatioFiber_le {m d t : ℕ}
    (hd : 2 ≤ d) (hsource : m < 2 * d - 3) (ht : t ≤ d)
    {α β : Equiv.Perm (Fin m) → F} (hP : PartitionProp α β d)
    (hK : LowMarginKernel α t) (hnot : ¬ ∃ lam : F, β = lam • α) (lam : F) :
    2 ^ t + (sourceRatioFiber α β lam).card ≤ (wordSupport α).card := by
  have hresne : residual α β lam ≠ 0 := by
    intro hzero
    apply hnot
    refine ⟨lam, ?_⟩
    funext τ
    have hτ := congrFun hzero τ
    change β τ - lam * α τ = 0 at hτ
    change β τ = lam * α τ
    exact sub_eq_zero.mp hτ
  have hKres : LowMarginKernel (residual α β lam) t :=
    Zpd.PaperM2.DepthFourResidualDescent.lowMarginKernel_residual_of_partitionProp
      ht hP hK lam
  have hlarge : 2 ^ t ≤ (wordSupport (residual α β lam)).card :=
    two_pow_le_support_card_of_partSum_eq_zero hresne t hKres
  have hcount := card_sourceRatioFiber_add_card_residual hd hsource hP lam
  have hfinal : 2 ^ t + (sourceRatioFiber α β lam).card ≤
      (wordSupport α).card := by omega
  exact hfinal

/-- At depth four and source support seventeen, every ratio fiber has at most
one word. -/
theorem card_sourceRatioFiber_le_one_of_support_card_le_seventeen
    {α β : Equiv.Perm (Fin 10) → F} (hP : PartitionProp α β 7)
    (hK : LowMarginKernel α 4) (hnot : ¬ ∃ lam : F, β = lam • α)
    (hcard : (wordSupport α).card ≤ 17) (lam : F) :
    (sourceRatioFiber α β lam).card ≤ 1 := by
  have hbound := two_pow_add_card_sourceRatioFiber_le
    (t := 4) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
    (of_decide_eq_true rfl) hP hK hnot lam
  have hpow : (2 : ℕ) ^ 4 = 16 := by norm_num
  rw [hpow] at hbound
  have hfinal : (sourceRatioFiber α β lam).card ≤ 1 := by omega
  exact hfinal

/-- The pointwise ratio is injective on a source support of at most seventeen
words, unless the two vectors are globally proportional. -/
theorem ratio_injective_on_support_of_support_card_le_seventeen
    {α β : Equiv.Perm (Fin 10) → F} (hP : PartitionProp α β 7)
    (hK : LowMarginKernel α 4) (hnot : ¬ ∃ lam : F, β = lam • α)
    (hcard : (wordSupport α).card ≤ 17) :
    ∀ σ ∈ wordSupport α, ∀ τ ∈ wordSupport α,
      β σ / α σ = β τ / α τ → σ = τ := by
  intro σ hσ τ hτ hratio
  have hσne : α σ ≠ 0 := mem_wordSupport.mp hσ
  have hτne : α τ ≠ 0 := mem_wordSupport.mp hτ
  let lam : F := β σ / α σ
  have hσeq : β σ = lam * α σ := by
    dsimp only [lam]
    exact (div_mul_cancel₀ (β σ) hσne).symm
  have hτeq : β τ = lam * α τ := by
    calc
      β τ = (β τ / α τ) * α τ := (div_mul_cancel₀ (β τ) hτne).symm
      _ = lam * α τ := by rw [← hratio]
  have hσfiber : σ ∈ sourceRatioFiber α β lam :=
    Finset.mem_filter.mpr ⟨hσ, hσeq⟩
  have hτfiber : τ ∈ sourceRatioFiber α β lam :=
    Finset.mem_filter.mpr ⟨hτ, hτeq⟩
  have hsmall := card_sourceRatioFiber_le_one_of_support_card_le_seventeen
    hP hK hnot hcard lam
  exact Finset.card_le_one.mp hsmall σ hσfiber τ hτfiber

/-- A non-proportional seventeen-word depth-four pair over a finite field needs
at least seventeen scalars. -/
theorem seventeen_le_fintype_card_of_support_card_eq_seventeen [Fintype F]
    {α β : Equiv.Perm (Fin 10) → F} (hP : PartitionProp α β 7)
    (hK : LowMarginKernel α 4) (hnot : ¬ ∃ lam : F, β = lam • α)
    (hcard : (wordSupport α).card = 17) : 17 ≤ Fintype.card F := by
  let S : Finset (Equiv.Perm (Fin 10)) := wordSupport α
  let r : {σ // σ ∈ S} → F := fun σ => β σ.val / α σ.val
  have hr : Function.Injective r := by
    intro σ τ hστ
    apply Subtype.ext
    apply ratio_injective_on_support_of_support_card_le_seventeen
      hP hK hnot hcard.le σ.val σ.property τ.val τ.property
    exact hστ
  have hcardle : Fintype.card {σ // σ ∈ S} ≤ Fintype.card F :=
    Fintype.card_le_of_injective r hr
  have hScard : Fintype.card {σ // σ ∈ S} = 17 := by
    rw [Fintype.card_coe]
    exact hcard
  rw [hScard] at hcardle
  exact hcardle

/-- The seventeen-word case is closed over every finite field with at most
sixteen elements. -/
theorem exists_smul_of_support_card_eq_seventeen_of_fintype_card_le_sixteen
    [Fintype F] (hF : Fintype.card F ≤ 16)
    {α β : Equiv.Perm (Fin 10) → F} (hP : PartitionProp α β 7)
    (hK : LowMarginKernel α 4) (hcard : (wordSupport α).card = 17) :
    ∃ lam : F, β = lam • α := by
  by_contra hnot
  have hlarge := seventeen_le_fintype_card_of_support_card_eq_seventeen
    hP hK hnot hcard
  have hfinal : False := by omega
  exact hfinal

/-- At most five source-minimal detected four-sets can carry pairwise distinct
partition scalars. Unequal scalars rule out short links, hence any two sets in
this family meet in exactly one label and the second-moment bound applies. -/
theorem card_le_five_of_minimalDetected_four_of_pairwise_scalar_ne
    {α β : Equiv.Perm (Fin 10) → F}
    (hP : PartitionProp α β 7) (hK : LowMarginKernel α 4)
    (S : Finset (Finset (Fin 10)))
    (hmin : ∀ A ∈ S, MinimalDetected α A) (hcard : ∀ A ∈ S, A.card = 4)
    (lam : Finset (Fin 10) → F)
    (hlam : ∀ A ∈ S, ∀ σ, partSum β A σ = lam A * partSum α A σ)
    (hne : ∀ A ∈ S, ∀ B ∈ S, A ≠ B → lam A ≠ lam B) : S.card ≤ 5 := by
  apply @card_le_five_of_card_four_of_inter_one (Fin 10) _ (instDecidableEqFin 10)
    (of_decide_eq_true rfl) S hcard
  intro A hA B hB hAB
  apply Zpd.PaperM2.DepthFourLower.card_inter_eq_one_of_not_nearOrDisjoint
    (hcard A hA) (hcard B hB)
  intro hnear
  have heq : lam A = lam B :=
    Zpd.PaperM2.MixedRankExact.scalar_eq_of_shortLink hP hK
      (hmin A hA) (hmin B hB) hnear (hlam A hA) (hlam B hB)
  exact hne A hA B hB hAB heq

/-- A normalized zero-four/nonzero-five configuration with a zero-scalar B4
complement bridge requires at least 48 source support words. -/
theorem forty_eight_le_wordSupport_source_of_complement_four
    {α β : Equiv.Perm (Fin 10) → F}
    (hP : PartitionProp α β 7) (hK : LowMarginKernel α 4)
    {A T B : Finset (Fin 10)} {mu : F}
    (hconfig : ZeroFourFiveConfigurationAt α β A T mu)
    (hBmin : MinimalDetected α B) (hBcard : B.card = 4)
    (hBC : B ⊆ Aᶜ)
    (hB : ∀ σ, partSum β B σ = 0 * partSum α B σ) :
    48 ≤ (wordSupport α).card := by
  have hno : ∀ C : Finset (Fin 10), MinimalDetected β C → C.card ≠ 4 :=
    Zpd.PaperM2.NonzeroFourElimination.target_no_minimalDetected_card_four_of_complement_four
      hP hK hconfig hBmin hBcard hBC hB
  exact Zpd.PaperM2.TargetIncidence.forty_eight_le_coeffSupport_source_of_no_target_four
    hP hK hconfig hno

/-- Consequently the B4 normalized configuration is impossible below 48 source
support words. -/
theorem false_of_zeroFourFive_of_complement_four_of_source_card_lt_fortyEight
    {α β : Equiv.Perm (Fin 10) → F}
    (hP : PartitionProp α β 7) (hK : LowMarginKernel α 4)
    {A T B : Finset (Fin 10)} {mu : F}
    (hconfig : ZeroFourFiveConfigurationAt α β A T mu)
    (hBmin : MinimalDetected α B) (hBcard : B.card = 4)
    (hBC : B ⊆ Aᶜ)
    (hB : ∀ σ, partSum β B σ = 0 * partSum α B σ)
    (hcard : (wordSupport α).card < 48) : False := by
  have hlarge := forty_eight_le_wordSupport_source_of_complement_four
    hP hK hconfig hBmin hBcard hBC hB
  exact (Nat.not_le_of_gt hcard) hlarge

/-- Below 48 source support words, every zero-scalar minimal complement bridge
of the normalized zero four-set has cardinality five. -/
theorem complement_card_eq_five_of_source_card_lt_fortyEight
    {α β : Equiv.Perm (Fin 10) → F}
    (hP : PartitionProp α β 7) (hK : LowMarginKernel α 4)
    {A T B : Finset (Fin 10)} {mu : F}
    (hconfig : ZeroFourFiveConfigurationAt α β A T mu)
    (hBmin : MinimalDetected α B) (hBC : B ⊆ Aᶜ)
    (hB : ∀ σ, partSum β B σ = 0 * partSum α B σ)
    (hcard : (wordSupport α).card < 48) : B.card = 5 := by
  obtain ⟨hlower, hupper⟩ :=
    Zpd.PaperM2.MixedRankExact.card_bounds_of_lowMarginKernel_four hK hBmin
  have hnefour : B.card ≠ 4 := by
    intro hfour
    exact false_of_zeroFourFive_of_complement_four_of_source_card_lt_fortyEight
      hP hK hconfig hBmin hfour hBC hB hcard
  have hfinal : B.card = 5 := by omega
  exact hfinal

/-- Below 48 source support words, the normalized target has a source-minimal
four-set with a nonzero scalar; otherwise P135's support partition would
already force 48 words. -/
theorem exists_target_minimal_four_of_source_card_lt_fortyEight
    {α β : Equiv.Perm (Fin 10) → F}
    (hP : PartitionProp α β 7) (hK : LowMarginKernel α 4)
    {A T : Finset (Fin 10)} {mu : F}
    (hconfig : ZeroFourFiveConfigurationAt α β A T mu)
    (hcard : (wordSupport α).card < 48) :
    ∃ (C : Finset (Fin 10)) (lam : F), MinimalDetected β C ∧ C.card = 4 ∧
      MinimalDetected α C ∧
      (∀ σ, partSum β C σ = lam * partSum α C σ) ∧ lam ≠ 0 := by
  rcases Zpd.PaperM2.TargetIncidence.target_minimal_four_or_forty_eight_le_source
    hP hK hconfig with hfour | hlarge
  · exact hfour
  · have hfalse : False := (Nat.not_le_of_gt hcard) hlarge
    exact hfalse.elim

end Zpd.PaperM2.SupportFiberAudit
