import Research.Zpd.PaperNullstellensatzM2PluckerCompetitor
import Research.Zpd.PaperNullstellensatzM2SynchronizedCommonWord

/-!
# Support-resolved Plücker competitors and scalar switching

At a target-four rectangle, every word in the low block has zero residual.
Consequently a nonzero competing minor contains an actually nonzero source
coefficient on the low side and an actually nonzero residual coefficient on
the high side.  Both diagonal minors are nonzero as well.

A low ratio word also switches roles at every detected set carrying a
different scalar: it supports that set's residual.  At `(10,7)`, detected
sets of cardinality four or five therefore give an exact run-cover equality
certificate.  The canonical equality-case reduction turns this certificate
into a seven-label isolating union and a residual-detected five-set.

These are unconditional coefficient-level intermediate results.  They do not
assert `TargetMinimalFourExclusion` or a non-cycling global descent.
-/

open scoped BigOperators
open Classical

namespace Zpd.PaperM2.PluckerScalarSwitch

open Zpd.PaperM2.PartitionKernel
open Zpd.PaperM2.PluckerCompetitor

universe u
variable {F : Type u} [Field F]

/-- A source-supported word with pointwise ratio `lam` supports the residual
at every different scalar `mu`. -/
theorem residual_ne_zero_of_coeff_ratio_of_scalar_ne {m : ℕ}
    {α β : Equiv.Perm (Fin m) → F} {σ : Equiv.Perm (Fin m)} {lam mu : F}
    (hασ : α σ ≠ 0) (hβσ : β σ = lam * α σ) (hne : mu ≠ lam) :
    residual α β mu σ ≠ 0 := by
  have hmul : lam * α σ ≠ mu * α σ := by
    intro heq
    have hlammu : lam = mu := mul_right_cancel₀ hασ heq
    exact hne hlammu.symm
  change β σ - mu * α σ ≠ 0
  rw [hβσ]
  exact sub_ne_zero.mpr hmul

/-- At a detected four-set, a ratio word from a different scalar class has
exact run-cover cost seven and no odd gaps. -/
theorem residual_runCover_and_oddGap_of_coeff_ratio_of_scalar_ne_card_four
    {α β : Equiv.Perm (Fin 10) → F} (hP : PartitionProp α β 7)
    {E : Finset (Fin 10)} {σ : Equiv.Perm (Fin 10)} {lam mu : F}
    (hEdet : Detected α E) (hEcard : E.card = 4)
    (hE : ∀ τ, partSum β E τ = mu * partSum α E τ)
    (hασ : α σ ≠ 0) (hβσ : β σ = lam * α σ) (hne : mu ≠ lam) :
    residual α β mu σ ≠ 0 ∧ runCoverBound σ E = 7 ∧ oddGapCount E σ = 0 := by
  have hres : residual α β mu σ ≠ 0 :=
    residual_ne_zero_of_coeff_ratio_of_scalar_ne hασ hβσ hne
  obtain ⟨hbound, hodd⟩ :=
    Zpd.PaperM2.SynchronizedCommonWord.runCover_eq_and_oddGap_eq_zero_of_residual_ne_zero_of_card_four
      (q := 5) hP hEdet hEcard hE hres
  exact ⟨hres, hbound, hodd⟩

/-- At a detected five-set in ten labels, a ratio word from a different scalar
class has exact run-cover cost seven and odd-gap count one. -/
theorem residual_runCover_and_oddGap_of_coeff_ratio_of_scalar_ne_card_five
    {α β : Equiv.Perm (Fin 10) → F} (hP : PartitionProp α β 7)
    {E : Finset (Fin 10)} {σ : Equiv.Perm (Fin 10)} {lam mu : F}
    (hEdet : Detected α E) (hEcard : E.card = 5)
    (hE : ∀ τ, partSum β E τ = mu * partSum α E τ)
    (hασ : α σ ≠ 0) (hβσ : β σ = lam * α σ) (hne : mu ≠ lam) :
    residual α β mu σ ≠ 0 ∧ runCoverBound σ E = 7 ∧ oddGapCount E σ = 1 := by
  have hres : residual α β mu σ ≠ 0 :=
    residual_ne_zero_of_coeff_ratio_of_scalar_ne hασ hβσ hne
  have hge : 7 ≤ runCoverBound σ E :=
    Zpd.PaperM2.ResidualRunCover.le_runCoverBound_of_residual_apply_ne_zero
      hP hEdet hE hres
  have hle := runCoverBound_le_parity σ E
  rw [hEcard] at hle
  have hparity : (10 + 5) / 2 = 7 := rfl
  rw [hparity] at hle
  have hbound : runCoverBound σ E = 7 := Nat.le_antisymm hle hge
  have hid := Zpd.PaperM2.RunGap.two_mul_runCoverBound_add_oddGapCount σ E
  rw [hEcard, hbound] at hid
  change 14 + oddGapCount E σ = 15 at hid
  have hodd : oddGapCount E σ = 1 :=
    Nat.add_left_cancel (hid.trans (show 15 = 14 + 1 from rfl))
  exact ⟨hres, hbound, hodd⟩

/-- Uniform four-or-five form of the scalar-switch run certificate.  The
single equation `oddGapCount + 4 = E.card` is respectively `0` and `1` in the
two branches. -/
theorem residual_runCover_and_oddGap_of_coeff_ratio_of_scalar_ne
    {α β : Equiv.Perm (Fin 10) → F} (hP : PartitionProp α β 7)
    {E : Finset (Fin 10)} {σ : Equiv.Perm (Fin 10)} {lam mu : F}
    (hEdet : Detected α E) (hEcards : E.card = 4 ∨ E.card = 5)
    (hE : ∀ τ, partSum β E τ = mu * partSum α E τ)
    (hασ : α σ ≠ 0) (hβσ : β σ = lam * α σ) (hne : mu ≠ lam) :
    residual α β mu σ ≠ 0 ∧ runCoverBound σ E = 7 ∧
      oddGapCount E σ + 4 = E.card := by
  rcases hEcards with hEcard | hEcard
  · obtain ⟨hres, hbound, hodd⟩ :=
      residual_runCover_and_oddGap_of_coeff_ratio_of_scalar_ne_card_four
        hP hEdet hEcard hE hασ hβσ hne
    have hoddCard : oddGapCount E σ + 4 = E.card := by
      calc
        oddGapCount E σ + 4 = 0 + 4 := congrArg (· + 4) hodd
        _ = 4 := rfl
        _ = E.card := hEcard.symm
    exact ⟨hres, hbound, hoddCard⟩
  · obtain ⟨hres, hbound, hodd⟩ :=
      residual_runCover_and_oddGap_of_coeff_ratio_of_scalar_ne_card_five
        hP hEdet hEcard hE hασ hβσ hne
    have hoddCard : oddGapCount E σ + 4 = E.card := by
      calc
        oddGapCount E σ + 4 = 1 + 4 := congrArg (· + 4) hodd
        _ = 5 := rfl
        _ = E.card := hEcard.symm
    exact ⟨hres, hbound, hoddCard⟩

/-- **Scalar-switch equality certificate.**  A ratio word from another scalar
class supplies the input of the canonical equality-case reduction at every
detected four- or five-set.  The resulting five-set carries a scalar different
from that of the root. -/
theorem exists_equality_union_of_coeff_ratio_of_scalar_ne
    {α β : Equiv.Perm (Fin 10) → F} (hP : PartitionProp α β 7)
    {E : Finset (Fin 10)} {σ : Equiv.Perm (Fin 10)} {lam mu : F}
    (hEdet : Detected α E) (hEcards : E.card = 4 ∨ E.card = 5)
    (hE : ∀ τ, partSum β E τ = mu * partSum α E τ)
    (hασ : α σ ≠ 0) (hβσ : β σ = lam * α σ) (hne : mu ≠ lam) :
    ∃ (U V : Finset (Fin 10)) (lamV : F),
      E ⊆ U ∧ Isolates U σ ∧ U.card = 7 ∧
      V ⊆ U ∧ V.card = 5 ∧ Detected α V ∧
      Detected (residual α β mu) V ∧
      (∀ τ, partSum β V τ = lamV * partSum α V τ) ∧ lamV ≠ mu ∧
      U = E ∪ V ∧ (E ∩ V).card + 2 = E.card := by
  obtain ⟨hres, hbound, _hodd⟩ :=
    residual_runCover_and_oddGap_of_coeff_ratio_of_scalar_ne
      hP hEdet hEcards hE hασ hβσ hne
  exact Zpd.PaperM2.ResidualRunCover.exists_isolating_union_of_residual_apply_ne_zero_of_runCoverBound_eq
    (q := 5) hP hEdet hE hres hbound

/-- In a one-sided residual rectangle, a nonzero minor has explicit source
support on the left and residual support on the right. -/
theorem source_and_residual_ne_zero_of_competitor {m : ℕ}
    {α β : Equiv.Perm (Fin m) → F} {ρ η : Equiv.Perm (Fin m)} {lam : F}
    (hρzero : residual α β lam ρ = 0)
    (hminor : coeffMinor α β ρ η ≠ 0) :
    α ρ ≠ 0 ∧ residual α β lam η ≠ 0 := by
  have hprod : α ρ * residual α β lam η ≠ 0 := by
    rw [← coeffMinor_eq_mul_residual_of_residual_left lam hρzero]
    exact hminor
  have hαρ : α ρ ≠ 0 := by
    intro hzero
    apply hprod
    rw [hzero, zero_mul]
  have hρη : residual α β lam η ≠ 0 := by
    intro hzero
    apply hprod
    rw [hzero, mul_zero]
  exact ⟨hαρ, hρη⟩

/-- A residual-supported word is never isolated within its staircase block:
the local scalar equation makes the whole residual block sum vanish, so a
second, distinct word must support the residual. -/
theorem exists_fresh_residual_of_sameBlock {m : ℕ}
    {α β : Equiv.Perm (Fin m) → F} {C : Finset (Fin m)}
    {τ : Equiv.Perm (Fin m)} {lam : F}
    (hC : ∀ ρ, partSum β C ρ = lam * partSum α C ρ)
    (hτ : residual α β lam τ ≠ 0) :
    ∃ η : Equiv.Perm (Fin m),
      SameBlock C τ η ∧ η ≠ τ ∧ residual α β lam η ≠ 0 := by
  have hsum : partSum (residual α β lam) C τ = 0 := by
    rw [partSum_residual, hC τ]
    ring
  unfold partSum at hsum
  by_contra hno
  push Not at hno
  have hsingle :
      (Finset.univ.filter (fun η => SameBlock C τ η)).sum
        (fun η => residual α β lam η) = residual α β lam τ := by
    refine Finset.sum_eq_single τ ?_ ?_
    · intro η hη hηne
      have hblock : SameBlock C τ η := (Finset.mem_filter.mp hη).2
      exact hno η hblock hηne
    · intro hτmem
      exact (hτmem (Finset.mem_filter.mpr
        ⟨Finset.mem_univ τ, sameBlock_refl C τ⟩)).elim
  rw [hsingle] at hsum
  exact hτ hsum

/-- **Fresh high-side minor at a target four-set.**  The high endpoint can be
chosen strictly different from the original residual word, with unchanged
run-cover and odd-gap data.  This excludes singleton residual blocks; it does
not rule out cycling between two words. -/
theorem exists_targetFour_fresh_high_minor_card_four
    {α β : Equiv.Perm (Fin 10) → F} (hP : PartitionProp α β 7)
    {C : Finset (Fin 10)} {lam : F}
    (hCdet : Detected α C) (hCcard : C.card = 4)
    (hC : ∀ ρ, partSum β C ρ = lam * partSum α C ρ)
    {σ τ : Equiv.Perm (Fin 10)} (hασ : α σ ≠ 0)
    (hσrun : runCoverBound σ C < 7)
    (hτ : residual α β lam τ ≠ 0) :
    ∃ η : Equiv.Perm (Fin 10),
      SameBlock C τ η ∧ η ≠ τ ∧ residual α β lam η ≠ 0 ∧
      runCoverBound η C = 7 ∧ oddGapCount C η = 0 ∧
      coeffMinor α β σ τ ≠ 0 ∧ coeffMinor α β σ η ≠ 0 := by
  obtain ⟨η, hη, hηne, hηres⟩ := exists_fresh_residual_of_sameBlock hC hτ
  have hσzero : residual α β lam σ = 0 :=
    Zpd.PaperM2.ResidualRunCover.residual_apply_eq_zero_of_runCoverBound_lt
      hP hCdet hC hσrun
  obtain ⟨hηseven, hηodd⟩ :=
    Zpd.PaperM2.SynchronizedCommonWord.runCover_eq_and_oddGap_eq_zero_of_residual_ne_zero_of_card_four
      (q := 5) hP hCdet hCcard hC hηres
  have hστ : coeffMinor α β σ τ ≠ 0 :=
    coeffMinor_ne_zero_of_residual_left hσzero hασ hτ
  have hση : coeffMinor α β σ η ≠ 0 :=
    coeffMinor_ne_zero_of_residual_left hσzero hασ hηres
  exact ⟨η, hη, hηne, hηres, hηseven, hηodd, hστ, hση⟩

/-- **Support-resolved target-four Plücker competitor.**  Besides the P142
block and run conclusions, the new low word is source-supported, the new high
word is residual-supported, and both diagonal minors are nonzero. -/
theorem exists_targetFour_plucker_support_competitor_card_four
    {α β : Equiv.Perm (Fin 10) → F} (hP : PartitionProp α β 7)
    {C : Finset (Fin 10)} {lam : F}
    (hCdet : Detected α C) (hCcard : C.card = 4)
    (hC : ∀ ρ, partSum β C ρ = lam * partSum α C ρ)
    {σ τ : Equiv.Perm (Fin 10)} (hασ : α σ ≠ 0)
    (hσrun : runCoverBound σ C < 7)
    (hτ : residual α β lam τ ≠ 0) :
    ∃ ρ η : Equiv.Perm (Fin 10),
      SameBlock C σ ρ ∧ SameBlock C τ η ∧ (ρ ≠ σ ∨ η ≠ τ) ∧
      coeffMinor α β ρ η ≠ 0 ∧ α ρ ≠ 0 ∧ residual α β lam η ≠ 0 ∧
      β ρ = lam * α ρ ∧ runCoverBound ρ C < 7 ∧
      runCoverBound η C = 7 ∧ oddGapCount C η = 0 ∧
      coeffMinor α β σ η ≠ 0 ∧ coeffMinor α β ρ τ ≠ 0 := by
  obtain ⟨ρ, η, hρ, hη, hne, _hreverse, hcomp, hρlow, hηseven, hηodd,
    _hcross⟩ := exists_targetFour_plucker_competitor_card_four
      hP hCdet hCcard hC hασ hσrun hτ
  have hσzero : residual α β lam σ = 0 :=
    Zpd.PaperM2.ResidualRunCover.residual_apply_eq_zero_of_runCoverBound_lt
      hP hCdet hC hσrun
  have hρzero : residual α β lam ρ = 0 :=
    Zpd.PaperM2.ResidualRunCover.residual_apply_eq_zero_of_runCoverBound_lt
      hP hCdet hC hρlow
  obtain ⟨hαρ, hρη⟩ := source_and_residual_ne_zero_of_competitor hρzero hcomp
  have hβρ : β ρ = lam * α ρ := sub_eq_zero.mp hρzero
  have hση : coeffMinor α β σ η ≠ 0 :=
    coeffMinor_ne_zero_of_residual_left hσzero hασ hρη
  have hρτ : coeffMinor α β ρ τ ≠ 0 :=
    coeffMinor_ne_zero_of_residual_left hρzero hαρ hτ
  exact ⟨ρ, η, hρ, hη, hne, hcomp, hαρ, hρη, hβρ, hρlow, hηseven,
    hηodd, hση, hρτ⟩

/-- **Cross-root Plücker scalar switch.**  The low endpoint supplied by the
support-resolved competitor is an exact residual/run witness at every
detected four- or five-set with a different scalar. -/
theorem exists_targetFour_plucker_competitor_scalar_switch
    {α β : Equiv.Perm (Fin 10) → F} (hP : PartitionProp α β 7)
    {C E : Finset (Fin 10)} {lam mu : F}
    (hCdet : Detected α C) (hCcard : C.card = 4)
    (hC : ∀ ρ, partSum β C ρ = lam * partSum α C ρ)
    (hEdet : Detected α E) (hEcards : E.card = 4 ∨ E.card = 5)
    (hE : ∀ τ, partSum β E τ = mu * partSum α E τ) (hne : mu ≠ lam)
    {σ τ : Equiv.Perm (Fin 10)} (hασ : α σ ≠ 0)
    (hσrun : runCoverBound σ C < 7)
    (hτ : residual α β lam τ ≠ 0) :
    ∃ ρ η : Equiv.Perm (Fin 10),
      SameBlock C σ ρ ∧ SameBlock C τ η ∧ (ρ ≠ σ ∨ η ≠ τ) ∧
      coeffMinor α β ρ η ≠ 0 ∧ α ρ ≠ 0 ∧ residual α β lam η ≠ 0 ∧
      β ρ = lam * α ρ ∧ runCoverBound ρ C < 7 ∧
      runCoverBound η C = 7 ∧ oddGapCount C η = 0 ∧
      coeffMinor α β σ η ≠ 0 ∧ coeffMinor α β ρ τ ≠ 0 ∧
      residual α β mu ρ ≠ 0 ∧ runCoverBound ρ E = 7 ∧
      oddGapCount E ρ + 4 = E.card := by
  obtain ⟨ρ, η, hρ, hη, hnew, hcomp, hαρ, hρη, hβρ, hρlow, hηseven,
    hηodd, hση, hρτ⟩ := exists_targetFour_plucker_support_competitor_card_four
      hP hCdet hCcard hC hασ hσrun hτ
  obtain ⟨hρresE, hρrunE, hρoddE⟩ :=
    residual_runCover_and_oddGap_of_coeff_ratio_of_scalar_ne
      hP hEdet hEcards hE hαρ hβρ hne
  exact ⟨ρ, η, hρ, hη, hnew, hcomp, hαρ, hρη, hβρ, hρlow, hηseven,
    hηodd, hση, hρτ, hρresE, hρrunE, hρoddE⟩

end Zpd.PaperM2.PluckerScalarSwitch
