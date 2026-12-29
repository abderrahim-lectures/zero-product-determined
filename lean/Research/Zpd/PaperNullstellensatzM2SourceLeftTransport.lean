import Research.Zpd.PaperNullstellensatzM2ThreeCycleJoin
import Research.Zpd.PaperNullstellensatzM2FixedTailJoin

/-!
# Left-translation transport for the source joining argument

The source proof first treats the identity endpoint and then says that only
minor adjustments are needed at an arbitrary first endpoint. This module
formalizes that adjustment. Left translation permutes the variable labels,
preserves matrix evaluations and zero-locus inclusions, and preserves the
relative transposition distance. Consequently the canonical single-cycle
exclusion applies with an arbitrary left translate of its two endpoints.
-/

open scoped BigOperators
open Equiv
open Classical

namespace Zpd.PaperM2.SourceLeftTransport

noncomputable section

variable {F : Type*} [Field F]

/-- Left translation of permutation coefficients. This is the coefficient
reindexing induced by permuting the variables in every multilinear word. -/
def leftTranslate {m : ℕ} (ψ : Equiv.Perm (Fin m))
    (α : Equiv.Perm (Fin m) → F) : Equiv.Perm (Fin m) → F :=
  fun σ => α (ψ⁻¹ * σ)

/-- Left translation of a scalar function on permutations. -/
def leftTranslateScalar {m : ℕ} (ψ : Equiv.Perm (Fin m))
    (lam : Equiv.Perm (Fin m) → F) : Equiv.Perm (Fin m) → F :=
  fun σ => lam (ψ⁻¹ * σ)

/-- Matrix evaluation is invariant under the simultaneous left translation of
coefficients and variable labels. -/
theorem evalPm_leftTranslate {m d : ℕ} (ψ : Equiv.Perm (Fin m))
    (α : Equiv.Perm (Fin m) → F)
    (x : Fin m → Matrix (Fin d) (Fin d) F) :
    Zpd.PaperM2.evalPm F m d (leftTranslate ψ α) x =
      Zpd.PaperM2.evalPm F m d α (fun i => x (ψ i)) := by
  unfold leftTranslate Zpd.PaperM2.evalPm
  rw [← Equiv.sum_comp (Equiv.mulLeft ψ⁻¹)
    (fun τ => α τ • Zpd.PaperM2.wordEvalPm F m d τ (fun j => x (ψ j)))]
  apply Finset.sum_congr rfl
  intro σ _hσ
  have hmul : (Equiv.mulLeft ψ⁻¹) σ = ψ⁻¹ * σ := rfl
  rw [hmul]
  have hword : Zpd.PaperM2.wordEvalPm F m d σ x =
      Zpd.PaperM2.wordEvalPm F m d (ψ⁻¹ * σ) (fun j => x (ψ j)) := by
    unfold Zpd.PaperM2.wordEvalPm
    apply congrArg (fun z : Fin m → Matrix (Fin d) (Fin d) F =>
      Zpd.PaperM2.wordProd m z)
    funext i
    simp only [Equiv.Perm.mul_apply]
    rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply]
  rw [hword]

/-- Left translation transports an inclusion of matrix zero loci. -/
theorem zPm_leftTranslate_subset {m d : ℕ} (ψ : Equiv.Perm (Fin m))
    {α β : Equiv.Perm (Fin m) → F}
    (hZ : Zpd.PaperM2.ZPm F m d α ⊆ Zpd.PaperM2.ZPm F m d β) :
    Zpd.PaperM2.ZPm F m d (leftTranslate ψ α) ⊆
      Zpd.PaperM2.ZPm F m d (leftTranslate ψ β) := by
  intro x hx
  change Zpd.PaperM2.evalPm F m d (leftTranslate ψ β) x = 0
  change Zpd.PaperM2.evalPm F m d (leftTranslate ψ α) x = 0 at hx
  rw [evalPm_leftTranslate] at hx ⊢
  exact hZ hx

/-- Relative transposition distance is invariant under common left
translation. The relative permutation becomes a conjugate. -/
theorem transpositionDistance_leftTranslate {m : ℕ} (ψ σ τ : Equiv.Perm (Fin m)) :
    Zpd.PaperM2.JoinDistance.transpositionDistance (ψ * σ) (ψ * τ) =
      Zpd.PaperM2.JoinDistance.transpositionDistance σ τ := by
  unfold Zpd.PaperM2.JoinDistance.transpositionDistance
  have hrelative : (ψ * τ) * (ψ * σ)⁻¹ = ψ * (τ * σ⁻¹) * ψ⁻¹ := by
    group
  rw [hrelative]
  exact Zpd.PaperM2.JoinDistance.transpositionRank_conj (τ * σ⁻¹) ψ

/-- The distance from the identity to a permutation is its transposition
rank. -/
theorem transpositionDistance_one {m : ℕ} (τ : Equiv.Perm (Fin m)) :
    Zpd.PaperM2.JoinDistance.transpositionDistance 1 τ =
      Zpd.PaperM2.JoinDistance.transpositionRank τ := by
  unfold Zpd.PaperM2.JoinDistance.transpositionDistance
  have hinv : (1 : Equiv.Perm (Fin m))⁻¹ = 1 := inv_one
  rw [hinv, mul_one]

/-- Exclusion of a closest unequal-scalar pair with endpoints `1` and `c`.
The distance formulation is common to all canonical joining gadgets. -/
def IdentityFullExclusion {n d : ℕ} (c : Equiv.Perm (Fin n)) : Prop :=
  ∀ (α β lam : Equiv.Perm (Fin n) → F), α 1 ≠ 0 → α c ≠ 0 →
    lam 1 ≠ lam c →
    (∀ π₁ π₂ : Equiv.Perm (Fin n), α π₁ ≠ 0 → α π₂ ≠ 0 →
      lam π₁ ≠ lam π₂ →
        Zpd.PaperM2.JoinDistance.transpositionDistance 1 c ≤
          Zpd.PaperM2.JoinDistance.transpositionDistance π₁ π₂) →
    (∀ σ, β σ = lam σ * α σ) →
    Zpd.PaperM2.ZPm F n d α ⊆ Zpd.PaperM2.ZPm F n d β → False

/-- Left translation transports any identity/full-endpoint exclusion to the
same full endpoint with an arbitrary first endpoint. -/
theorem identityFullExclusion_leftTranslate {n d : ℕ}
    (ψ c : Equiv.Perm (Fin n))
    (h : IdentityFullExclusion (F := F) (d := d) c)
    (α β lam : Equiv.Perm (Fin n) → F)
    (hασ : α ψ ≠ 0) (hατ : α (ψ * c) ≠ 0)
    (hst : lam ψ ≠ lam (ψ * c))
    (hmin : ∀ π₁ π₂ : Equiv.Perm (Fin n), α π₁ ≠ 0 → α π₂ ≠ 0 →
      lam π₁ ≠ lam π₂ →
        Zpd.PaperM2.JoinDistance.transpositionDistance ψ (ψ * c) ≤
          Zpd.PaperM2.JoinDistance.transpositionDistance π₁ π₂)
    (hβ : ∀ σ, β σ = lam σ * α σ)
    (hZ : Zpd.PaperM2.ZPm F n d α ⊆ Zpd.PaperM2.ZPm F n d β) : False := by
  let a : Equiv.Perm (Fin n) → F := leftTranslate ψ⁻¹ α
  let b : Equiv.Perm (Fin n) → F := leftTranslate ψ⁻¹ β
  let l : Equiv.Perm (Fin n) → F := leftTranslateScalar ψ⁻¹ lam
  have haσ : a 1 ≠ 0 := by
    change α ((ψ⁻¹)⁻¹ * 1) ≠ 0
    rw [inv_inv, mul_one]
    exact hασ
  have haτ : a c ≠ 0 := by
    change α ((ψ⁻¹)⁻¹ * c) ≠ 0
    rw [inv_inv]
    exact hατ
  have hstl : l 1 ≠ l c := by
    change lam ((ψ⁻¹)⁻¹ * 1) ≠ lam ((ψ⁻¹)⁻¹ * c)
    rw [inv_inv, mul_one]
    exact hst
  have hminl : ∀ π₁ π₂ : Equiv.Perm (Fin n), a π₁ ≠ 0 → a π₂ ≠ 0 →
      l π₁ ≠ l π₂ →
        Zpd.PaperM2.JoinDistance.transpositionDistance 1 c ≤
          Zpd.PaperM2.JoinDistance.transpositionDistance π₁ π₂ := by
    intro π₁ π₂ hπ₁ hπ₂ hl
    change α ((ψ⁻¹)⁻¹ * π₁) ≠ 0 at hπ₁
    change α ((ψ⁻¹)⁻¹ * π₂) ≠ 0 at hπ₂
    change lam ((ψ⁻¹)⁻¹ * π₁) ≠ lam ((ψ⁻¹)⁻¹ * π₂) at hl
    rw [inv_inv] at hπ₁ hπ₂ hl
    have hpair := hmin (ψ * π₁) (ψ * π₂) hπ₁ hπ₂ hl
    have hleft : Zpd.PaperM2.JoinDistance.transpositionDistance ψ (ψ * c) =
        Zpd.PaperM2.JoinDistance.transpositionDistance 1 c := by
      have ht := transpositionDistance_leftTranslate ψ 1 c
      rw [mul_one] at ht
      exact ht
    have hright := transpositionDistance_leftTranslate ψ π₁ π₂
    rw [hleft, hright] at hpair
    exact hpair
  have hβb : ∀ σ, b σ = l σ * a σ := by
    intro σ
    change β ((ψ⁻¹)⁻¹ * σ) =
      lam ((ψ⁻¹)⁻¹ * σ) * α ((ψ⁻¹)⁻¹ * σ)
    exact hβ ((ψ⁻¹)⁻¹ * σ)
  have hZab : Zpd.PaperM2.ZPm F n d a ⊆ Zpd.PaperM2.ZPm F n d b := by
    exact zPm_leftTranslate_subset ψ⁻¹ hZ
  exact h a b l haσ haτ hstl hminl hβb hZab

/-- **Arbitrary-first-endpoint single-cycle exclusion.** Left translation
turns the canonical identity/full-cycle pair into `ψ` and `ψ * c`, while
preserving every closest-pair hypothesis and the matrix zero-locus inclusion.
-/
theorem false_of_minimal_scalar_pair_leftSingleCycle_exactDistance
    {n d : ℕ} (ψ : Equiv.Perm (Fin n)) (hn : 3 ≤ n) (hm : n < 2 * d - 3)
    (α β lam : Equiv.Perm (Fin n) → F)
    (hασ : α ψ ≠ 0)
    (hατ : α (ψ * TwoCycleJoin.localFullCycle n) ≠ 0)
    (hst : lam ψ ≠ lam (ψ * TwoCycleJoin.localFullCycle n))
    (hmin : ∀ π₁ π₂ : Equiv.Perm (Fin n), α π₁ ≠ 0 → α π₂ ≠ 0 →
      lam π₁ ≠ lam π₂ →
        Zpd.PaperM2.JoinDistance.transpositionDistance ψ
          (ψ * TwoCycleJoin.localFullCycle n) ≤
        Zpd.PaperM2.JoinDistance.transpositionDistance π₁ π₂)
    (hβ : ∀ σ, β σ = lam σ * α σ)
    (hZ : Zpd.PaperM2.ZPm F n d α ⊆ Zpd.PaperM2.ZPm F n d β) : False := by
  let a : Equiv.Perm (Fin n) → F := leftTranslate ψ⁻¹ α
  let b : Equiv.Perm (Fin n) → F := leftTranslate ψ⁻¹ β
  let l : Equiv.Perm (Fin n) → F := leftTranslateScalar ψ⁻¹ lam
  have haσ : a 1 ≠ 0 := by
    change α ((ψ⁻¹)⁻¹ * 1) ≠ 0
    simpa only [inv_inv, mul_one] using hασ
  have haτ : a (TwoCycleJoin.localFullCycle n) ≠ 0 := by
    change α ((ψ⁻¹)⁻¹ * TwoCycleJoin.localFullCycle n) ≠ 0
    simpa only [inv_inv] using hατ
  have hstl : l 1 ≠ l (TwoCycleJoin.localFullCycle n) := by
    change lam ((ψ⁻¹)⁻¹ * 1) ≠
      lam ((ψ⁻¹)⁻¹ * TwoCycleJoin.localFullCycle n)
    simpa only [inv_inv, mul_one] using hst
  have hminl : ∀ π₁ π₂ : Equiv.Perm (Fin n), a π₁ ≠ 0 → a π₂ ≠ 0 →
      l π₁ ≠ l π₂ →
        Zpd.PaperM2.JoinDistance.transpositionRank
          (TwoCycleJoin.localFullCycle n) ≤
        Zpd.PaperM2.JoinDistance.transpositionRank (π₂ * π₁⁻¹) := by
    intro π₁ π₂ hπ₁ hπ₂ hl
    change α ((ψ⁻¹)⁻¹ * π₁) ≠ 0 at hπ₁
    change α ((ψ⁻¹)⁻¹ * π₂) ≠ 0 at hπ₂
    change lam ((ψ⁻¹)⁻¹ * π₁) ≠ lam ((ψ⁻¹)⁻¹ * π₂) at hl
    simp only [inv_inv] at hπ₁ hπ₂ hl
    have hpair := hmin (ψ * π₁) (ψ * π₂) hπ₁ hπ₂ hl
    have hleft : Zpd.PaperM2.JoinDistance.transpositionDistance ψ
        (ψ * TwoCycleJoin.localFullCycle n) =
        Zpd.PaperM2.JoinDistance.transpositionRank
          (TwoCycleJoin.localFullCycle n) := by
      rw [← transpositionDistance_one (TwoCycleJoin.localFullCycle n)]
      simpa only [mul_one] using
        (transpositionDistance_leftTranslate ψ 1 (TwoCycleJoin.localFullCycle n))
    have hright : Zpd.PaperM2.JoinDistance.transpositionDistance
        (ψ * π₁) (ψ * π₂) =
        Zpd.PaperM2.JoinDistance.transpositionRank (π₂ * π₁⁻¹) := by
      exact transpositionDistance_leftTranslate ψ π₁ π₂
    rw [hleft, hright] at hpair
    exact hpair
  have hβb : ∀ σ, b σ = l σ * a σ := by
    intro σ
    change β ((ψ⁻¹)⁻¹ * σ) =
      lam ((ψ⁻¹)⁻¹ * σ) * α ((ψ⁻¹)⁻¹ * σ)
    exact hβ ((ψ⁻¹)⁻¹ * σ)
  have hZab : Zpd.PaperM2.ZPm F n d a ⊆ Zpd.PaperM2.ZPm F n d b := by
    exact zPm_leftTranslate_subset ψ⁻¹ hZ
  exact TwoCycleJoin.false_of_minimal_scalar_pair_standardSingleCycle_exactDistance
    hn hm a b l haσ haτ hstl hminl hβb hZab

/-- **Arbitrary-first-endpoint two-cycle exclusion with a fixed tail.**  The
canonical matrix construction is used only at the identity endpoint; left
translation supplies every other first endpoint with the same relative cycle.
-/
theorem false_of_minimal_scalar_pair_leftTwoCycleTail_exactDistance
    {n₁ n₂ d r : ℕ} (ψ : Equiv.Perm (Fin (n₁ + n₂ + (r + 1))))
    (hn₁ : 3 ≤ n₁) (hn₂ : 3 ≤ n₂)
    (hd : TwoCycleFixedTail.activeTerminal n₁ n₂ + (r + 2) / 2 ≤ d)
    (α β lam : Equiv.Perm (Fin (n₁ + n₂ + (r + 1))) → F)
    (hασ : α ψ ≠ 0)
    (hατ : α (ψ * TwoCycleFixedTail.twoCycleTailFull
      (n₁ := n₁) (n₂ := n₂) (r := r)) ≠ 0)
    (hst : lam ψ ≠ lam (ψ * TwoCycleFixedTail.twoCycleTailFull
      (n₁ := n₁) (n₂ := n₂) (r := r)))
    (hmin : ∀ π₁ π₂ : Equiv.Perm (Fin (n₁ + n₂ + (r + 1))),
      α π₁ ≠ 0 → α π₂ ≠ 0 → lam π₁ ≠ lam π₂ →
        Zpd.PaperM2.JoinDistance.transpositionDistance ψ
          (ψ * TwoCycleFixedTail.twoCycleTailFull
            (n₁ := n₁) (n₂ := n₂) (r := r)) ≤
        Zpd.PaperM2.JoinDistance.transpositionDistance π₁ π₂)
    (hβ : ∀ σ, β σ = lam σ * α σ)
    (hZ : Zpd.PaperM2.ZPm F (n₁ + n₂ + (r + 1)) (d + 1) α ⊆
      Zpd.PaperM2.ZPm F (n₁ + n₂ + (r + 1)) (d + 1) β) : False := by
  have hbase : IdentityFullExclusion (F := F) (d := d + 1)
      (TwoCycleFixedTail.twoCycleTailFull (n₁ := n₁) (n₂ := n₂) (r := r)) := by
    intro a b l haId haFull hst' hmin' hβ' hZ'
    apply TwoCycleFixedTail.false_of_minimal_scalar_pair_twoCycleTail_exactDistance
      hn₁ hn₂ hd a b l haId haFull hst' _ hβ' hZ'
    intro π₁ π₂ hπ₁ hπ₂ hl
    have hpair := hmin' π₁ π₂ hπ₁ hπ₂ hl
    rw [transpositionDistance_one] at hpair
    exact hpair
  exact identityFullExclusion_leftTranslate ψ
    (TwoCycleFixedTail.twoCycleTailFull (n₁ := n₁) (n₂ := n₂) (r := r))
    hbase α β lam hασ hατ hst hmin hβ hZ

/-- **Arbitrary-first-endpoint three-cycle exclusion.**  The vertex and source
range budgets are exactly those of the canonical three-cycle theorem. -/
theorem false_of_minimal_scalar_pair_leftThreeCycle_exactDistance
    {n₁ n₂ n₃ d : ℕ} (ψ : Equiv.Perm (Fin (n₁ + n₂ + n₃)))
    (hn₁ : 3 ≤ n₁) (hn₂ : 3 ≤ n₂) (hn₃ : 3 ≤ n₃)
    (hd : 0 < d) (hterminal : ThreeCycleJoin.threeCycleTerminal n₁ n₂ n₃ < d)
    (hm₁₂ : n₁ + n₂ < 2 * d - 3)
    (α β lam : Equiv.Perm (Fin (n₁ + n₂ + n₃)) → F)
    (hασ : α ψ ≠ 0)
    (hατ : α (ψ * ThreeCycleJoin.threeCycleFull
      (n₁ := n₁) (n₂ := n₂) (n₃ := n₃)) ≠ 0)
    (hst : lam ψ ≠ lam (ψ * ThreeCycleJoin.threeCycleFull
      (n₁ := n₁) (n₂ := n₂) (n₃ := n₃)))
    (hmin : ∀ π₁ π₂ : Equiv.Perm (Fin (n₁ + n₂ + n₃)),
      α π₁ ≠ 0 → α π₂ ≠ 0 → lam π₁ ≠ lam π₂ →
        Zpd.PaperM2.JoinDistance.transpositionDistance ψ
          (ψ * ThreeCycleJoin.threeCycleFull
            (n₁ := n₁) (n₂ := n₂) (n₃ := n₃)) ≤
        Zpd.PaperM2.JoinDistance.transpositionDistance π₁ π₂)
    (hβ : ∀ σ, β σ = lam σ * α σ)
    (hZ : Zpd.PaperM2.ZPm F (n₁ + n₂ + n₃) d α ⊆
      Zpd.PaperM2.ZPm F (n₁ + n₂ + n₃) d β) : False := by
  have hbase : IdentityFullExclusion (F := F) (d := d)
      (ThreeCycleJoin.threeCycleFull (n₁ := n₁) (n₂ := n₂) (n₃ := n₃)) := by
    intro a b l haId haFull hst' hmin' hβ' hZ'
    apply ThreeCycleJoin.false_of_minimal_scalar_pair_standardThreeCycle_exactDistance
      hn₁ hn₂ hn₃ hd hterminal hm₁₂ a b l haId haFull hst' _ hβ' hZ'
    intro π₁ π₂ hπ₁ hπ₂ hl
    have hpair := hmin' π₁ π₂ hπ₁ hπ₂ hl
    rw [transpositionDistance_one] at hpair
    exact hpair
  exact identityFullExclusion_leftTranslate ψ
    (ThreeCycleJoin.threeCycleFull (n₁ := n₁) (n₂ := n₂) (n₃ := n₃))
    hbase α β lam hασ hατ hst hmin hβ hZ

/-- **Arbitrary-first-endpoint all-transposition exclusion with a fixed
staircase tail.**  The exact endpoint distance remains `k + 2`. -/
theorem false_of_minimal_scalar_pair_leftAllTranspositions_fixedTail
    {k d r : ℕ} (ψ : Equiv.Perm (Fin (2 * (k + 2) + (r + 1))))
    (hd : k + 1 + (r + 2) / 2 ≤ d)
    (α β lam : Equiv.Perm (Fin (2 * (k + 2) + (r + 1))) → F)
    (hασ : α ψ ≠ 0)
    (hατ : α (ψ * SourceTranspositionJoin.wordPerm
      (2 * (k + 2) + (r + 1)) (SourceTranspositionJoin.fullTail k r)) ≠ 0)
    (hst : lam ψ ≠ lam (ψ * SourceTranspositionJoin.wordPerm
      (2 * (k + 2) + (r + 1)) (SourceTranspositionJoin.fullTail k r)))
    (hmin : ∀ π₁ π₂ : Equiv.Perm (Fin (2 * (k + 2) + (r + 1))),
      α π₁ ≠ 0 → α π₂ ≠ 0 → lam π₁ ≠ lam π₂ →
        k + 2 ≤ Zpd.PaperM2.JoinDistance.transpositionDistance π₁ π₂)
    (hβ : ∀ σ, β σ = lam σ * α σ)
    (hZ : Zpd.PaperM2.ZPm F (2 * (k + 2) + (r + 1)) (d + 1) α ⊆
      Zpd.PaperM2.ZPm F (2 * (k + 2) + (r + 1)) (d + 1) β) : False := by
  have hbase : IdentityFullExclusion (F := F) (d := d + 1)
      (SourceTranspositionJoin.wordPerm (2 * (k + 2) + (r + 1))
        (SourceTranspositionJoin.fullTail k r)) := by
    intro a b l haId haFull hst' hmin' hβ' hZ'
    apply SourceTranspositionJoin.false_of_minimal_scalar_pair_allTranspositions_fixedTail
      hd a b l haId haFull hst' _ hβ' hZ'
    intro π₁ π₂ hπ₁ hπ₂ hl
    have hpair := hmin' π₁ π₂ hπ₁ hπ₂ hl
    rw [SourceTranspositionJoin.transpositionDistance_one_fullTail] at hpair
    exact hpair
  apply identityFullExclusion_leftTranslate ψ
    (SourceTranspositionJoin.wordPerm (2 * (k + 2) + (r + 1))
      (SourceTranspositionJoin.fullTail k r))
    hbase α β lam hασ hατ hst _ hβ hZ
  intro π₁ π₂ hπ₁ hπ₂ hl
  have hpair := hmin π₁ π₂ hπ₁ hπ₂ hl
  have hendpoint : Zpd.PaperM2.JoinDistance.transpositionDistance ψ
      (ψ * SourceTranspositionJoin.wordPerm (2 * (k + 2) + (r + 1))
        (SourceTranspositionJoin.fullTail k r)) = k + 2 := by
    have ht := transpositionDistance_leftTranslate ψ 1
      (SourceTranspositionJoin.wordPerm (2 * (k + 2) + (r + 1))
        (SourceTranspositionJoin.fullTail k r))
    rw [mul_one, SourceTranspositionJoin.transpositionDistance_one_fullTail] at ht
    exact ht
  rw [hendpoint]
  exact hpair

/-- **Arbitrary-first-endpoint contiguous all-transposition exclusion.**  This
is the no-fixed-tail counterpart of the preceding theorem. -/
theorem false_of_minimal_scalar_pair_leftAllTranspositions
    {k d : ℕ} (ψ : Equiv.Perm (Fin (2 * (k + 2)))) (hd : k + 2 ≤ d)
    (α β lam : Equiv.Perm (Fin (2 * (k + 2))) → F)
    (hασ : α ψ ≠ 0)
    (hατ : α (ψ * SourceTranspositionJoin.wordPerm (2 * (k + 2))
      (SourceTranspositionJoin.fullWord k)) ≠ 0)
    (hst : lam ψ ≠ lam (ψ * SourceTranspositionJoin.wordPerm (2 * (k + 2))
      (SourceTranspositionJoin.fullWord k)))
    (hmin : ∀ π₁ π₂ : Equiv.Perm (Fin (2 * (k + 2))),
      α π₁ ≠ 0 → α π₂ ≠ 0 → lam π₁ ≠ lam π₂ →
        k + 2 ≤ Zpd.PaperM2.JoinDistance.transpositionDistance π₁ π₂)
    (hβ : ∀ σ, β σ = lam σ * α σ)
    (hZ : Zpd.PaperM2.ZPm F (2 * (k + 2)) (d + 1) α ⊆
      Zpd.PaperM2.ZPm F (2 * (k + 2)) (d + 1) β) : False := by
  have hbase : IdentityFullExclusion (F := F) (d := d + 1)
      (SourceTranspositionJoin.wordPerm (2 * (k + 2))
        (SourceTranspositionJoin.fullWord k)) := by
    intro a b l haId haFull hst' hmin' hβ' hZ'
    apply SourceTranspositionJoin.false_of_minimal_scalar_pair_allTranspositions
      hd a b l haId haFull hst' _ hβ' hZ'
    intro π₁ π₂ hπ₁ hπ₂ hl
    have hpair := hmin' π₁ π₂ hπ₁ hπ₂ hl
    rw [SourceTranspositionJoin.transpositionDistance_one_full] at hpair
    exact hpair
  apply identityFullExclusion_leftTranslate ψ
    (SourceTranspositionJoin.wordPerm (2 * (k + 2))
      (SourceTranspositionJoin.fullWord k))
    hbase α β lam hασ hατ hst _ hβ hZ
  intro π₁ π₂ hπ₁ hπ₂ hl
  have hpair := hmin π₁ π₂ hπ₁ hπ₂ hl
  have hendpoint : Zpd.PaperM2.JoinDistance.transpositionDistance ψ
      (ψ * SourceTranspositionJoin.wordPerm (2 * (k + 2))
        (SourceTranspositionJoin.fullWord k)) = k + 2 := by
    have ht := transpositionDistance_leftTranslate ψ 1
      (SourceTranspositionJoin.wordPerm (2 * (k + 2))
        (SourceTranspositionJoin.fullWord k))
    rw [mul_one, SourceTranspositionJoin.transpositionDistance_one_full] at ht
    exact ht
  rw [hendpoint]
  exact hpair

end

end Zpd.PaperM2.SourceLeftTransport

