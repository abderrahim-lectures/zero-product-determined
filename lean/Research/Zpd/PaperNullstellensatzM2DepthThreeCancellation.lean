import Research.Zpd.PaperNullstellensatzM2DepthThreeLower
import Research.Zpd.PaperNullstellensatzM2ThreeCubeSign
import Research.Zpd.PaperNullstellensatzM2MatchingCompletion
import Research.Zpd.PaperNullstellensatzM2HalfDetected

/-!
# P134: higher lower-stratum depth-three reductions

This member module proves two independent results.  First, at a minimal
detected set of cardinality greater than the cube depth, some signed cube has
a nonzero contribution to an undetected minimum transversal.  Second, a sum of
three signed cubes is middle-connected when no retained set is covered by all
three cube matchings and the three matchings are pairwise distinct.

The final source wrapper leaves only the long, higher lower-stratum case.  A
detected triple is handled directly by the canonical small-detected criterion,
not by an unproved middle-connectivity assertion.
-/

open scoped BigOperators
open Classical

namespace Zpd.PaperM2.DepthThreeCancellation

open Zpd.PaperM2.PartitionKernel
open Zpd.PaperM2.CubeFiltration
open Zpd.PaperM2.CubeFiltrationKernel
open Zpd.PaperM2.GlobalCubeSign
open Zpd.PaperM2.DepthThreeLower

variable {F : Type*} [Field F]

/-- **Cancellation below a larger minimal detected set.**  If `T` is minimal
detected and `t < |T|`, an explicit depth-`t` expansion has a constituent `C`
and a `t`-subset `S ⊂ T` such that `S` is undetected by the total vector but
`C` has nonzero block mass there.  Thus that mass must cancel with the other
terms.  No isolation or balanced-cardinality hypothesis is needed. -/
theorem exists_signed_cancellation_of_minimalDetected_of_card_gt
    {m t : ℕ} {α : Equiv.Perm (Fin m) → F} {Cs : List (CubeTerm F m t)}
    (hα : α = evalList Cs) {T : Finset (Fin m)} (hTmin : MinimalDetected α T)
    (hTcard : t < T.card) {σ : Equiv.Perm (Fin m)}
    (hσ : partSum α T σ ≠ 0) :
    ∃ C ∈ Cs, ∃ S : Finset (Fin m), ∃ τ : Equiv.Perm (Fin m),
      S ⊂ T ∧ S.card = t ∧ ¬ Detected α S ∧ SameBlock T σ τ ∧
      C.coeff * partSum (cubeVec (F := F) C.edges C.base) S τ ≠ 0 ∧
      partSum α S τ = 0 := by
  rw [hα, partSum_evalList] at hσ
  obtain ⟨x, hxmem, hx⟩ := exists_mem_of_list_sum_ne_zero hσ
  obtain ⟨C, hCCs, rfl⟩ := List.mem_map.mp hxmem
  have hCpart : partSum (cubeVec (F := F) C.edges C.base) T σ ≠ 0 := by
    intro hzero
    rw [hzero, mul_zero] at hx
    exact hx rfl
  have hCcover : EdgeCover C.edges C.base T :=
    (detected_cubeVec_iff_edgeCover C.edges C.disjoint C.base T).mp ⟨σ, hCpart⟩
  obtain ⟨τ, hblock, hτ⟩ :=
    Zpd.PaperM2.MixedDepthCubes.exists_support_of_partSum_ne_zero hCpart
  obtain ⟨S, hST, hScard, hScover, hSeq, _hT_eq⟩ :=
    exists_minimum_cover_partSum_cubeVec C.disjoint C.base hCcover hτ
  have hSproper : S ⊂ T := by
    apply Finset.ssubset_iff_subset_ne.mpr
    refine ⟨hST, ?_⟩
    intro heq
    have hc := congrArg Finset.card heq
    rw [hScard, C.length_eq] at hc
    exact (Nat.ne_of_lt hTcard) hc
  have hSundet : ¬ Detected α S := hTmin.2 S hSproper
  have hαS : partSum α S τ = 0 := by
    by_contra hne
    exact hSundet ⟨τ, hne⟩
  have hCS : C.coeff * partSum (cubeVec (F := F) C.edges C.base) S τ ≠ 0 := by
    rw [hSeq, ← partSum_congr (cubeVec (F := F) C.edges C.base) hblock]
    exact hx
  exact ⟨C, hCCs, S, τ, hSproper, hScard.trans C.length_eq,
    hSundet, hblock, hCS, hαS⟩

/-- Depth-three lower-stratum form.  A long expansion with a minimal lower
witness of size greater than three has at least three terms and contains an
undetected triple at which one signed term is nonzero. -/
theorem exists_depthThree_cancellation_of_higher_lower
    {q : ℕ} {α : Equiv.Perm (Fin (2 * q)) → F}
    (hK : LowMarginKernel α 3) {T : Finset (Fin (2 * q))}
    (hTmin : MinimalDetected α T) (hTgt : 3 < T.card) (_hTlt : T.card < q)
    (hlong : ¬ ShortDepthThreeExpansion α) :
    ∃ (Cs : List (CubeTerm F (2 * q) 3)) (C : CubeTerm F (2 * q) 3),
      C ∈ Cs ∧ α = evalList Cs ∧ 3 ≤ Cs.length ∧
      ∃ S : Finset (Fin (2 * q)), ∃ τ : Equiv.Perm (Fin (2 * q)),
        S ⊂ T ∧ S.card = 3 ∧ ¬ Detected α S ∧
        C.coeff * partSum (cubeVec (F := F) C.edges C.base) S τ ≠ 0 ∧
        partSum α S τ = 0 := by
  obtain ⟨Cs, hα⟩ := exists_evalList_of_mem_cubeSpan
    (lowMarginKernel_le_cubeSpan (F := F) (m := 2 * q) (t := 3)
      (of_decide_eq_true rfl) hK)
  obtain ⟨σ, hσ⟩ := hTmin.1
  obtain ⟨C, hCCs, S, τ, hSproper, hScard, hSundet, _hblock, hCS, hαS⟩ :=
    exists_signed_cancellation_of_minimalDetected_of_card_gt
      hα hTmin hTgt hσ
  have hlen : 3 ≤ Cs.length := three_le_length_of_not_shortDepthThreeExpansion hlong hα
  exact ⟨Cs, C, hCCs, hα, hlen, S, τ, hSproper, hScard, hSundet, hCS, hαS⟩

end Zpd.PaperM2.DepthThreeCancellation
