import Research.Zpd.PaperNullstellensatzM2CubeTransversalUnique

/-!
# Unique erasures for cubes at a complementary-isolated word

At a word isolated by a balanced set `T` and its complement, a nonzero cube
with `t` edges has one minimum transversal in a `(t+1)`-label set `T`.  We write
that transversal as `T.erase x`.  Its block sum is the full cube value; every
other erasure has zero block sum.  A final packet combines this termwise fact
with all the zero erasure equations of a minimal detected balanced set.
-/

open scoped BigOperators
open Classical

namespace Zpd.PaperM2.BalancedCubeErasure

open Zpd.PaperM2.PartitionKernel
open Zpd.PaperM2.CubeFiltration
open Zpd.PaperM2.CubeFiltrationKernel
open Zpd.PaperM2.GlobalCubeSign
open Zpd.PaperM2.CubeTransversalUnique

variable {F : Type*} [Field F]

/-- **Unique cube erasure.**  If `T` has `t+1` labels and isolates `σ` together
with its complement, every nonzero depth-`t` cube at `σ` has a unique omitted
label `x ∈ T`.  The erasure of `x` carries the full isolated value, and every
other erasure has zero block sum. -/
theorem exists_unique_erase_partSum_cubeVec_of_isolates_compl {m t : ℕ}
    (C : CubeTerm F m t) {T : Finset (Fin m)} {σ : Equiv.Perm (Fin m)}
    (hTcard : T.card = t + 1)
    (hTisol : Isolates T σ) (hTCisol : Isolates Tᶜ σ)
    (hσ : cubeVec (F := F) C.edges C.base σ ≠ 0) :
    ∃ x ∈ T,
      partSum (cubeVec (F := F) C.edges C.base) T σ =
        cubeVec (F := F) C.edges C.base σ ∧
      partSum (cubeVec (F := F) C.edges C.base) (T.erase x) σ =
        cubeVec (F := F) C.edges C.base σ ∧
      (∀ y ∈ T, y ≠ x →
        partSum (cubeVec (F := F) C.edges C.base) (T.erase y) σ = 0) ∧
      (∀ y ∈ T,
        partSum (cubeVec (F := F) C.edges C.base) (T.erase y) σ =
          cubeVec (F := F) C.edges C.base σ → y = x) := by
  have hcoverT : EdgeCover C.edges C.base T :=
    edgeCover_of_isolates_of_cubeVec_ne_zero C.disjoint C.base hTisol hσ
  obtain ⟨S, hST, hScard, hScover, hSeq, hTeq⟩ :=
    exists_minimum_cover_partSum_cubeVec C.disjoint C.base hcoverT hσ
  have hScardT : S.card = t := by
    calc
      S.card = C.edges.length := hScard
      _ = t := C.length_eq
  have heraseCard : ∀ z ∈ T, (T.erase z).card = t := by
    intro z hz
    calc
      (T.erase z).card = T.card - 1 := Finset.card_erase_of_mem hz
      _ = (t + 1) - 1 := by rw [hTcard]
      _ = t := Nat.add_sub_cancel t 1
  have hSproper : S ⊂ T := by
    apply Finset.ssubset_iff_subset_ne.mpr
    refine ⟨hST, ?_⟩
    intro hEq
    have hc := congrArg Finset.card hEq
    rw [hScardT, hTcard] at hc
    have hfalse : t ≠ t + 1 := fun h => (Nat.succ_ne_self t) h.symm
    exact hfalse hc
  obtain ⟨x, hxT, hSsub⟩ := Finset.ssubset_iff_exists_subset_erase.mp hSproper
  have hSx : S = T.erase x := by
    apply Finset.eq_of_subset_of_card_le hSsub
    rw [heraseCard x hxT, hScardT]
  have hxCover : EdgeCover C.edges C.base (T.erase x) := by
    rw [← hSx]
    exact hScover
  have hxPart : partSum (cubeVec (F := F) C.edges C.base) (T.erase x) σ =
      cubeVec (F := F) C.edges C.base σ := by
    rw [← hSx, hSeq, hTeq]
  have hzero : ∀ y ∈ T, y ≠ x →
      partSum (cubeVec (F := F) C.edges C.base) (T.erase y) σ = 0 := by
    intro y hyT hyx
    have hne : T.erase y ≠ T.erase x := by
      intro hEq
      have hxOther : x ∈ T.erase y :=
        Finset.mem_erase.mpr ⟨Ne.symm hyx, hxT⟩
      rw [hEq] at hxOther
      exact (Finset.mem_erase.mp hxOther).1 rfl
    apply partSum_cubeVec_eq_zero_of_ne_minimum_transversal
      C hTisol hTCisol hσ (Finset.erase_subset y T) ((heraseCard y hyT).trans C.length_eq.symm)
      (Finset.erase_subset x T) ((heraseCard x hxT).trans C.length_eq.symm) hxCover hne σ
  have hunique : ∀ y ∈ T,
      partSum (cubeVec (F := F) C.edges C.base) (T.erase y) σ =
        cubeVec (F := F) C.edges C.base σ → y = x := by
    intro y hyT hyPart
    by_contra hyx
    have hz := hzero y hyT hyx
    rw [hyPart] at hz
    exact hσ hz
  exact ⟨x, hxT, hTeq, hxPart, hzero, hunique⟩

/-- **Coherent erasure packet for a minimal balanced set.**  The total block
sum is the signed sum of the isolated cube coefficients, every erasure of the
minimal detected set is undetected, and every nonzero constituent has the
unique-erasure behavior of the previous theorem. -/
theorem erase_packet_of_minimalDetected_balanced {m t : ℕ}
    {α : Equiv.Perm (Fin m) → F} {Cs : List (CubeTerm F m t)}
    {T : Finset (Fin m)} {σ : Equiv.Perm (Fin m)}
    (hα : α = evalList Cs) (hTmin : MinimalDetected α T)
    (hTcard : T.card = t + 1)
    (hTisol : Isolates T σ) (hTCisol : Isolates Tᶜ σ) :
    partSum α T σ = (Cs.map (fun C => C.coeff *
      cubeVec (F := F) C.edges C.base σ)).sum ∧
    (∀ x ∈ T, partSum α (T.erase x) σ = 0) ∧
    (∀ C ∈ Cs, cubeVec (F := F) C.edges C.base σ ≠ 0 →
      ∃ x ∈ T,
        partSum (cubeVec (F := F) C.edges C.base) (T.erase x) σ =
          cubeVec (F := F) C.edges C.base σ ∧
        (∀ y ∈ T, y ≠ x →
          partSum (cubeVec (F := F) C.edges C.base) (T.erase y) σ = 0)) := by
  have hmap : Cs.map (fun C => C.coeff *
      partSum (cubeVec (F := F) C.edges C.base) T σ) =
      Cs.map (fun C => C.coeff * cubeVec (F := F) C.edges C.base σ) := by
    apply List.map_congr_left
    intro C _hC
    rw [partSum_of_singleton _ hTisol]
  have htotal : partSum α T σ = (Cs.map (fun C => C.coeff *
      cubeVec (F := F) C.edges C.base σ)).sum := by
    rw [hα, partSum_evalList, hmap]
  have herases : ∀ x ∈ T, partSum α (T.erase x) σ = 0 := by
    intro x hxT
    have hnot : ¬ Detected α (T.erase x) :=
      hTmin.2 (T.erase x) (Finset.erase_ssubset hxT)
    by_contra hne
    exact hnot ⟨σ, hne⟩
  have hterms : ∀ C ∈ Cs, cubeVec (F := F) C.edges C.base σ ≠ 0 →
      ∃ x ∈ T,
        partSum (cubeVec (F := F) C.edges C.base) (T.erase x) σ =
          cubeVec (F := F) C.edges C.base σ ∧
        (∀ y ∈ T, y ≠ x →
          partSum (cubeVec (F := F) C.edges C.base) (T.erase y) σ = 0) := by
    intro C _hC hσ
    obtain ⟨x, hxT, _hTeq, hxPart, hzero, _hunique⟩ :=
      exists_unique_erase_partSum_cubeVec_of_isolates_compl
        C hTcard hTisol hTCisol hσ
    exact ⟨x, hxT, hxPart, hzero⟩
  exact ⟨htotal, herases, hterms⟩

end Zpd.PaperM2.BalancedCubeErasure
