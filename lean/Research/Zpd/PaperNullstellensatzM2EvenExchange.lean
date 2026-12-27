import Research.Zpd.PaperNullstellensatzM2SourceReduction
import Research.Zpd.PaperNullstellensatzM2BlockAscent

open scoped BigOperators
open Classical

namespace Zpd.PaperM2.EvenBoundary

open Zpd.PaperM2.PartitionKernel
open Zpd.PaperM2.Deletion
open Zpd.PaperM2.Integration

/-- Directed exchange at the even middle level.  If a `q`-subset `T` of a
`2*q`-element label set is detected and `b` is outside `T`, then some one-point
replacement of an element of `T` by `b` is still detected.

The proof strengthens retained grid deletion: on `W = insert b T`, only the
`q` deletion directions indexed by `T` are used.  The outside grid has
`q - 1` coordinates, so these directions suffice without the child `T` itself. -/
theorem exists_detected_exchange_even
    {F : Type*} [Field F] {q : ℕ}
    (α : Equiv.Perm (Fin (2 * q)) → F) (T : Finset (Fin (2 * q)))
    (hTcard : T.card = q) (hTdet : Detected α T)
    (b : Fin (2 * q)) (hb : b ∉ T) :
    ∃ a ∈ T, Detected α (insert b (T.erase a)) := by
  have hq : 0 < q := by
    by_contra h
    have hq0 : q = 0 := Nat.eq_zero_of_not_pos h
    subst q
    exact Fin.elim0 b
  by_contra hno
  push_neg at hno
  have hzero : ∀ a ∈ T, ∀ τ, partSum α (insert b (T.erase a)) τ = 0 := by
    intro a ha τ
    by_contra hne
    exact hno a ha ⟨τ, hne⟩
  let W : Finset (Fin (2 * q)) := insert b T
  have hTW : T ⊆ W := by
    intro a ha
    exact Finset.mem_insert_of_mem ha
  have hWdet : Detected α W := Detected.mono hTW hTdet
  obtain ⟨σ, hσ⟩ := hWdet
  have hWcard : W.card = q + 1 := by
    rw [show W = insert b T from rfl, Finset.card_insert_of_notMem hb, hTcard]
  let dir : {j : Fin (2 * q) // j ∈ T} → Fin W.card := fun a =>
    retRank W σ ⟨a.val, hTW a.property⟩
  let I : Finset (Fin W.card) := Finset.univ.image dir
  have hdir : Function.Injective dir := by
    intro a₁ a₂ ha
    apply Subtype.ext
    have hsub : (⟨a₁.val, hTW a₁.property⟩ : {j : Fin (2 * q) // j ∈ W}) =
        ⟨a₂.val, hTW a₂.property⟩ := retRank_injective W σ ha
    exact congrArg (fun x : {j : Fin (2 * q) // j ∈ W} => x.val) hsub
  have hIcard : I.card = q := by
    rw [show I = Finset.univ.image dir from rfl,
      Finset.card_image_of_injective _ hdir]
    simpa using hTcard
  let A : ({j : Fin (2 * q) // j ∉ W} → Fin (W.card + 1)) → F :=
    fun g => sliceSum α W (RetKey W σ) g
  have hA0 : A ≠ 0 := by
    intro hA
    apply hσ
    rw [← sliceSum_eq_partSum α W σ]
    exact congrFun hA (GapKeyFin W σ)
  have hcardC : Fintype.card {j : Fin (2 * q) // j ∉ W} = 2 * q - W.card := by
    rw [Fintype.card_subtype_compl (fun j => j ∈ W)]
    simp only [Fintype.card_fin, Fintype.card_coe]
  have hcard : Fintype.card {j : Fin (2 * q) // j ∉ W} < I.card := by
    rw [hcardC, hIcard, hWcard, two_mul, Nat.add_sub_add_left]
    exact Nat.sub_lt hq Nat.one_pos
  have hpush : ∀ (r : Fin W.card), r ∈ I →
      ∀ (y : {j : Fin (2 * q) // j ∉ W} → Fin W.card),
      ∑ g ∈ Finset.univ.filter
        (fun g : {j : Fin (2 * q) // j ∉ W} → Fin (W.card + 1) =>
          (fun c => gapCollapse W.card r (g c)) = y), A g = 0 := by
    intro r hr y
    rcases Finset.mem_image.mp hr with ⟨a, _ha, rfl⟩
    dsimp only [A]
    rw [sum_sliceSum_collapse]
    apply sliceFiber_sum_eq_zero_of_partSum_erase_eq_zero
    have hba : b ≠ a.val := by
      intro hba
      apply hb
      rw [hba]
      exact a.property
    simpa only [W, Finset.erase_insert_of_ne hba, dir] using hzero a.val a.property
  exact hA0 (eq_zero_of_pushZero_retained I hcard hpush)

end Zpd.PaperM2.EvenBoundary
