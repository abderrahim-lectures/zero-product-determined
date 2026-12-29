import Research.Zpd.PaperNullstellensatzM2MixedSumRelations

/-!
# Mixed-sum relations with an auxiliary evaluation correction

The mixed total in `MixedSumRelations` need not be constant in the raw word.
It suffices that it is the raw evaluation of one auxiliary tuple.  If that
auxiliary tuple is a source zero, zero-locus inclusion makes it a target zero
as well, and the original weighted diagonal relation transfers.  The displayed
formal combination remains generally non-pure.  A concrete `F₂` certificate at
the end has nonconstant mixed totals, so the earlier constant-total theorem
does not apply to it.
-/

open scoped BigOperators TensorProduct
open Classical

namespace Zpd.PaperM2.TensorEvaluation

open Zpd.PaperM2.OperatorFactorization
open Zpd.PaperM2.StaircasePencil

universe u q

/-- Expansion of a weighted family when its mixed total is the raw evaluation
of an auxiliary tuple.  Unlike the constant-remainder theorem, no coefficient
sum multiplies the correction. -/
lemma evalPm_weightedFamily_sum_add_aux_of_mixed_sum_eq
    {m d : ℕ} {κ : Type q} [Fintype κ] [Nonempty (Fin m)]
    {F : Type u} [Field F] (h : Equiv.Perm (Fin m) → F)
    (v : κ → Fin m → Matrix (Fin d) (Fin d) F) (c : κ → F) (j : Fin m)
    (w : Fin m → Matrix (Fin d) (Fin d) F)
    (hmixed : ∀ σ : Equiv.Perm (Fin m), (∑ s : Fin m → κ,
      if (∃ i k, s i ≠ s k) then
        Zpd.PaperM2.wordEvalPm F m d σ
          (fun i => if i = j then c (s i) • v (s i) i else v (s i) i)
      else 0) = Zpd.PaperM2.wordEvalPm F m d σ w) :
    Zpd.PaperM2.evalPm F m d h (fun i => ∑ k,
      if i = j then c k • v k i else v k i) =
        (∑ k, c k • Zpd.PaperM2.evalPm F m d h (v k)) +
          Zpd.PaperM2.evalPm F m d h w := by
  have hword : ∀ σ : Equiv.Perm (Fin m),
      Zpd.PaperM2.wordEvalPm F m d σ (fun i => ∑ k,
        if i = j then c k • v k i else v k i) =
          (∑ k, c k • Zpd.PaperM2.wordEvalPm F m d σ (v k)) +
            Zpd.PaperM2.wordEvalPm F m d σ w := by
    intro σ
    exact wordEvalPm_weightedFamily_sum_add_const_of_mixed_sum_eq
      σ v c j (Zpd.PaperM2.wordEvalPm F m d σ w) (hmixed σ)
  have hdiag : (∑ σ : Equiv.Perm (Fin m), h σ • ∑ k,
        c k • Zpd.PaperM2.wordEvalPm F m d σ (v k)) =
      ∑ k : κ, c k • ∑ σ : Equiv.Perm (Fin m), h σ •
        Zpd.PaperM2.wordEvalPm F m d σ (v k) := by
    calc
      (∑ σ : Equiv.Perm (Fin m), h σ • ∑ k,
          c k • Zpd.PaperM2.wordEvalPm F m d σ (v k)) =
          ∑ σ : Equiv.Perm (Fin m), ∑ k : κ, (h σ * c k) •
            Zpd.PaperM2.wordEvalPm F m d σ (v k) := by
        apply Finset.sum_congr rfl
        intro σ _hσ
        rw [Finset.smul_sum]
        apply Finset.sum_congr rfl
        intro k _hk
        rw [smul_smul]
      _ = ∑ k : κ, ∑ σ : Equiv.Perm (Fin m), (h σ * c k) •
            Zpd.PaperM2.wordEvalPm F m d σ (v k) := Finset.sum_comm
      _ = ∑ k : κ, c k • ∑ σ : Equiv.Perm (Fin m), h σ •
            Zpd.PaperM2.wordEvalPm F m d σ (v k) := by
        apply Finset.sum_congr rfl
        intro k _hk
        rw [Finset.smul_sum]
        apply Finset.sum_congr rfl
        intro σ _hσ
        rw [smul_smul, mul_comm]
  unfold Zpd.PaperM2.evalPm
  calc
    (∑ σ : Equiv.Perm (Fin m), h σ •
        Zpd.PaperM2.wordEvalPm F m d σ (fun i => ∑ k,
          if i = j then c k • v k i else v k i)) =
        ∑ σ : Equiv.Perm (Fin m), h σ •
          ((∑ k, c k • Zpd.PaperM2.wordEvalPm F m d σ (v k)) +
            Zpd.PaperM2.wordEvalPm F m d σ w) := by
      apply Finset.sum_congr rfl
      intro σ _hσ
      rw [hword σ]
    _ = (∑ σ : Equiv.Perm (Fin m), h σ • ∑ k,
          c k • Zpd.PaperM2.wordEvalPm F m d σ (v k)) +
        ∑ σ : Equiv.Perm (Fin m), h σ •
          Zpd.PaperM2.wordEvalPm F m d σ w := by
      calc
        _ = ∑ σ : Equiv.Perm (Fin m),
            ((h σ • ∑ k, c k • Zpd.PaperM2.wordEvalPm F m d σ (v k)) +
              h σ • Zpd.PaperM2.wordEvalPm F m d σ w) := by
          apply Finset.sum_congr rfl
          intro σ _hσ
          rw [smul_add]
        _ = _ := Finset.sum_add_distrib
    _ = (∑ k : κ, c k • ∑ σ : Equiv.Perm (Fin m), h σ •
          Zpd.PaperM2.wordEvalPm F m d σ (v k)) +
        ∑ σ : Equiv.Perm (Fin m), h σ •
          Zpd.PaperM2.wordEvalPm F m d σ w := by
      rw [hdiag]

/-- **Non-pure relation preservation with an auxiliary mixed-sum zero.**
The mixed total may vary arbitrarily with the raw word, provided it is the raw
evaluation of `w`.  A source zero at `w` and a weighted diagonal source
relation yield the corresponding target relation. -/
theorem evalPm_sum_eq_zero_of_mixed_sum_eq_aux
    {m d : ℕ} {κ : Type q} [Fintype κ] [Nonempty (Fin m)]
    {F : Type u} [Field F] (f g : Equiv.Perm (Fin m) → F)
    (hZ : Zpd.PaperM2.ZPm F m d f ⊆ Zpd.PaperM2.ZPm F m d g)
    (v : κ → Fin m → Matrix (Fin d) (Fin d) F) (c : κ → F) (j : Fin m)
    (w : Fin m → Matrix (Fin d) (Fin d) F)
    (hmixed : ∀ σ : Equiv.Perm (Fin m), (∑ s : Fin m → κ,
      if (∃ i k, s i ≠ s k) then
        Zpd.PaperM2.wordEvalPm F m d σ
          (fun i => if i = j then c (s i) • v (s i) i else v (s i) i)
      else 0) = Zpd.PaperM2.wordEvalPm F m d σ w)
    (hw : Zpd.PaperM2.evalPm F m d f w = 0)
    (ha : (∑ k, c k • Zpd.PaperM2.evalPm F m d f (v k)) = 0) :
    (∑ k, c k • Zpd.PaperM2.evalPm F m d g (v k)) = 0 := by
  have hgw : Zpd.PaperM2.evalPm F m d g w = 0 := hZ hw
  let z : Fin m → Matrix (Fin d) (Fin d) F := fun i => ∑ k,
    if i = j then c k • v k i else v k i
  have hfzero : Zpd.PaperM2.evalPm F m d f z = 0 := by
    dsimp only [z]
    rw [evalPm_weightedFamily_sum_add_aux_of_mixed_sum_eq
      f v c j w hmixed, ha, hw, add_zero]
  have hgzero : Zpd.PaperM2.evalPm F m d g z = 0 := hZ hfzero
  dsimp only [z] at hgzero
  rw [evalPm_weightedFamily_sum_add_aux_of_mixed_sum_eq
    g v c j w hmixed, hgw, add_zero] at hgzero
  exact hgzero

/-- Tensor-kernel form of auxiliary mixed-sum relation preservation. -/
theorem pmTensorEval_sum_single_eq_zero_of_mixed_sum_eq_aux
    {m d : ℕ} {κ : Type q} [Fintype κ] [Nonempty (Fin m)]
    {F : Type u} [Field F] (f g : Equiv.Perm (Fin m) → F)
    (hZ : Zpd.PaperM2.ZPm F m d f ⊆ Zpd.PaperM2.ZPm F m d g)
    (v : κ → Fin m → Matrix (Fin d) (Fin d) F) (c : κ → F) (j : Fin m)
    (w : Fin m → Matrix (Fin d) (Fin d) F)
    (hmixed : ∀ σ : Equiv.Perm (Fin m), (∑ s : Fin m → κ,
      if (∃ i k, s i ≠ s k) then
        Zpd.PaperM2.wordEvalPm F m d σ
          (fun i => if i = j then c (s i) • v (s i) i else v (s i) i)
      else 0) = Zpd.PaperM2.wordEvalPm F m d σ w)
    (hw : Zpd.PaperM2.evalPm F m d f w = 0)
    (ha : pmTensorEval (d := d) f
      (tupleTensor (∑ k, Finsupp.single (v k) (c k))) = 0) :
    pmTensorEval (d := d) g
      (tupleTensor (∑ k, Finsupp.single (v k) (c k))) = 0 := by
  rw [pmTensorEval, lift_tupleTensor] at ha ⊢
  rw [linearCombination_sum_single] at ha ⊢
  simp only [evalMapPm_apply] at ha ⊢
  exact evalPm_sum_eq_zero_of_mixed_sum_eq_aux f g hZ v c j w hmixed hw ha

set_option maxHeartbeats 8000000

/-- A strict kernel-checked `F₂` certificate.  Its mixed totals are not
constant in `σ`, but they are exactly the raw evaluations of the auxiliary
tuple `w`.  Thus this example lies outside the constant-remainder interface. -/
theorem exists_mixed_sum_aux_certificate_not_const :
    ∃ (v : Bool → Fin 3 → Matrix (Fin 3) (Fin 3) (ZMod 2))
      (c : Bool → ZMod 2) (j : Fin 3)
      (w : Fin 3 → Matrix (Fin 3) (Fin 3) (ZMod 2)),
      (∀ σ : Equiv.Perm (Fin 3), (∑ s : Fin 3 → Bool,
        if (∃ i k, s i ≠ s k) then
          Zpd.PaperM2.wordEvalPm (ZMod 2) 3 3 σ
            (fun i => if i = j then c (s i) • v (s i) i else v (s i) i)
        else 0) = Zpd.PaperM2.wordEvalPm (ZMod 2) 3 3 σ w) ∧
      ∃ σ τ : Equiv.Perm (Fin 3),
        (∑ s : Fin 3 → Bool,
          if (∃ i k, s i ≠ s k) then
            Zpd.PaperM2.wordEvalPm (ZMod 2) 3 3 σ
              (fun i => if i = j then c (s i) • v (s i) i else v (s i) i)
          else 0) ≠
        (∑ s : Fin 3 → Bool,
          if (∃ i k, s i ≠ s k) then
            Zpd.PaperM2.wordEvalPm (ZMod 2) 3 3 τ
              (fun i => if i = j then c (s i) • v (s i) i else v (s i) i)
          else 0) := by
  let E21 : Matrix (Fin 3) (Fin 3) (ZMod 2) :=
    !![0, 0, 0; 0, 0, 0; 0, 1, 0]
  let E12 : Matrix (Fin 3) (Fin 3) (ZMod 2) :=
    !![0, 0, 0; 0, 0, 1; 0, 0, 0]
  let E22 : Matrix (Fin 3) (Fin 3) (ZMod 2) :=
    !![0, 0, 0; 0, 0, 0; 0, 0, 1]
  let E01 : Matrix (Fin 3) (Fin 3) (ZMod 2) :=
    !![0, 1, 0; 0, 0, 0; 0, 0, 0]
  let E02 : Matrix (Fin 3) (Fin 3) (ZMod 2) :=
    !![0, 0, 1; 0, 0, 0; 0, 0, 0]
  let E00 : Matrix (Fin 3) (Fin 3) (ZMod 2) :=
    !![1, 0, 0; 0, 0, 0; 0, 0, 0]
  let v : Bool → Fin 3 → Matrix (Fin 3) (Fin 3) (ZMod 2) := fun b =>
    if b then ![E12, 0, E01] else ![E21, E12, E22]
  let w : Fin 3 → Matrix (Fin 3) (Fin 3) (ZMod 2) := ![E21, E02, E00]
  refine ⟨v, fun _ => 1, 0, w, ?_, ?_⟩
  · exact of_decide_eq_true rfl
  · exact of_decide_eq_true rfl

end Zpd.PaperM2.TensorEvaluation
