import Research.Zpd.PaperNullstellensatzM2TensorZeroTotal

/-!
# Non-pure relations from orthogonal word families

A finite family of matrix tuples is word-orthogonal when every mixed choice of
members has zero evaluation under every word.  Summing the tuples then gives a
single matrix evaluation which expands as the weighted sum of the diagonal
evaluations.  Consequently the original zero-locus inclusion preserves every
finite relation on such a family.

This is stronger than merely testing pure tensors: the tuples in the family may
differ in arbitrarily many coordinates.  Orthogonal corners of matrix algebras
are the intended source of examples.  The mixed-word hypothesis is explicit
and independent of the two coefficient vectors; no full evaluation-relation
upgrade is assumed.
-/

open scoped BigOperators TensorProduct
open Classical

namespace Zpd.PaperM2.TensorEvaluation

open Zpd.PaperM2.StaircasePencil

universe u v w q

/-- If every nonconstant choice map has weight zero, a sum over all choice
maps reduces to the constant (diagonal) maps. -/
lemma sum_pi_of_nonconstant_eq_zero
    {ι : Type v} {κ : Type q} {V : Type w}
    [Fintype ι] [Nonempty ι] [DecidableEq ι] [Fintype κ] [AddCommMonoid V]
    (w : (ι → κ) → V)
    (hw : ∀ s, (∃ i j, s i ≠ s j) → w s = 0) :
    (∑ s : ι → κ, w s) = ∑ k : κ, w (fun _ => k) := by
  classical
  let i0 : ι := Classical.choice (inferInstance : Nonempty ι)
  rw [← Finset.sum_fiberwise (Finset.univ : Finset (ι → κ)) (fun s => s i0) w]
  apply Finset.sum_congr rfl
  intro k _hk
  let constk : ι → κ := fun _ => k
  have hmem : constk ∈ Finset.univ.filter (fun s : ι → κ => s i0 = k) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, constk]
  rw [Finset.sum_eq_single constk]
  · intro s hs hne
    apply hw
    by_contra hnot
    push Not at hnot
    apply hne
    funext i
    have hii0 : s i = s i0 := hnot i i0
    rw [hii0, (Finset.mem_filter.mp hs).2]
  · intro hnot
    exact (hnot hmem).elim

/-- Multilinearity expands a sum over a family into its diagonal terms when
all mixed choices vanish.  One distinguished coordinate carries the weights. -/
lemma map_weightedFamily_sum
    {F : Type u} [Field F] {ι : Type v} {κ : Type q} {M : ι → Type w}
    [∀ i, AddCommGroup (M i)] [∀ i, Module F (M i)]
    {Y : Type*} [AddCommGroup Y] [Module F Y]
    [Fintype ι] [Nonempty ι] [DecidableEq ι] [Fintype κ]
    (a : (∀ i, M i) →ₘₗ[F] Y) (v : κ → ∀ i, M i) (c : κ → F) (j : ι)
    (hmixed : ∀ s : ι → κ, (∃ i k, s i ≠ s k) →
      a (fun i => if i = j then c (s i) • v (s i) i else v (s i) i) = 0) :
    a (fun i => ∑ k, if i = j then c k • v k i else v k i) =
      ∑ k, c k • a (v k) := by
  rw [a.map_sum]
  refine (sum_pi_of_nonconstant_eq_zero
    (fun s : ι → κ => a (fun i =>
      if i = j then c (s i) • v (s i) i else v (s i) i)) hmixed).trans ?_
  apply Finset.sum_congr rfl
  intro k _hk
  have htuple : (fun i => if i = j then c k • v k i else v k i) =
      Function.update (v k) j (c k • v k j) := by
    funext i
    by_cases hij : i = j
    · subst i
      rw [ite_eq_left rfl, Function.update_self]
    · rw [ite_eq_right hij, Function.update_of_ne hij]
  rw [htuple, a.map_update_smul, Function.update_eq_self, RingHom.id_apply]

/-- A sum of singleton formal combinations evaluates to the corresponding
weighted sum, with no injectivity assumption on the family. -/
lemma linearCombination_sum_single {X : Type v} {Y : Type w}
    {F : Type u} [Field F] {κ : Type q} [Fintype κ]
    [AddCommGroup Y] [Module F Y] (a : X → Y) (v : κ → X) (c : κ → F) :
    Finsupp.linearCombination F a (∑ k, Finsupp.single (v k) (c k)) =
      ∑ k, c k • a (v k) := by
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro k _hk
  rw [Finsupp.linearCombination_single]

/-- Matrix-polynomial expansion of a word-orthogonal family.  The mixed-word
hypothesis does not depend on the coefficient vector. -/
lemma evalPm_weightedFamily_sum {m d : ℕ} {κ : Type q} [Fintype κ]
    [Nonempty (Fin m)]
    {F : Type u} [Field F] (h : Equiv.Perm (Fin m) → F)
    (v : κ → Fin m → Matrix (Fin d) (Fin d) F) (c : κ → F) (j : Fin m)
    (hmixed : ∀ (σ : Equiv.Perm (Fin m)) (s : Fin m → κ),
      (∃ i k, s i ≠ s k) →
        Zpd.PaperM2.wordEvalPm F m d σ
          (fun i => if i = j then c (s i) • v (s i) i else v (s i) i) = 0) :
    Zpd.PaperM2.evalPm F m d h (fun i => ∑ k,
      if i = j then c k • v k i else v k i) =
        ∑ k, c k • Zpd.PaperM2.evalPm F m d h (v k) := by
  have hmix : ∀ s : Fin m → κ, (∃ i k, s i ≠ s k) →
      (evalMapPm (F := F) (d := d) h)
        (fun i => if i = j then c (s i) • v (s i) i else v (s i) i) = 0 := by
    intro s hs
    rw [evalMapPm_apply]
    unfold Zpd.PaperM2.evalPm
    apply Finset.sum_eq_zero
    intro σ _hσ
    rw [hmixed σ s hs, smul_zero]
  rw [← evalMapPm_apply]
  rw [map_weightedFamily_sum (evalMapPm (F := F) (d := d) h) v c j hmix]
  simp only [evalMapPm_apply]

/-- **Non-pure relation preservation for a word-orthogonal family.**  Any
weighted relation between the diagonal source evaluations is transferred to
the target by one application of the original zero-locus inclusion. -/
theorem evalPm_sum_eq_zero_of_wordOrthogonal {m d : ℕ} {κ : Type q} [Fintype κ]
    [Nonempty (Fin m)]
    {F : Type u} [Field F] (f g : Equiv.Perm (Fin m) → F)
    (hZ : Zpd.PaperM2.ZPm F m d f ⊆ Zpd.PaperM2.ZPm F m d g)
    (v : κ → Fin m → Matrix (Fin d) (Fin d) F) (c : κ → F) (j : Fin m)
    (hmixed : ∀ (σ : Equiv.Perm (Fin m)) (s : Fin m → κ),
      (∃ i k, s i ≠ s k) →
        Zpd.PaperM2.wordEvalPm F m d σ
          (fun i => if i = j then c (s i) • v (s i) i else v (s i) i) = 0)
    (ha : (∑ k, c k • Zpd.PaperM2.evalPm F m d f (v k)) = 0) :
    (∑ k, c k • Zpd.PaperM2.evalPm F m d g (v k)) = 0 := by
  let z : Fin m → Matrix (Fin d) (Fin d) F := fun i => ∑ k,
    if i = j then c k • v k i else v k i
  have hfzero : Zpd.PaperM2.evalPm F m d f z = 0 := by
    dsimp only [z]
    rw [evalPm_weightedFamily_sum f v c j hmixed]
    exact ha
  have hgzero : Zpd.PaperM2.evalPm F m d g z = 0 := hZ hfzero
  dsimp only [z] at hgzero
  rw [evalPm_weightedFamily_sum g v c j hmixed] at hgzero
  exact hgzero

/-- Tensor-kernel form of the word-orthogonal relation theorem.  The tensor
represented by the displayed sum of singletons is generally not pure. -/
theorem pmTensorEval_sum_single_eq_zero_of_wordOrthogonal
    {m d : ℕ} {κ : Type q} [Fintype κ] [Nonempty (Fin m)]
    {F : Type u} [Field F] (f g : Equiv.Perm (Fin m) → F)
    (hZ : Zpd.PaperM2.ZPm F m d f ⊆ Zpd.PaperM2.ZPm F m d g)
    (v : κ → Fin m → Matrix (Fin d) (Fin d) F) (c : κ → F) (j : Fin m)
    (hmixed : ∀ (σ : Equiv.Perm (Fin m)) (s : Fin m → κ),
      (∃ i k, s i ≠ s k) →
        Zpd.PaperM2.wordEvalPm F m d σ
          (fun i => if i = j then c (s i) • v (s i) i else v (s i) i) = 0)
    (ha : pmTensorEval (d := d) f
      (tupleTensor (∑ k, Finsupp.single (v k) (c k))) = 0) :
    pmTensorEval (d := d) g
      (tupleTensor (∑ k, Finsupp.single (v k) (c k))) = 0 := by
  rw [pmTensorEval, lift_tupleTensor] at ha ⊢
  rw [linearCombination_sum_single] at ha ⊢
  simp only [evalMapPm_apply] at ha ⊢
  exact evalPm_sum_eq_zero_of_wordOrthogonal f g hZ v c j hmixed ha

end Zpd.PaperM2.TensorEvaluation
