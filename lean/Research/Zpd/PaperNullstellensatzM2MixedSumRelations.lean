import Research.Zpd.PaperNullstellensatzM2WordOrthogonalRelations

/-!
# Non-pure relations from mixed-word cancellation

This file strengthens `WordOrthogonalRelations`: mixed choices need not vanish
individually.  It is enough that their total vanishes for each raw word.  More
generally, a mixed total independent of the raw word contributes a multiple of
the coefficient total, so relation preservation still holds in the zero-total
case.  The proof separates constant and nonconstant choice functions, and then
applies the original diagonal-sum argument to the constant part.
-/

open scoped BigOperators TensorProduct
open Classical

namespace Zpd.PaperM2.TensorEvaluation

open Zpd.PaperM2.OperatorFactorization
open Zpd.PaperM2.StaircasePencil

universe u v w q

/-- A sum over choice functions is its diagonal part plus the total of all
nonconstant parts.  No vanishing hypothesis is needed for this identity. -/
lemma sum_pi_eq_const_add_mixed
    {ι : Type v} {κ : Type q} {V : Type w}
    [Fintype ι] [Nonempty ι] [DecidableEq ι] [Fintype κ] [AddCommMonoid V]
    (w : (ι → κ) → V) :
    (∑ s : ι → κ, w s) = (∑ k : κ, w (fun _ => k)) +
      ∑ s : ι → κ, if (∃ i j, s i ≠ s j) then w s else 0 := by
  classical
  let w0 : (ι → κ) → V := fun s =>
    if (∃ i j, s i ≠ s j) then 0 else w s
  have hw0 : ∀ s, (∃ i j, s i ≠ s j) → w0 s = 0 := by
    intro s hs
    simp only [w0, ite_eq_left hs]
  have hdiag : ∀ k : κ, w0 (fun _ => k) = w (fun _ => k) := by
    intro k
    have hk : ¬ ∃ i j : ι, (fun _ : ι => k) i ≠ (fun _ : ι => k) j := by
      rintro ⟨i, j, hij⟩
      exact hij rfl
    simp only [w0, ite_eq_right hk]
  calc
    (∑ s : ι → κ, w s) = ∑ s : ι → κ,
        (w0 s + if (∃ i j, s i ≠ s j) then w s else 0) := by
      apply Finset.sum_congr rfl
      intro s _hs
      by_cases hs : ∃ i j, s i ≠ s j
      · simp only [w0, ite_eq_left hs, zero_add]
      · simp only [w0, ite_eq_right hs, add_zero]
    _ = (∑ s : ι → κ, w0 s) + ∑ s : ι → κ,
        (if (∃ i j, s i ≠ s j) then w s else 0) := Finset.sum_add_distrib
    _ = (∑ k : κ, w0 (fun _ => k)) + ∑ s : ι → κ,
        (if (∃ i j, s i ≠ s j) then w s else 0) := by
      rw [sum_pi_of_nonconstant_eq_zero w0 hw0]
    _ = (∑ k : κ, w (fun _ => k)) + ∑ s : ι → κ,
        (if (∃ i j, s i ≠ s j) then w s else 0) := by
      congr 1
      apply Finset.sum_congr rfl
      intro k _hk
      exact hdiag k

/-- If the total of all nonconstant terms vanishes, a sum over choice
functions is equal to its diagonal.  Individual terms may be nonzero. -/
lemma sum_pi_of_mixed_sum_eq_zero
    {ι : Type v} {κ : Type q} {V : Type w}
    [Fintype ι] [Nonempty ι] [DecidableEq ι] [Fintype κ] [AddCommMonoid V]
    (w : (ι → κ) → V)
    (hw : (∑ s : ι → κ,
      if (∃ i j, s i ≠ s j) then w s else 0) = 0) :
    (∑ s : ι → κ, w s) = ∑ k : κ, w (fun _ => k) := by
  rw [sum_pi_eq_const_add_mixed, hw, add_zero]

/-- Multilinearity expands a sum over a family into its diagonal terms plus
the total mixed term.  One distinguished coordinate carries the weights. -/
lemma map_weightedFamily_sum_add_mixed
    {F : Type u} [Field F] {ι : Type v} {κ : Type q} {M : ι → Type w}
    [∀ i, AddCommGroup (M i)] [∀ i, Module F (M i)]
    {Y : Type*} [AddCommGroup Y] [Module F Y]
    [Fintype ι] [Nonempty ι] [DecidableEq ι] [Fintype κ]
    (a : (∀ i, M i) →ₘₗ[F] Y) (v : κ → ∀ i, M i) (c : κ → F) (j : ι) :
    a (fun i => ∑ k, if i = j then c k • v k i else v k i) =
      (∑ k, c k • a (v k)) + ∑ s : ι → κ,
        if (∃ i k, s i ≠ s k) then
          a (fun i => if i = j then c (s i) • v (s i) i else v (s i) i)
        else 0 := by
  rw [a.map_sum]
  refine (sum_pi_eq_const_add_mixed
    (fun s : ι → κ => a (fun i =>
      if i = j then c (s i) • v (s i) i else v (s i) i))).trans ?_
  congr 1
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

/-- If the total mixed term vanishes, the expansion reduces to its diagonal. -/
lemma map_weightedFamily_sum_of_mixed_sum_eq_zero
    {F : Type u} [Field F] {ι : Type v} {κ : Type q} {M : ι → Type w}
    [∀ i, AddCommGroup (M i)] [∀ i, Module F (M i)]
    {Y : Type*} [AddCommGroup Y] [Module F Y]
    [Fintype ι] [Nonempty ι] [DecidableEq ι] [Fintype κ]
    (a : (∀ i, M i) →ₘₗ[F] Y) (v : κ → ∀ i, M i) (c : κ → F) (j : ι)
    (hmixed : (∑ s : ι → κ,
      if (∃ i k, s i ≠ s k) then
        a (fun i => if i = j then c (s i) • v (s i) i else v (s i) i)
      else 0) = 0) :
    a (fun i => ∑ k, if i = j then c k • v k i else v k i) =
      ∑ k, c k • a (v k) := by
  rw [map_weightedFamily_sum_add_mixed, hmixed, add_zero]

/-- If the total mixed term equals a prescribed value, the expansion is the
diagonal plus that value. -/
lemma map_weightedFamily_sum_add_const_of_mixed_sum_eq
    {F : Type u} [Field F] {ι : Type v} {κ : Type q} {M : ι → Type w}
    [∀ i, AddCommGroup (M i)] [∀ i, Module F (M i)]
    {Y : Type*} [AddCommGroup Y] [Module F Y]
    [Fintype ι] [Nonempty ι] [DecidableEq ι] [Fintype κ]
    (a : (∀ i, M i) →ₘₗ[F] Y) (v : κ → ∀ i, M i) (c : κ → F) (j : ι)
    (K : Y)
    (hmixed : (∑ s : ι → κ,
      if (∃ i k, s i ≠ s k) then
        a (fun i => if i = j then c (s i) • v (s i) i else v (s i) i)
      else 0) = K) :
    a (fun i => ∑ k, if i = j then c k • v k i else v k i) =
      (∑ k, c k • a (v k)) + K := by
  rw [map_weightedFamily_sum_add_mixed, hmixed]

/-- Raw-word expansion under total mixed-word cancellation. -/
lemma wordEvalPm_weightedFamily_sum_of_mixed_sum_eq_zero
    {m d : ℕ} {κ : Type q} [Fintype κ] [Nonempty (Fin m)]
    {F : Type u} [Field F] (σ : Equiv.Perm (Fin m))
    (v : κ → Fin m → Matrix (Fin d) (Fin d) F) (c : κ → F) (j : Fin m)
    (hmixed : (∑ s : Fin m → κ,
      if (∃ i k, s i ≠ s k) then
        Zpd.PaperM2.wordEvalPm F m d σ
          (fun i => if i = j then c (s i) • v (s i) i else v (s i) i)
      else 0) = 0) :
    Zpd.PaperM2.wordEvalPm F m d σ (fun i => ∑ k,
      if i = j then c k • v k i else v k i) =
        ∑ k, c k • Zpd.PaperM2.wordEvalPm F m d σ (v k) := by
  have h := map_weightedFamily_sum_of_mixed_sum_eq_zero
    (wordMapPm (F := F) (d := d) σ) v c j (by
      convert hmixed using 1; simp only [wordMapPm_apply])
  simpa only [wordMapPm_apply] using h

/-- Raw-word expansion when the total mixed term has a prescribed value. -/
lemma wordEvalPm_weightedFamily_sum_add_const_of_mixed_sum_eq
    {m d : ℕ} {κ : Type q} [Fintype κ] [Nonempty (Fin m)]
    {F : Type u} [Field F] (σ : Equiv.Perm (Fin m))
    (v : κ → Fin m → Matrix (Fin d) (Fin d) F) (c : κ → F) (j : Fin m)
    (K : Matrix (Fin d) (Fin d) F)
    (hmixed : (∑ s : Fin m → κ,
      if (∃ i k, s i ≠ s k) then
        Zpd.PaperM2.wordEvalPm F m d σ
          (fun i => if i = j then c (s i) • v (s i) i else v (s i) i)
      else 0) = K) :
    Zpd.PaperM2.wordEvalPm F m d σ (fun i => ∑ k,
      if i = j then c k • v k i else v k i) =
        (∑ k, c k • Zpd.PaperM2.wordEvalPm F m d σ (v k)) + K := by
  have h := map_weightedFamily_sum_add_const_of_mixed_sum_eq
    (wordMapPm (F := F) (d := d) σ) v c j K (by
      convert hmixed using 1; simp only [wordMapPm_apply])
  simpa only [wordMapPm_apply] using h

/-- Matrix-polynomial expansion when the mixed terms cancel in total for
each raw word.  Unlike `evalPm_weightedFamily_sum`, no individual mixed term
is required to vanish. -/
lemma evalPm_weightedFamily_sum_of_mixed_sum_eq_zero
    {m d : ℕ} {κ : Type q} [Fintype κ] [Nonempty (Fin m)]
    {F : Type u} [Field F] (h : Equiv.Perm (Fin m) → F)
    (v : κ → Fin m → Matrix (Fin d) (Fin d) F) (c : κ → F) (j : Fin m)
    (hmixed : ∀ σ : Equiv.Perm (Fin m), (∑ s : Fin m → κ,
      if (∃ i k, s i ≠ s k) then
        Zpd.PaperM2.wordEvalPm F m d σ
          (fun i => if i = j then c (s i) • v (s i) i else v (s i) i)
      else 0) = 0) :
    Zpd.PaperM2.evalPm F m d h (fun i => ∑ k,
      if i = j then c k • v k i else v k i) =
        ∑ k, c k • Zpd.PaperM2.evalPm F m d h (v k) := by
  have hword : ∀ σ : Equiv.Perm (Fin m),
      Zpd.PaperM2.wordEvalPm F m d σ (fun i => ∑ k,
        if i = j then c k • v k i else v k i) =
          ∑ k, c k • Zpd.PaperM2.wordEvalPm F m d σ (v k) := by
    intro σ
    exact wordEvalPm_weightedFamily_sum_of_mixed_sum_eq_zero σ v c j (hmixed σ)
  unfold Zpd.PaperM2.evalPm
  calc
    (∑ σ : Equiv.Perm (Fin m), h σ •
        Zpd.PaperM2.wordEvalPm F m d σ (fun i => ∑ k,
          if i = j then c k • v k i else v k i)) =
        ∑ σ : Equiv.Perm (Fin m), h σ • ∑ k,
          c k • Zpd.PaperM2.wordEvalPm F m d σ (v k) := by
      apply Finset.sum_congr rfl
      intro σ _hσ
      rw [hword σ]
    _ = ∑ σ : Equiv.Perm (Fin m), ∑ k : κ, (h σ * c k) •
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

/-- Matrix-polynomial expansion when every raw word has the same mixed total
`K`.  The coefficient total multiplies the remainder. -/
lemma evalPm_weightedFamily_sum_add_total_smul_of_mixed_sum_eq
    {m d : ℕ} {κ : Type q} [Fintype κ] [Nonempty (Fin m)]
    {F : Type u} [Field F] (h : Equiv.Perm (Fin m) → F)
    (v : κ → Fin m → Matrix (Fin d) (Fin d) F) (c : κ → F) (j : Fin m)
    (K : Matrix (Fin d) (Fin d) F)
    (hmixed : ∀ σ : Equiv.Perm (Fin m), (∑ s : Fin m → κ,
      if (∃ i k, s i ≠ s k) then
        Zpd.PaperM2.wordEvalPm F m d σ
          (fun i => if i = j then c (s i) • v (s i) i else v (s i) i)
      else 0) = K) :
    Zpd.PaperM2.evalPm F m d h (fun i => ∑ k,
      if i = j then c k • v k i else v k i) =
        (∑ k, c k • Zpd.PaperM2.evalPm F m d h (v k)) +
          (∑ σ : Equiv.Perm (Fin m), h σ) • K := by
  have hword : ∀ σ : Equiv.Perm (Fin m),
      Zpd.PaperM2.wordEvalPm F m d σ (fun i => ∑ k,
        if i = j then c k • v k i else v k i) =
          (∑ k, c k • Zpd.PaperM2.wordEvalPm F m d σ (v k)) + K := by
    intro σ
    exact wordEvalPm_weightedFamily_sum_add_const_of_mixed_sum_eq
      σ v c j K (hmixed σ)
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
          ((∑ k, c k • Zpd.PaperM2.wordEvalPm F m d σ (v k)) + K) := by
      apply Finset.sum_congr rfl
      intro σ _hσ
      rw [hword σ]
    _ = (∑ σ : Equiv.Perm (Fin m), h σ • ∑ k,
          c k • Zpd.PaperM2.wordEvalPm F m d σ (v k)) +
        ∑ σ : Equiv.Perm (Fin m), h σ • K := by
      calc
        _ = ∑ σ : Equiv.Perm (Fin m),
            ((h σ • ∑ k, c k • Zpd.PaperM2.wordEvalPm F m d σ (v k)) +
              h σ • K) := by
          apply Finset.sum_congr rfl
          intro σ _hσ
          rw [smul_add]
        _ = _ := Finset.sum_add_distrib
    _ = (∑ σ : Equiv.Perm (Fin m), h σ • ∑ k,
          c k • Zpd.PaperM2.wordEvalPm F m d σ (v k)) +
        (∑ σ : Equiv.Perm (Fin m), h σ) • K := by
      rw [Finset.sum_smul]
    _ = (∑ k : κ, c k • ∑ σ : Equiv.Perm (Fin m), h σ •
          Zpd.PaperM2.wordEvalPm F m d σ (v k)) +
        (∑ σ : Equiv.Perm (Fin m), h σ) • K := by
      rw [hdiag]

/-- **Non-pure relation preservation under aggregate word orthogonality.**
The mixed terms may be nonzero, provided their total is zero for every raw
word.  Any weighted diagonal relation is then transferred by zero-locus
inclusion. -/
theorem evalPm_sum_eq_zero_of_mixed_sum_eq_zero
    {m d : ℕ} {κ : Type q} [Fintype κ] [Nonempty (Fin m)]
    {F : Type u} [Field F] (f g : Equiv.Perm (Fin m) → F)
    (hZ : Zpd.PaperM2.ZPm F m d f ⊆ Zpd.PaperM2.ZPm F m d g)
    (v : κ → Fin m → Matrix (Fin d) (Fin d) F) (c : κ → F) (j : Fin m)
    (hmixed : ∀ σ : Equiv.Perm (Fin m), (∑ s : Fin m → κ,
      if (∃ i k, s i ≠ s k) then
        Zpd.PaperM2.wordEvalPm F m d σ
          (fun i => if i = j then c (s i) • v (s i) i else v (s i) i)
      else 0) = 0)
    (ha : (∑ k, c k • Zpd.PaperM2.evalPm F m d f (v k)) = 0) :
    (∑ k, c k • Zpd.PaperM2.evalPm F m d g (v k)) = 0 := by
  let z : Fin m → Matrix (Fin d) (Fin d) F := fun i => ∑ k,
    if i = j then c k • v k i else v k i
  have hfzero : Zpd.PaperM2.evalPm F m d f z = 0 := by
    dsimp only [z]
    rw [evalPm_weightedFamily_sum_of_mixed_sum_eq_zero f v c j hmixed]
    exact ha
  have hgzero : Zpd.PaperM2.evalPm F m d g z = 0 := hZ hfzero
  dsimp only [z] at hgzero
  rw [evalPm_weightedFamily_sum_of_mixed_sum_eq_zero g v c j hmixed] at hgzero
  exact hgzero

/-- Tensor-kernel form of aggregate word-orthogonal relation preservation.
The displayed tensor is generally non-pure. -/
theorem pmTensorEval_sum_single_eq_zero_of_mixed_sum_eq_zero
    {m d : ℕ} {κ : Type q} [Fintype κ] [Nonempty (Fin m)]
    {F : Type u} [Field F] (f g : Equiv.Perm (Fin m) → F)
    (hZ : Zpd.PaperM2.ZPm F m d f ⊆ Zpd.PaperM2.ZPm F m d g)
    (v : κ → Fin m → Matrix (Fin d) (Fin d) F) (c : κ → F) (j : Fin m)
    (hmixed : ∀ σ : Equiv.Perm (Fin m), (∑ s : Fin m → κ,
      if (∃ i k, s i ≠ s k) then
        Zpd.PaperM2.wordEvalPm F m d σ
          (fun i => if i = j then c (s i) • v (s i) i else v (s i) i)
      else 0) = 0)
    (ha : pmTensorEval (d := d) f
      (tupleTensor (∑ k, Finsupp.single (v k) (c k))) = 0) :
    pmTensorEval (d := d) g
      (tupleTensor (∑ k, Finsupp.single (v k) (c k))) = 0 := by
  rw [pmTensorEval, lift_tupleTensor] at ha ⊢
  rw [linearCombination_sum_single] at ha ⊢
  simp only [evalMapPm_apply] at ha ⊢
  exact evalPm_sum_eq_zero_of_mixed_sum_eq_zero f g hZ v c j hmixed ha

/-- Zero-locus inclusion propagates a zero coefficient total from source to
target.  Evaluate at identity matrices and read one diagonal entry. -/
lemma sum_eq_zero_of_zeroLocus_of_sum_eq_zero
    {m d : ℕ} [Nonempty (Fin m)] {F : Type u} [Field F]
    (hd : 0 < d) (j : Fin m) (f g : Equiv.Perm (Fin m) → F)
    (hZ : Zpd.PaperM2.ZPm F m d f ⊆ Zpd.PaperM2.ZPm F m d g)
    (hf : (∑ σ : Equiv.Perm (Fin m), f σ) = 0) :
    (∑ σ : Equiv.Perm (Fin m), g σ) = 0 := by
  have hfunit : Zpd.PaperM2.evalPm F m d f
      (fun i => if i = j then (1 : Matrix (Fin d) (Fin d) F) else 1) = 0 := by
    rw [evalPm_firstLabelOne, hf, zero_smul]
  have hgunit : Zpd.PaperM2.evalPm F m d g
      (fun i => if i = j then (1 : Matrix (Fin d) (Fin d) F) else 1) = 0 :=
    hZ hfunit
  rw [evalPm_firstLabelOne] at hgunit
  exact Zpd.PaperM2.one_smul_matrix_identity_ne_zero hd _ hgunit

/-- Zero-total relation preservation when every raw word has the same mixed
sum.  Only the source total is assumed; the target total is proved from the
zero-locus inclusion. -/
theorem evalPm_sum_eq_zero_of_mixed_sum_eq_const
    {m d : ℕ} {κ : Type q} [Fintype κ] [Nonempty (Fin m)]
    {F : Type u} [Field F] (hd : 0 < d)
    (f g : Equiv.Perm (Fin m) → F)
    (hZ : Zpd.PaperM2.ZPm F m d f ⊆ Zpd.PaperM2.ZPm F m d g)
    (v : κ → Fin m → Matrix (Fin d) (Fin d) F) (c : κ → F) (j : Fin m)
    (K : Matrix (Fin d) (Fin d) F)
    (hmixed : ∀ σ : Equiv.Perm (Fin m), (∑ s : Fin m → κ,
      if (∃ i k, s i ≠ s k) then
        Zpd.PaperM2.wordEvalPm F m d σ
          (fun i => if i = j then c (s i) • v (s i) i else v (s i) i)
      else 0) = K)
    (hf : (∑ σ : Equiv.Perm (Fin m), f σ) = 0)
    (ha : (∑ k, c k • Zpd.PaperM2.evalPm F m d f (v k)) = 0) :
    (∑ k, c k • Zpd.PaperM2.evalPm F m d g (v k)) = 0 := by
  have hg : (∑ σ : Equiv.Perm (Fin m), g σ) = 0 :=
    sum_eq_zero_of_zeroLocus_of_sum_eq_zero hd j f g hZ hf
  let z : Fin m → Matrix (Fin d) (Fin d) F := fun i => ∑ k,
    if i = j then c k • v k i else v k i
  have hfzero : Zpd.PaperM2.evalPm F m d f z = 0 := by
    dsimp only [z]
    rw [evalPm_weightedFamily_sum_add_total_smul_of_mixed_sum_eq
      f v c j K hmixed, hf, zero_smul, add_zero]
    exact ha
  have hgzero : Zpd.PaperM2.evalPm F m d g z = 0 := hZ hfzero
  dsimp only [z] at hgzero
  rw [evalPm_weightedFamily_sum_add_total_smul_of_mixed_sum_eq
    g v c j K hmixed, hg, zero_smul, add_zero] at hgzero
  exact hgzero

/-- Tensor-kernel form of zero-total relation preservation for a constant
mixed-word sum. -/
theorem pmTensorEval_sum_single_eq_zero_of_mixed_sum_eq_const
    {m d : ℕ} {κ : Type q} [Fintype κ] [Nonempty (Fin m)]
    {F : Type u} [Field F] (hd : 0 < d)
    (f g : Equiv.Perm (Fin m) → F)
    (hZ : Zpd.PaperM2.ZPm F m d f ⊆ Zpd.PaperM2.ZPm F m d g)
    (v : κ → Fin m → Matrix (Fin d) (Fin d) F) (c : κ → F) (j : Fin m)
    (K : Matrix (Fin d) (Fin d) F)
    (hmixed : ∀ σ : Equiv.Perm (Fin m), (∑ s : Fin m → κ,
      if (∃ i k, s i ≠ s k) then
        Zpd.PaperM2.wordEvalPm F m d σ
          (fun i => if i = j then c (s i) • v (s i) i else v (s i) i)
      else 0) = K)
    (hf : (∑ σ : Equiv.Perm (Fin m), f σ) = 0)
    (ha : pmTensorEval (d := d) f
      (tupleTensor (∑ k, Finsupp.single (v k) (c k))) = 0) :
    pmTensorEval (d := d) g
      (tupleTensor (∑ k, Finsupp.single (v k) (c k))) = 0 := by
  rw [pmTensorEval, lift_tupleTensor] at ha ⊢
  rw [linearCombination_sum_single] at ha ⊢
  simp only [evalMapPm_apply] at ha ⊢
  exact evalPm_sum_eq_zero_of_mixed_sum_eq_const hd f g hZ v c j K hmixed hf ha

/-- A strict certificate over `F₂`: the aggregate mixed sums vanish, but a
mixed word is nonzero.  The two tuples are `(E₀₀,E₀₀)` and `(I,I)`. -/
theorem exists_mixed_sum_certificate_not_pointwise_wordOrthogonal :
    ∃ (v : Bool → Fin 2 → Matrix (Fin 2) (Fin 2) (ZMod 2))
      (c : Bool → ZMod 2) (j : Fin 2),
      (∀ σ : Equiv.Perm (Fin 2), (∑ s : Fin 2 → Bool,
        if (∃ i k, s i ≠ s k) then
          Zpd.PaperM2.wordEvalPm (ZMod 2) 2 2 σ
            (fun i => if i = j then c (s i) • v (s i) i else v (s i) i)
        else 0) = 0) ∧
      ∃ (σ : Equiv.Perm (Fin 2)) (s : Fin 2 → Bool),
        (∃ i k, s i ≠ s k) ∧
        Zpd.PaperM2.wordEvalPm (ZMod 2) 2 2 σ
          (fun i => if i = j then c (s i) • v (s i) i else v (s i) i) ≠ 0 := by
  let E : Matrix (Fin 2) (Fin 2) (ZMod 2) := !![1, 0; 0, 0]
  let v : Bool → Fin 2 → Matrix (Fin 2) (Fin 2) (ZMod 2) :=
    fun b _ => if b then 1 else E
  refine ⟨v, fun _ => 1, 0, ?_, ?_⟩
  · exact of_decide_eq_true rfl
  · exact of_decide_eq_true rfl

end Zpd.PaperM2.TensorEvaluation
