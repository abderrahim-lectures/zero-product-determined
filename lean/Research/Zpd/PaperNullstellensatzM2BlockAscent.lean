import Research.Zpd.PaperNullstellensatzM2

/-!
# Dimensional reduction of the corrected source theorem

We prove that the corrected source theorem `Zpd.PaperM2.paper_thm_source_statement`
for a fixed degree `m` at an arbitrary matrix size `d` follows from the
corresponding statement at the smallest matrix size `k ≤ d` for which the source
range `m < 2*k - 3` holds (namely `k = (m+5)/2`).

The mechanism is the generic top-left block embedding
`blockEmb F hk : M_k(F) → M_d(F)` for `k ≤ d`.  It is `F`-linear and
multiplicative (not unital when `k < d`), and for every multilinear polynomial
of positive degree it commutes with evaluation:
`evalPm_d f (blockEmb x_i) = blockEmb (evalPm_k f x)`.
Hence `Z_{M_d}(f) ⊆ Z_{M_d}(g)` implies `Z_{M_k}(f) ⊆ Z_{M_k}(g)`.

Consequently the source theorem for all `d` and `m` follows from the two
boundary families `m = 2*d - 4` (even) and `m = 2*d - 5` (odd) at minimal
dimension.  The degree-zero case is trivial and proved separately.
-/

open scoped BigOperators
open Matrix
open Zpd.PaperM2

namespace Zpd.PaperM2.BlockAscent

set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false

/-! ## Generic top-left block embedding -/

/-- Zero-padding a `k × k` matrix into the top-left block of a `d × d` matrix,
for `k ≤ d`. -/
def blockEmb (F : Type*) [Field F] {k d : ℕ} (_hk : k ≤ d)
    (A : Matrix (Fin k) (Fin k) F) : Matrix (Fin d) (Fin d) F :=
  fun i j =>
    if h : i.val < k ∧ j.val < k then A ⟨i.val, h.1⟩ ⟨j.val, h.2⟩ else 0

/-- Entrywise formula for the top-left zero-padding. -/
@[simp] lemma blockEmb_apply (F : Type*) [Field F] {k d : ℕ} (hk : k ≤ d)
    (A : Matrix (Fin k) (Fin k) F) (i j : Fin d) :
    blockEmb F hk A i j =
      if h : i.val < k ∧ j.val < k then A ⟨i.val, h.1⟩ ⟨j.val, h.2⟩ else 0 := rfl

/-- Sum over `Fin d` of a function vanishing outside the first `k` indices. -/
lemma sum_fin_lt {M : Type*} [AddCommMonoid M] {k d : ℕ} (hk : k ≤ d)
    (f : Fin d → M) (hf : ∀ i : Fin d, k ≤ i.val → f i = 0) :
    ∑ i : Fin d, f i = ∑ i : Fin k, f ⟨i.val, lt_of_lt_of_le i.isLt hk⟩ := by
  let e : Fin k → Fin d := Fin.castLE hk
  have hinj : Function.Injective e := Fin.castLE_injective hk
  have hzero : ∀ x ∈ (Finset.univ : Finset (Fin d)),
      x ∉ Finset.univ.image e → f x = 0 := by
    intro x _ hx
    by_cases hlt : x.val < k
    · exfalso
      apply hx
      refine Finset.mem_image.mpr ⟨⟨x.val, hlt⟩, Finset.mem_univ _, ?_⟩
      exact Fin.ext rfl
    · exact hf x (by omega)
  -- Off the image of `Fin.castLE`, the hypothesis `hf` makes every summand zero.
  have h1 : (Finset.univ.image e).sum f = Finset.univ.sum f := by
    simpa using Finset.sum_subset (Finset.subset_univ (Finset.univ.image e)) hzero
  rw [← h1]
  rw [Finset.sum_image (fun a _ b _ hab => hinj hab)]
  apply Finset.sum_congr rfl
  intro i _
  rfl

/-- Zero-padding preserves the zero matrix. -/
lemma blockEmb_zero (F : Type*) [Field F] {k d : ℕ} (hk : k ≤ d) :
    blockEmb F hk (0 : Matrix (Fin k) (Fin k) F) = 0 := by
  ext i j
  by_cases h : i.val < k ∧ j.val < k
  · simp only [blockEmb_apply, dite_eq_left h, Matrix.zero_apply]
  · simp only [blockEmb_apply, dite_eq_right h, Matrix.zero_apply]

/-- Zero-padding is additive. -/
lemma blockEmb_add (F : Type*) [Field F] {k d : ℕ} (hk : k ≤ d)
    (A B : Matrix (Fin k) (Fin k) F) :
    blockEmb F hk (A + B) = blockEmb F hk A + blockEmb F hk B := by
  ext i j
  by_cases h : i.val < k ∧ j.val < k
  · simp only [blockEmb_apply, dite_eq_left h, Matrix.add_apply]
  · simp only [blockEmb_apply, dite_eq_right h, Matrix.add_apply, zero_add]

/-- Zero-padding commutes with scalar multiplication. -/
lemma blockEmb_smul (F : Type*) [Field F] {k d : ℕ} (hk : k ≤ d) (c : F)
    (A : Matrix (Fin k) (Fin k) F) :
    blockEmb F hk (c • A) = c • blockEmb F hk A := by
  ext i j
  by_cases h : i.val < k ∧ j.val < k
  · simp only [blockEmb_apply, dite_eq_left h, Matrix.smul_apply]
  · simp only [blockEmb_apply, dite_eq_right h, Matrix.smul_apply, smul_zero]

/-- Zero-padding is multiplicative; it need not preserve the identity when `k < d`. -/
lemma blockEmb_mul (F : Type*) [Field F] {k d : ℕ} (hk : k ≤ d)
    (A B : Matrix (Fin k) (Fin k) F) :
    blockEmb F hk (A * B) = blockEmb F hk A * blockEmb F hk B := by
  ext i j
  -- Split according to whether the row and column lie in the retained block.
  by_cases hi : i.val < k
  · by_cases hj : j.val < k
    · have hL : blockEmb F hk (A * B) i j =
          (A * B) ⟨i.val, hi⟩ ⟨j.val, hj⟩ := by
        rw [blockEmb_apply]
        exact dite_eq_left ⟨hi, hj⟩
      rw [hL, Matrix.mul_apply]
      rw [Matrix.mul_apply]
      -- Intermediate indices outside the retained block contribute zero.
      have hzero : ∀ l : Fin d, k ≤ l.val →
          blockEmb F hk A i l * blockEmb F hk B l j = 0 := by
        intro l hl
        have hA0 : blockEmb F hk A i l = 0 := by
          rw [blockEmb_apply]
          exact dite_eq_right (by omega)
        rw [hA0, zero_mul]
      rw [sum_fin_lt hk _ hzero]
      apply Finset.sum_congr rfl
      intro l _
      have ha : blockEmb F hk A i ⟨l.val, lt_of_lt_of_le l.isLt hk⟩ =
          A ⟨i.val, hi⟩ l := by
        rw [blockEmb_apply]
        exact dite_eq_left ⟨hi, l.isLt⟩
      have hb : blockEmb F hk B ⟨l.val, lt_of_lt_of_le l.isLt hk⟩ j =
          B l ⟨j.val, hj⟩ := by
        rw [blockEmb_apply]
        exact dite_eq_left ⟨l.isLt, hj⟩
      rw [ha, hb]
    · have hL : blockEmb F hk (A * B) i j = 0 := by
        rw [blockEmb_apply]
        exact dite_eq_right (by omega)
      have hterms : ∀ l : Fin d,
          blockEmb F hk A i l * blockEmb F hk B l j = 0 := by
        intro l
        have hB0 : blockEmb F hk B l j = 0 := by
          rw [blockEmb_apply]
          exact dite_eq_right (by omega)
        rw [hB0, mul_zero]
      rw [hL, Matrix.mul_apply, Finset.sum_eq_zero (fun l _ => hterms l)]
  · have hL : blockEmb F hk (A * B) i j = 0 := by
      rw [blockEmb_apply]
      exact dite_eq_right (by omega)
    have hterms : ∀ l : Fin d,
        blockEmb F hk A i l * blockEmb F hk B l j = 0 := by
      intro l
      have hA0 : blockEmb F hk A i l = 0 := by
        rw [blockEmb_apply]
        exact dite_eq_right (by omega)
      rw [hA0, zero_mul]
    rw [hL, Matrix.mul_apply, Finset.sum_eq_zero (fun l _ => hterms l)]

/-- The top-left block recovers the original matrix, so zero-padding is injective. -/
lemma blockEmb_injective (F : Type*) [Field F] {k d : ℕ} (hk : k ≤ d) :
    Function.Injective (blockEmb F hk) := by
  intro A B hAB
  ext a b
  have h := congr_fun (congr_fun hAB (Fin.castLE hk a)) (Fin.castLE hk b)
  have ha : (Fin.castLE hk a).val < k := a.isLt
  have hb : (Fin.castLE hk b).val < k := b.isLt
  rw [blockEmb_apply, blockEmb_apply,
    dite_eq_left ⟨ha, hb⟩, dite_eq_left ⟨ha, hb⟩] at h
  simpa using h

/-- Zero-padding commutes with finite sums. -/
lemma blockEmb_sum (F : Type*) [Field F] {k d : ℕ} (hk : k ≤ d)
    {ι : Type*} (s : Finset ι) (g : ι → Matrix (Fin k) (Fin k) F) :
    blockEmb F hk (∑ x ∈ s, g x) = ∑ x ∈ s, blockEmb F hk (g x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [blockEmb_zero]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, blockEmb_add, ih]

/-! ## Compatibility with word products and evaluation -/

/-- For positive-length words, zero-padding commutes with the noncommutative product.
The positivity hypothesis is essential because zero-padding is nonunital when `k < d`. -/
lemma blockEmb_wordProd (F : Type*) [Field F] {k d : ℕ} (hk : k ≤ d) :
    ∀ {m : ℕ}, 1 ≤ m → ∀ x : Fin m → Matrix (Fin k) (Fin k) F,
      blockEmb F hk (wordProd m x) =
        wordProd m (fun i => blockEmb F hk (x i)) := by
  -- Induct on the word length, using multiplicativity at each successor step.
  intro m
  induction m with
  | zero => intro hm; omega
  | succ m ih =>
      intro hm x
      cases m with
      | zero =>
          simp [wordProd]
      | succ m =>
          change blockEmb F hk
              (x 0 * wordProd (m + 1) (fun i => x i.succ)) =
            blockEmb F hk (x 0) *
              wordProd (m + 1) (fun i => blockEmb F hk (x i.succ))
          rw [blockEmb_mul]
          congr 1
          exact ih (by omega) (fun i => x i.succ)

/-- Multilinear evaluation commutes with zero-padding in positive degree. -/
lemma evalPm_blockEmb (F : Type*) [Field F] {k d : ℕ} (hk : k ≤ d)
    {m : ℕ} (hm : 1 ≤ m) (f : Pm F m)
    (x : Fin m → Matrix (Fin k) (Fin k) F) :
    evalPm F m d f (fun i => blockEmb F hk (x i)) =
      blockEmb F hk (evalPm F m k f x) := by
  -- Finite-sum linearity reduces evaluation compatibility to word compatibility.
  unfold evalPm
  rw [blockEmb_sum]
  apply Finset.sum_congr rfl
  intro σ _
  rw [blockEmb_smul]
  congr 1
  exact (blockEmb_wordProd F hk hm (fun i => x (σ i))).symm

/-- Zero-set inclusion descends along the injective top-left block embedding. -/
lemma ZPm_subset_of_blockEmb (F : Type*) [Field F] {k d : ℕ} (hk : k ≤ d)
    {m : ℕ} (hm : 1 ≤ m) {f g : Pm F m}
    (h : ZPm F m d f ⊆ ZPm F m d g) :
    ZPm F m k f ⊆ ZPm F m k g := by
  -- Embed the tuple, descend the zero, and recover the small evaluation by injectivity.
  intro x hx
  have hx' : evalPm F m k f x = 0 := hx
  have h1 : evalPm F m d f (fun i => blockEmb F hk (x i)) = 0 := by
    rw [evalPm_blockEmb F hk hm f x, hx']
    exact blockEmb_zero F hk
  have h2 : evalPm F m d g (fun i => blockEmb F hk (x i)) = 0 := h h1
  have h3 : blockEmb F hk (evalPm F m k g x) = 0 := by
    rw [← evalPm_blockEmb F hk hm g x]
    exact h2
  have hzero : blockEmb F hk (0 : Matrix (Fin k) (Fin k) F) = 0 :=
    blockEmb_zero F hk
  exact blockEmb_injective F hk (by rw [h3, hzero])

/-! ## Degree zero -/

/-- In degree zero there is one empty word, so evaluation is a scalar multiple of the identity. -/
lemma evalPm_zero_eq (F : Type*) [Field F] {d : ℕ} (f : Pm F 0)
    (x : Fin 0 → Matrix (Fin d) (Fin d) F) :
    evalPm F 0 d f x = f (1 : Equiv.Perm (Fin 0)) • (1 : Matrix (Fin d) (Fin d) F) := by
  -- The symmetric group on `Fin 0` has only the identity permutation.
  classical
  unfold evalPm wordEvalPm
  have hsum : ∑ σ : Equiv.Perm (Fin 0), f σ • wordProd 0 (fun i => x (σ i)) =
      f (1 : Equiv.Perm (Fin 0)) • wordProd 0 (fun i => x ((1 : Equiv.Perm (Fin 0)) i)) := by
    apply Finset.sum_eq_single (1 : Equiv.Perm (Fin 0))
    · intro σ _ hσ
      exfalso
      apply hσ
      ext i
      exact Fin.elim0 i
    · intro hnot
      exact absurd (Finset.mem_univ _) hnot
  rw [hsum]
  simp [wordProd]

/-- The corrected source statement holds in degree zero for every matrix size. -/
lemma paper_thm_source_zero (F : Type*) [Field F] (d : ℕ) :
    paper_thm_source_statement F d 0 := by
  -- If `f = 0`, the zero-set hypothesis forces `g = 0`; otherwise compare at the empty tuple.
  intro hd hsource f g hZ
  let σ0 : Equiv.Perm (Fin 0) := 1
  by_cases hf : f σ0 = 0
  · have hfzero : f = 0 := by
      funext σ
      have hσ : σ = σ0 := by
        ext i
        exact Fin.elim0 i
      rw [hσ]
      exact hf
    have hgσ : g σ0 = 0 := by
      let x0 : Fin 0 → Matrix (Fin d) (Fin d) F := fun i => Fin.elim0 i
      have hx : evalPm F 0 d f x0 = 0 := by
        rw [hfzero]
        simp [evalPm]
      have hgx : evalPm F 0 d g x0 = 0 := hZ hx
      rw [evalPm_zero_eq] at hgx
      have h00 := congr_fun (congr_fun hgx ⟨0, by omega⟩) ⟨0, by omega⟩
      simpa [Matrix.smul_apply] using h00
    have hgzero : g = 0 := by
      funext σ
      have hσ : σ = σ0 := by
        ext i
        exact Fin.elim0 i
      rw [hσ]
      exact hgσ
    refine ⟨0, ?_⟩
    rw [hfzero, hgzero, zero_smul]
  · refine ⟨g σ0 / f σ0, ?_⟩
    funext σ
    have hσ : σ = σ0 := by
      ext i
      exact Fin.elim0 i
    rw [hσ]
    simp only [Pi.smul_apply, smul_eq_mul]
    exact (div_mul_cancel₀ (g σ0) hf).symm

/-! ## Main dimensional reduction -/

/-- The corrected source theorem transfers upward in matrix dimension: if it
holds for `M_k` in degree `m` (with `m < 2k-3`) and `k ≤ d`, then it holds for
`M_d`. -/
theorem paper_thm_source_of_small_dim
    (F : Type*) [Field F] {k d m : ℕ}
    (hk : 2 ≤ k) (hkd : k ≤ d) (hsource_k : m < 2 * k - 3)
    (P : paper_thm_source_statement F k m) :
    paper_thm_source_statement F d m := by
  -- Positive degree uses zero-set descent; degree zero is separate because embedding is nonunital.
  intro hd hsource_d f g hZ
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact paper_thm_source_zero F d hd hsource_d f g hZ
  · obtain ⟨lam, hlam⟩ :=
      P hk hsource_k f g (ZPm_subset_of_blockEmb F hkd hm hZ)
    exact ⟨lam, hlam⟩

universe u

/-- Reduction of the whole corrected source theorem to the two minimal-dimension
boundary families `m = 2d - 4` and `m = 2d - 5`.  All field binders share one
universe so that the boundary hypotheses apply to the target field. -/
theorem paper_thm_source_of_boundary
    (hEven : ∀ (F : Type u) [Field F] (d : ℕ), 2 ≤ d →
      paper_thm_source_statement F d (2 * d - 4))
    (hOdd : ∀ (F : Type u) [Field F] (d : ℕ), 3 ≤ d →
      paper_thm_source_statement F d (2 * d - 5))
    (F : Type u) [Field F] (d m : ℕ) :
    paper_thm_source_statement F d m := by
  intro hd hsource
  have hm_bound : m ≤ 2 * d - 4 := by omega
  rcases Nat.even_or_odd m with ⟨r, hr⟩ | ⟨r, hr⟩
  · -- If m = r + r, the least admissible dimension is k = r + 2.
    have hk2 : 2 ≤ r + 2 := by omega
    have hkd : r + 2 ≤ d := by omega
    have hsource_k : m < 2 * (r + 2) - 3 := by omega
    have hb : m = 2 * (r + 2) - 4 := by omega
    refine paper_thm_source_of_small_dim F hk2 hkd hsource_k ?_ hd hsource
    rw [hb]
    exact hEven F (r + 2) hk2
  · -- If m = 2r + 1, the least admissible dimension is k = r + 3.
    have hk2 : 2 ≤ r + 3 := by omega
    have hk3 : 3 ≤ r + 3 := by omega
    have hkd : r + 3 ≤ d := by omega
    have hsource_k : m < 2 * (r + 3) - 3 := by omega
    have hb : m = 2 * (r + 3) - 5 := by omega
    refine paper_thm_source_of_small_dim F hk2 hkd hsource_k ?_ hd hsource
    rw [hb]
    exact hOdd F (r + 3) hk3

end Zpd.PaperM2.BlockAscent
