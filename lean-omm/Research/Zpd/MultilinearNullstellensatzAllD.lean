import Research.Zpd.MultilinearNullstellensatz

open scoped BigOperators
open Matrix

set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false

namespace Research.Zpd

/-! ## Auxiliary finite-sum lemma -/

lemma sum_fin_lt_two {M : Type*} [AddCommMonoid M] (d : ℕ) (h2 : 2 ≤ d)
    (f : Fin d → M) (hf : ∀ k : Fin d, 2 ≤ k.val → f k = 0) :
    ∑ k : Fin d, f k = f ⟨0, by omega⟩ + f ⟨1, by omega⟩ := by
  let e : Fin 2 → Fin d := Fin.castLE h2
  have hinj : Function.Injective e := Fin.castLE_injective h2
  have hzero : ∀ x ∈ (Finset.univ : Finset (Fin d)), x ∉ Finset.univ.image e → f x = 0 := by
    intro x _ hx
    apply hf
    have hlt : ¬ x.val < 2 := by
      intro hlt
      apply hx
      refine Finset.mem_image.mpr ⟨⟨x.val, hlt⟩, Finset.mem_univ _, ?_⟩
      exact Fin.ext rfl
    exact Nat.le_of_not_lt hlt
  have h1 : (Finset.univ.image e).sum f = Finset.univ.sum f := by
    simpa using Finset.sum_subset (Finset.subset_univ (Finset.univ.image e)) hzero
  rw [← h1]
  rw [Finset.sum_image (fun a _ b _ hab => hinj hab)]
  rw [Fin.sum_univ_two]
  rfl

/-! ## (1) All-size block embedding -/

/-- Zero-padding `B : M_2(F)` into the top-left `2 × 2` block of `M_d(F)`. -/
def blockEmbed (F : Type*) [Field F] (d : ℕ) (B : M2 F) :
    Matrix (Fin d) (Fin d) F :=
  fun i j => if h : i.val < 2 ∧ j.val < 2 then B ⟨i.val, h.1⟩ ⟨j.val, h.2⟩ else 0

@[simp] lemma blockEmbed_apply (F : Type*) [Field F] (d : ℕ) (B : M2 F)
    (i j : Fin d) :
    blockEmbed F d B i j =
      if h : i.val < 2 ∧ j.val < 2 then B ⟨i.val, h.1⟩ ⟨j.val, h.2⟩ else 0 := rfl

lemma blockEmbed_zero (F : Type*) [Field F] (d : ℕ) :
    blockEmbed F d (0 : M2 F) = 0 := by
  ext i j
  simp only [blockEmbed_apply, Matrix.zero_apply]
  by_cases h : i.val < 2 ∧ j.val < 2
  · rw [dite_eq_left h]
  · rw [dite_eq_right h]

lemma blockEmbed_add (F : Type*) [Field F] (d : ℕ) (A B : M2 F) :
    blockEmbed F d (A + B) = blockEmbed F d A + blockEmbed F d B := by
  ext i j
  simp only [blockEmbed_apply, Matrix.add_apply]
  by_cases h : i.val < 2 ∧ j.val < 2
  · rw [dite_eq_left h, dite_eq_left h, dite_eq_left h]
  · rw [dite_eq_right h, dite_eq_right h, dite_eq_right h]
    exact (zero_add 0).symm

lemma blockEmbed_smul (F : Type*) [Field F] (d : ℕ) (c : F) (A : M2 F) :
    blockEmbed F d (c • A) = c • blockEmbed F d A := by
  ext i j
  simp only [blockEmbed_apply, Matrix.smul_apply]
  by_cases h : i.val < 2 ∧ j.val < 2
  · rw [dite_eq_left h, dite_eq_left h]
  · rw [dite_eq_right h, dite_eq_right h]
    exact (smul_zero c).symm

lemma blockEmbed_mul (F : Type*) [Field F] (d : ℕ) (hd : 2 ≤ d) (A B : M2 F) :
    blockEmbed F d (A * B) = blockEmbed F d A * blockEmbed F d B := by
  ext i j
  rw [Matrix.mul_apply]
  by_cases hi : i.val < 2
  · by_cases hj : j.val < 2
    · have hzero : ∀ k : Fin d, 2 ≤ k.val →
          blockEmbed F d A i k * blockEmbed F d B k j = 0 := by
        intro k hk
        have hA0 : blockEmbed F d A i k = 0 := by
          rw [blockEmbed_apply]
          exact dite_eq_right (by omega)
        rw [hA0, zero_mul]
      rw [sum_fin_lt_two d hd _ hzero]
      have hL : blockEmbed F d (A * B) i j = (A * B) ⟨i.val, hi⟩ ⟨j.val, hj⟩ := by
        rw [blockEmbed_apply]
        exact dite_eq_left ⟨hi, hj⟩
      rw [hL]
      have ha0 : blockEmbed F d A i (⟨0, by omega⟩ : Fin d) = A ⟨i.val, hi⟩ 0 := by
        rw [blockEmbed_apply]
        exact dite_eq_left ⟨hi, by simp⟩
      have hb0 : blockEmbed F d B (⟨0, by omega⟩ : Fin d) j = B 0 ⟨j.val, hj⟩ := by
        rw [blockEmbed_apply]
        exact dite_eq_left ⟨by simp, hj⟩
      have ha1 : blockEmbed F d A i (⟨1, by omega⟩ : Fin d) = A ⟨i.val, hi⟩ 1 := by
        rw [blockEmbed_apply]
        exact dite_eq_left ⟨hi, by simp⟩
      have hb1 : blockEmbed F d B (⟨1, by omega⟩ : Fin d) j = B 1 ⟨j.val, hj⟩ := by
        rw [blockEmbed_apply]
        exact dite_eq_left ⟨by simp, hj⟩
      rw [ha0, hb0, ha1, hb1]
      rw [Matrix.mul_apply, Fin.sum_univ_two]
    · have hleft : blockEmbed F d (A * B) i j = 0 := by
        rw [blockEmbed_apply]
        exact dite_eq_right (by omega)
      have hterms : ∀ k : Fin d, blockEmbed F d A i k * blockEmbed F d B k j = 0 := by
        intro k
        have hB0 : blockEmbed F d B k j = 0 := by
          rw [blockEmbed_apply]
          exact dite_eq_right (by omega)
        rw [hB0, mul_zero]
      rw [hleft, Finset.sum_eq_zero (fun k _ => hterms k)]
  · have hleft : blockEmbed F d (A * B) i j = 0 := by
      rw [blockEmbed_apply]
      exact dite_eq_right (by omega)
    have hterms : ∀ k : Fin d, blockEmbed F d A i k * blockEmbed F d B k j = 0 := by
      intro k
      have hA0 : blockEmbed F d A i k = 0 := by
        rw [blockEmbed_apply]
        exact dite_eq_right (by omega)
      rw [hA0, zero_mul]
    rw [hleft, Finset.sum_eq_zero (fun k _ => hterms k)]

lemma blockEmbed_injective (F : Type*) [Field F] (d : ℕ) (hd : 2 ≤ d) :
    Function.Injective (blockEmbed F d) := by
  intro A B hAB
  ext a b
  have h := congr_fun (congr_fun hAB (Fin.castLE hd a)) (Fin.castLE hd b)
  have ha : (Fin.castLE hd a).val < 2 := a.isLt
  have hb : (Fin.castLE hd b).val < 2 := b.isLt
  rw [blockEmbed_apply, blockEmbed_apply, dite_eq_left ⟨ha, hb⟩, dite_eq_left ⟨ha, hb⟩] at h
  simpa using h

lemma blockEmbed_one_mul_self (F : Type*) [Field F] (d : ℕ) (hd : 2 ≤ d) :
    blockEmbed F d (1 : M2 F) * blockEmbed F d 1 = blockEmbed F d 1 := by
  rw [← blockEmbed_mul F d hd, mul_one]

lemma blockEmbed_one_mul (F : Type*) [Field F] (d : ℕ) (hd : 2 ≤ d) (A : M2 F) :
    blockEmbed F d (1 : M2 F) * blockEmbed F d A = blockEmbed F d A := by
  rw [← blockEmbed_mul F d hd, one_mul]

lemma blockEmbed_mul_one (F : Type*) [Field F] (d : ℕ) (hd : 2 ≤ d) (A : M2 F) :
    blockEmbed F d A * blockEmbed F d (1 : M2 F) = blockEmbed F d A := by
  rw [← blockEmbed_mul F d hd, mul_one]

lemma blockEmbed_one_apply (F : Type*) [Field F] (d : ℕ) (i j : Fin d) :
    blockEmbed F d (1 : M2 F) i j = if i = j ∧ i.val < 2 then 1 else 0 := by
  rw [blockEmbed_apply]
  by_cases h : i.val < 2 ∧ j.val < 2
  · rw [dite_eq_left h]
    by_cases hij : i = j
    · subst hij
      simp [h.1]
    · have hne : (⟨i.val, h.1⟩ : Fin 2) ≠ ⟨j.val, h.2⟩ := by
        intro he
        apply hij
        exact Fin.ext (congrArg (fun x : Fin 2 => x.val) he)
      simp [hij, hne, Matrix.one_apply]
  · rw [dite_eq_right h]
    have hnot : ¬ (i = j ∧ i.val < 2) := by
      intro hc
      exact h ⟨hc.2, by rw [← hc.1]; exact hc.2⟩
    rw [ite_eq_right hnot]

lemma blockEmbed_two_one (F : Type*) [Field F] :
    blockEmbed F 2 (1 : M2 F) = 1 := by
  ext i j
  rw [blockEmbed_apply, Matrix.one_apply]
  have hi : i.val < 2 := i.isLt
  have hj : j.val < 2 := j.isLt
  rw [dite_eq_left ⟨hi, hj⟩]
  by_cases hij : i = j
  · subst hij
    simp [hi, hj, Matrix.one_apply]
  · have hne : (⟨i.val, hi⟩ : Fin 2) ≠ ⟨j.val, hj⟩ := by
      intro he
      exact hij (Fin.ext (congrArg (fun x : Fin 2 => x.val) he))
    simp [hij, hne, Matrix.one_apply]

/-- The stated `blockEmbed d 1 = 1` is false for `d ≥ 3`: the embedded identity is
`diag(I₂, 0)`, which differs from the full identity at entry `(2,2)`. -/
lemma blockEmbed_one_ne_one (F : Type*) [Field F] (d : ℕ) (hd : 3 ≤ d) :
    blockEmbed F d (1 : M2 F) ≠ 1 := by
  intro h
  let i : Fin d := ⟨2, by omega⟩
  have hval : blockEmbed F d (1 : M2 F) i i = 0 := by
    rw [blockEmbed_apply]
    exact dite_eq_right (by simp [i])
  have hone : (1 : Matrix (Fin d) (Fin d) F) i i = 1 := by simp
  have := congr_fun (congr_fun h i) i
  rw [hval, hone] at this
  exact one_ne_zero this.symm

/-- `blockEmbed` as an `F`-linear map. -/
def blockEmbedLM (F : Type*) [Field F] (d : ℕ) :
    M2 F →ₗ[F] Matrix (Fin d) (Fin d) F where
  toFun := blockEmbed F d
  map_add' := blockEmbed_add F d
  map_smul' := blockEmbed_smul F d

lemma blockEmbed_sum (F : Type*) [Field F] (d : ℕ) {ι : Type*} (s : Finset ι)
    (g : ι → M2 F) :
    blockEmbed F d (s.sum g) = s.sum (fun x => blockEmbed F d (g x)) := by
  classical
  refine Finset.induction_on s ?_ ?_
  · simp [blockEmbed_zero]
  · intro a s ha ih
    rw [Finset.sum_insert ha, Finset.sum_insert ha, blockEmbed_add, ih]

/-! ## (2) All-size degree-3 evaluation -/

def evalP3d {F : Type*} [Field F] (d : ℕ) (f : P3 F)
    (x : Fin 3 → Matrix (Fin d) (Fin d) F) : Matrix (Fin d) (Fin d) F :=
  ∑ σ : Equiv.Perm (Fin 3), f σ • (x (σ 0) * x (σ 1) * x (σ 2))

def ZP3d {F : Type*} [Field F] (d : ℕ) (f : P3 F) :
    Set (Fin 3 → Matrix (Fin d) (Fin d) F) :=
  {x | evalP3d d f x = 0}

lemma evalP3d_add {F : Type*} [Field F] (d : ℕ) (f g : P3 F)
    (x : Fin 3 → Matrix (Fin d) (Fin d) F) :
    evalP3d d (f + g) x = evalP3d d f x + evalP3d d g x := by
  simp [evalP3d, add_smul, Finset.sum_add_distrib]

lemma evalP3d_smul {F : Type*} [Field F] (d : ℕ) (c : F) (f : P3 F)
    (x : Fin 3 → Matrix (Fin d) (Fin d) F) :
    evalP3d d (c • f) x = c • evalP3d d f x := by
  simp [evalP3d, smul_smul, Finset.smul_sum]

def PI3d (F : Type*) [Field F] (d : ℕ) : Submodule F (P3 F) where
  carrier := {f | ∀ x : Fin 3 → Matrix (Fin d) (Fin d) F, evalP3d d f x = 0}
  add_mem' := by
    intro f g hf hg x
    rw [evalP3d_add, hf x, hg x, add_zero]
  zero_mem' := by
    intro x
    simp [evalP3d]
  smul_mem' := by
    intro c f hf x
    rw [evalP3d_smul, hf x, smul_zero]

/-- Compatibility of the all-size degree-3 evaluation with `blockEmbed`. -/
lemma evalP3d_blockEmbed (F : Type*) [Field F] (d : ℕ) (hd : 2 ≤ d) (f : P3 F)
    (b : Fin 3 → M2 F) :
    evalP3d d f (fun i => blockEmbed F d (b i)) =
      blockEmbed F d (evalP3 f b) := by
  unfold evalP3d evalP3 wordEval
  rw [blockEmbed_sum]
  apply Finset.sum_congr rfl
  intro σ _
  rw [blockEmbed_smul]
  congr 1
  rw [blockEmbed_mul F d hd, blockEmbed_mul F d hd]

/-! ## (3) Zero-set preservation from `M_d` to `M_2` -/

theorem evalP3d_zero_implies_evalP3_zero (F : Type*) [Field F] {d : ℕ} (hd : 2 ≤ d)
    (f g : P3 F)
    (h : ∀ x : Fin 3 → Matrix (Fin d) (Fin d) F,
      evalP3d d f x = 0 → evalP3d d g x = 0) :
    ∀ x : Fin 3 → M2 F, evalP3 f x = 0 → evalP3 g x = 0 := by
  intro x hx
  have hx' : evalP3d d f (fun i => blockEmbed F d (x i)) = 0 := by
    rw [evalP3d_blockEmbed F d hd, hx, blockEmbed_zero F d]
  have hg : evalP3d d g (fun i => blockEmbed F d (x i)) = 0 := h _ hx'
  rw [evalP3d_blockEmbed F d hd] at hg
  have hg_eq : blockEmbed F d (evalP3 g x) = blockEmbed F d 0 := by
    rw [blockEmbed_zero F d]
    exact hg
  exact blockEmbed_injective F d hd hg_eq

theorem ZP3d_subset_ZP3_subset (F : Type*) [Field F] {d : ℕ} (hd : 2 ≤ d)
    (f g : P3 F) (h : ZP3d d f ⊆ ZP3d d g) : ZP3 f ⊆ ZP3 g := by
  intro x hx
  exact evalP3d_zero_implies_evalP3_zero F hd f g (fun y hy => h hy) x hx

/-! ## (4) All-size degree-3 Nullstellensatz and `PI_{d,3} = 0` -/

theorem P3d_nullstellensatz (F : Type*) [Field F] {d : ℕ} (hd : 2 ≤ d)
    (f g : P3 F)
    (h : ∀ x : Fin 3 → Matrix (Fin d) (Fin d) F,
      evalP3d d f x = 0 → evalP3d d g x = 0) :
    ∃ lam : F, g = lam • f :=
  P3_nullstellensatz f g (evalP3d_zero_implies_evalP3_zero F hd f g h)

theorem P3d_nullstellensatz_ZP3d (F : Type*) [Field F] {d : ℕ} (hd : 2 ≤ d)
    (f g : P3 F) (h : ZP3d d f ⊆ ZP3d d g) :
    ∃ lam : F, g = lam • f :=
  P3d_nullstellensatz F hd f g (fun _ hx => h hx)

theorem PI3d_eq_bot (F : Type*) [Field F] {d : ℕ} (hd : 2 ≤ d) :
    PI3d F d = ⊥ := by
  refine le_antisymm ?_ bot_le
  intro f hf
  have hfv : ∀ x : Fin 3 → Matrix (Fin d) (Fin d) F, evalP3d d f x = 0 := hf
  obtain ⟨c, hc⟩ := P3d_nullstellensatz F hd (0 : P3 F) f (by
    intro x _
    exact hfv x)
  have hf0 : f = 0 := by simpa using hc
  rw [Submodule.mem_bot]
  exact hf0

/-! ### Constructive degree-3 separation certificate -/

theorem P3d_separator (F : Type*) [Field F] {d : ℕ} (hd : 2 ≤ d) (f g : P3 F) :
    (∃ lam : F, g = lam • f) ∨
      ∃ x : Fin 3 → Matrix (Fin d) (Fin d) F,
        evalP3d d f x = 0 ∧ evalP3d d g x ≠ 0 := by
  classical
  by_cases h : ∃ lam : F, g = lam • f
  · exact Or.inl h
  · right
    have hnot : ¬ ∀ x : Fin 3 → Matrix (Fin d) (Fin d) F,
        evalP3d d f x = 0 → evalP3d d g x = 0 := by
      intro hall
      exact h (P3d_nullstellensatz F hd f g hall)
    rw [not_forall] at hnot
    rcases hnot with ⟨x, hx⟩
    have hf0 : evalP3d d f x = 0 := by
      by_contra hfne
      exact hx (fun hfzero => absurd hfzero hfne)
    have hgne : evalP3d d g x ≠ 0 := by
      intro hgz
      exact hx (fun _ => hgz)
    exact ⟨x, hf0, hgne⟩

/-! ## (5) Degree-4 results -/

abbrev P4 (F : Type*) [Field F] := Equiv.Perm (Fin 4) → F

def evalP4d {F : Type*} [Field F] (d : ℕ) (f : P4 F)
    (x : Fin 4 → Matrix (Fin d) (Fin d) F) : Matrix (Fin d) (Fin d) F :=
  ∑ σ : Equiv.Perm (Fin 4),
    f σ • (x (σ 0) * x (σ 1) * x (σ 2) * x (σ 3))

lemma evalP4d_add {F : Type*} [Field F] (d : ℕ) (f g : P4 F)
    (x : Fin 4 → Matrix (Fin d) (Fin d) F) :
    evalP4d d (f + g) x = evalP4d d f x + evalP4d d g x := by
  simp [evalP4d, add_smul, Finset.sum_add_distrib]

lemma evalP4d_smul {F : Type*} [Field F] (d : ℕ) (c : F) (f : P4 F)
    (x : Fin 4 → Matrix (Fin d) (Fin d) F) :
    evalP4d d (c • f) x = c • evalP4d d f x := by
  simp [evalP4d, smul_smul, Finset.smul_sum]

def ZP4d {F : Type*} [Field F] (d : ℕ) (f : P4 F) :
    Set (Fin 4 → Matrix (Fin d) (Fin d) F) :=
  {x | evalP4d d f x = 0}

def PI4d (F : Type*) [Field F] (d : ℕ) : Submodule F (P4 F) where
  carrier := {f | ∀ x, evalP4d d f x = 0}
  add_mem' := by
    intro f g hf hg x
    rw [evalP4d_add, hf x, hg x, add_zero]
  zero_mem' := by
    intro x
    simp [evalP4d]
  smul_mem' := by
    intro c f hf x
    rw [evalP4d_smul, hf x, smul_zero]

section MatrixUnitCalculus

variable {F : Type*} [Field F]

/-- Coordinate matrix unit `E_{i,j}` in `M_d(F)`. -/
def Eunit (d : ℕ) (i j : Fin d) : Matrix (Fin d) (Fin d) F :=
  fun k l => if k = i ∧ l = j then 1 else 0

@[simp] lemma Eunit_apply (d : ℕ) (i j k l : Fin d) :
    Eunit (F := F) d i j k l = if k = i ∧ l = j then 1 else 0 := rfl

lemma Eunit_mul (d : ℕ) (i j k l : Fin d) :
    Eunit (F := F) d i j * Eunit d k l =
      if j = k then Eunit d i l else 0 := by
  ext a b
  by_cases hjk : j = k
  · subst hjk
    simp only [↓reduceIte]
    simp only [Matrix.mul_apply, Eunit]
    rw [Finset.sum_eq_single j]
    · by_cases hai : a = i <;> by_cases hbl : b = l <;> simp [hai, hbl]
    · intro x hx hxj
      by_cases hxi : a = i
      · have hnot : ¬(x = j ∧ b = l) := by
          intro h; exact hxj h.1
        simp [hxi, hxj]
      · simp [hxi]
    · intro hnot
      exact absurd (Finset.mem_univ j) hnot
  · simp only [hjk, ↓reduceIte]
    simp only [Matrix.zero_apply, Matrix.mul_apply, Eunit]
    apply Finset.sum_eq_zero
    intro x _
    by_cases hxj : x = j
    · subst hxj
      simp [hjk]
    · simp [hxj]

lemma Eunit_smul_eq_zero {d : ℕ} {i j : Fin d} {a : F}
    (h : a • Eunit (F := F) d i j = 0) : a = 0 := by
  have h' := congr_fun (congr_fun h i) j
  simpa [Eunit] using h'

lemma Eunit_ne_zero {d : ℕ} {i j : Fin d} : Eunit (F := F) d i j ≠ 0 := by
  intro h
  have h' := congr_fun (congr_fun h i) j
  simp [Eunit] at h'

lemma Eunit_four_mul (d : ℕ) (p0 q0 p1 q1 p2 q2 p3 q3 : Fin d) :
    Eunit (F := F) d p0 q0 * Eunit d p1 q1 * Eunit d p2 q2 * Eunit d p3 q3 =
      if q0 = p1 ∧ q1 = p2 ∧ q2 = p3 then Eunit d p0 q3 else 0 := by
  by_cases h01 : q0 = p1 <;> by_cases h12 : q1 = p2 <;> by_cases h23 : q2 = p3 <;>
    simp [Eunit_mul, h01, h12, h23]

def idx3 {d : ℕ} (i0 i1 i2 : Fin d) : Fin 3 → Fin d
  | 0 => i0
  | 1 => i1
  | 2 => i2

@[simp] lemma idx3_zero {d : ℕ} (i0 i1 i2 : Fin d) : idx3 i0 i1 i2 0 = i0 := rfl
@[simp] lemma idx3_one {d : ℕ} (i0 i1 i2 : Fin d) : idx3 i0 i1 i2 1 = i1 := rfl
@[simp] lemma idx3_two {d : ℕ} (i0 i1 i2 : Fin d) : idx3 i0 i1 i2 2 = i2 := rfl

lemma idx3_injective {d : ℕ} {i0 i1 i2 : Fin d}
    (h01 : i0 ≠ i1) (h02 : i0 ≠ i2) (h12 : i1 ≠ i2) :
    Function.Injective (idx3 i0 i1 i2) := by
  intro a b hab
  fin_cases a <;> fin_cases b <;> simp_all [idx3]

def edgeStart : Fin 4 → Fin 3
  | 0 => 0
  | 1 => 0
  | 2 => 1
  | 3 => 1

def edgeEnd : Fin 4 → Fin 3
  | 0 => 0
  | 1 => 1
  | 2 => 1
  | 3 => 2

@[simp] lemma edgeStart_zero : edgeStart 0 = 0 := rfl
@[simp] lemma edgeStart_one : edgeStart 1 = 0 := rfl
@[simp] lemma edgeStart_two : edgeStart 2 = 1 := rfl
@[simp] lemma edgeStart_three : edgeStart 3 = 1 := rfl
@[simp] lemma edgeEnd_zero : edgeEnd 0 = 0 := rfl
@[simp] lemma edgeEnd_one : edgeEnd 1 = 1 := rfl
@[simp] lemma edgeEnd_two : edgeEnd 2 = 1 := rfl
@[simp] lemma edgeEnd_three : edgeEnd 3 = 2 := rfl

def chainEdge {d : ℕ} (i0 i1 i2 : Fin d) (k : Fin 4) : Matrix (Fin d) (Fin d) F :=
  Eunit (F := F) d (idx3 i0 i1 i2 (edgeStart k)) (idx3 i0 i1 i2 (edgeEnd k))

@[simp] lemma chainEdge_zero {d : ℕ} (i0 i1 i2 : Fin d) :
    chainEdge (F := F) i0 i1 i2 0 = Eunit d i0 i0 := by
  simp [chainEdge]

@[simp] lemma chainEdge_one {d : ℕ} (i0 i1 i2 : Fin d) :
    chainEdge (F := F) i0 i1 i2 1 = Eunit d i0 i1 := by
  simp [chainEdge]

@[simp] lemma chainEdge_two {d : ℕ} (i0 i1 i2 : Fin d) :
    chainEdge (F := F) i0 i1 i2 2 = Eunit d i1 i1 := by
  simp [chainEdge]

@[simp] lemma chainEdge_three {d : ℕ} (i0 i1 i2 : Fin d) :
    chainEdge (F := F) i0 i1 i2 3 = Eunit d i1 i2 := by
  simp [chainEdge]

lemma chain_perm_iff (π : Equiv.Perm (Fin 4)) :
    (edgeEnd (π 0) = edgeStart (π 1) ∧
      edgeEnd (π 1) = edgeStart (π 2) ∧
      edgeEnd (π 2) = edgeStart (π 3)) ↔ π = 1 := by
  revert π
  decide -- explicit-proof-exempt: finite check of the 24 permutations of Fin 4

lemma chainEdge_prod {d : ℕ} (i0 i1 i2 : Fin d)
    (h01 : i0 ≠ i1) (h02 : i0 ≠ i2) (h12 : i1 ≠ i2)
    (π : Equiv.Perm (Fin 4)) :
    chainEdge (F := F) i0 i1 i2 (π 0) * chainEdge i0 i1 i2 (π 1) *
        chainEdge i0 i1 i2 (π 2) * chainEdge i0 i1 i2 (π 3) =
      if π = 1 then Eunit (F := F) d i0 i2 else 0 := by
  unfold chainEdge
  rw [Eunit_four_mul]
  have hidx : Function.Injective (idx3 i0 i1 i2) := idx3_injective h01 h02 h12
  have hcond : (idx3 i0 i1 i2 (edgeEnd (π 0)) = idx3 i0 i1 i2 (edgeStart (π 1)) ∧
      idx3 i0 i1 i2 (edgeEnd (π 1)) = idx3 i0 i1 i2 (edgeStart (π 2)) ∧
      idx3 i0 i1 i2 (edgeEnd (π 2)) = idx3 i0 i1 i2 (edgeStart (π 3))) ↔ π = 1 := by
    simp only [hidx.eq_iff]
    exact chain_perm_iff π
  by_cases hπ : π = 1
  · have hc :
        (idx3 i0 i1 i2 (edgeEnd (π 0)) = idx3 i0 i1 i2 (edgeStart (π 1)) ∧
          idx3 i0 i1 i2 (edgeEnd (π 1)) = idx3 i0 i1 i2 (edgeStart (π 2)) ∧
          idx3 i0 i1 i2 (edgeEnd (π 2)) = idx3 i0 i1 i2 (edgeStart (π 3))) :=
      hcond.mpr hπ
    subst hπ
    simp [idx3]
  · have hc :
        ¬(idx3 i0 i1 i2 (edgeEnd (π 0)) = idx3 i0 i1 i2 (edgeStart (π 1)) ∧
          idx3 i0 i1 i2 (edgeEnd (π 1)) = idx3 i0 i1 i2 (edgeStart (π 2)) ∧
          idx3 i0 i1 i2 (edgeEnd (π 2)) = idx3 i0 i1 i2 (edgeStart (π 3))) :=
      fun h => hπ (hcond.mp h)
    simp [hπ, hc]

lemma evalP4d_chainEdge {d : ℕ} (i0 i1 i2 : Fin d)
    (h01 : i0 ≠ i1) (h02 : i0 ≠ i2) (h12 : i1 ≠ i2)
    (f : P4 F) (σ : Equiv.Perm (Fin 4)) :
    evalP4d d f (fun i => chainEdge (F := F) i0 i1 i2 (σ.symm i)) =
      f σ • Eunit (F := F) d i0 i2 := by
  classical
  let x : Fin 4 → Matrix (Fin d) (Fin d) F :=
    fun i => chainEdge (F := F) i0 i1 i2 (σ.symm i)
  have hterm : ∀ τ : Equiv.Perm (Fin 4),
      f τ • (x (τ 0) * x (τ 1) * x (τ 2) * x (τ 3)) =
        if τ = σ then f σ • Eunit (F := F) d i0 i2 else 0 := by
    intro τ
    have hseq : x (τ 0) * x (τ 1) * x (τ 2) * x (τ 3) =
        chainEdge (F := F) i0 i1 i2 ((σ.symm * τ) 0) *
          chainEdge i0 i1 i2 ((σ.symm * τ) 1) *
          chainEdge i0 i1 i2 ((σ.symm * τ) 2) *
          chainEdge i0 i1 i2 ((σ.symm * τ) 3) := rfl
    rw [hseq, chainEdge_prod i0 i1 i2 h01 h02 h12 (σ.symm * τ)]
    have hiff : σ.symm * τ = 1 ↔ τ = σ := by
      constructor
      · intro h
        have hσσ : σ * σ.symm = 1 := mul_inv_cancel σ
        calc τ = (σ * σ.symm) * τ := by rw [hσσ, one_mul]
          _ = σ * (σ.symm * τ) := by rw [mul_assoc]
          _ = σ * 1 := by rw [h]
          _ = σ := by rw [mul_one]
      · intro h
        rw [h]
        exact inv_mul_cancel σ
    by_cases h : τ = σ
    · subst τ
      have h1 : σ.symm * σ = 1 := inv_mul_cancel σ
      simp [h1]
    · have h1 : σ.symm * τ ≠ 1 := fun hh => h (hiff.mp hh)
      simp [h, h1]
  change (∑ τ : Equiv.Perm (Fin 4),
      f τ • (x (τ 0) * x (τ 1) * x (τ 2) * x (τ 3))) =
    f σ • Eunit (F := F) d i0 i2
  simp only [hterm]
  rw [Finset.sum_eq_single σ]
  · simp
  · intro τ _ hτ
    simp [hτ]
  · intro hnot
    exact absurd (Finset.mem_univ σ) hnot

theorem PI4d_eq_bot (F : Type*) [Field F] (d : ℕ) (hd : 3 ≤ d) :
    PI4d F d = ⊥ := by
  classical
  rw [eq_bot_iff]
  intro f hf
  rw [Submodule.mem_bot]
  let i0 : Fin d := ⟨0, by omega⟩
  let i1 : Fin d := ⟨1, by omega⟩
  let i2 : Fin d := ⟨2, by omega⟩
  have h01 : i0 ≠ i1 := by
    intro h; have hv := congr_arg Fin.val h; simp [i0, i1] at hv
  have h02 : i0 ≠ i2 := by
    intro h; have hv := congr_arg Fin.val h; simp [i0, i2] at hv
  have h12 : i1 ≠ i2 := by
    intro h; have hv := congr_arg Fin.val h; simp [i1, i2] at hv
  funext σ
  have hx := hf (fun i => chainEdge (F := F) i0 i1 i2 (σ.symm i))
  rw [evalP4d_chainEdge i0 i1 i2 h01 h02 h12 f σ] at hx
  exact Eunit_smul_eq_zero hx

theorem PI4d_three_eq_bot (F : Type*) [Field F] :
    PI4d F 3 = ⊥ :=
  PI4d_eq_bot F 3 le_rfl

/-- Every nonzero degree-4 form has a nonzero evaluation witness. -/
theorem P4d_nonzero_has_nonzero_eval (F : Type*) [Field F] {d : ℕ} (hd : 3 ≤ d)
    (f : P4 F) (hf : f ≠ 0) :
    ∃ x : Fin 4 → Matrix (Fin d) (Fin d) F, evalP4d d f x ≠ 0 := by
  classical
  by_contra h
  apply hf
  have hmem : f ∈ PI4d F d := by
    intro x
    by_contra hx
    exact h ⟨x, hx⟩
  rw [PI4d_eq_bot F d hd, Submodule.mem_bot] at hmem
  exact hmem

end MatrixUnitCalculus

/-! ### Proposition 6.3: M_3 degree-4 witness -/

/-- `M_3(F)`. -/
abbrev M3 (F : Type*) [Field F] := Matrix (Fin 3) (Fin 3) F

def f4M3 {F : Type*} [Field F] (x : Fin 4 → M3 F) : M3 F :=
  (x 0 * x 1 - x 1 * x 0) * (x 2 * x 3 - x 3 * x 2)

def g4M3 {F : Type*} [Field F] (x : Fin 4 → M3 F) : M3 F :=
  (x 2 * x 3 - x 3 * x 2) * (x 0 * x 1 - x 1 * x 0)

def witnessM3Tuple (F : Type*) [Field F] : Fin 4 → M3 F
  | 0 => Eunit (F := F) 3 0 0
  | 1 => Eunit (F := F) 3 0 1
  | 2 => Eunit (F := F) 3 0 2
  | 3 => Eunit (F := F) 3 2 0

@[simp] lemma witnessM3Tuple_zero (F : Type*) [Field F] :
    witnessM3Tuple F 0 = Eunit (F := F) 3 0 0 := rfl
@[simp] lemma witnessM3Tuple_one (F : Type*) [Field F] :
    witnessM3Tuple F 1 = Eunit (F := F) 3 0 1 := rfl
@[simp] lemma witnessM3Tuple_two (F : Type*) [Field F] :
    witnessM3Tuple F 2 = Eunit (F := F) 3 0 2 := rfl
@[simp] lemma witnessM3Tuple_three (F : Type*) [Field F] :
    witnessM3Tuple F 3 = Eunit (F := F) 3 2 0 := rfl

lemma f4M3_witness (F : Type*) [Field F] :
    f4M3 (witnessM3Tuple F) = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [f4M3, witnessM3Tuple, Eunit_mul, Matrix.mul_apply, Matrix.sub_apply, Eunit]

lemma g4M3_witness (F : Type*) [Field F] :
    g4M3 (witnessM3Tuple F) = Eunit (F := F) 3 0 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [g4M3, witnessM3Tuple, Eunit_mul, Matrix.mul_apply, Matrix.sub_apply, Eunit]

theorem zeroSet_not_subset_M3 (F : Type*) [Field F] :
    ¬ ({x : Fin 4 → M3 F | f4M3 x = 0} ⊆
        {x : Fin 4 → M3 F | g4M3 x = 0}) := by
  intro h
  have hg : g4M3 (witnessM3Tuple F) = 0 :=
    h (f4M3_witness F)
  rw [g4M3_witness F] at hg
  exact Eunit_ne_zero (F := F) (d := 3) (i := (0 : Fin 3)) (j := (1 : Fin 3)) hg

/-- Swapped witness giving the reverse separation direction. -/
def witnessM3TupleSwap (F : Type*) [Field F] : Fin 4 → M3 F
  | 0 => Eunit (F := F) 3 0 2
  | 1 => Eunit (F := F) 3 2 0
  | 2 => Eunit (F := F) 3 0 0
  | 3 => Eunit (F := F) 3 0 1

@[simp] lemma witnessM3TupleSwap_zero (F : Type*) [Field F] :
    witnessM3TupleSwap F 0 = Eunit (F := F) 3 0 2 := rfl
@[simp] lemma witnessM3TupleSwap_one (F : Type*) [Field F] :
    witnessM3TupleSwap F 1 = Eunit (F := F) 3 2 0 := rfl
@[simp] lemma witnessM3TupleSwap_two (F : Type*) [Field F] :
    witnessM3TupleSwap F 2 = Eunit (F := F) 3 0 0 := rfl
@[simp] lemma witnessM3TupleSwap_three (F : Type*) [Field F] :
    witnessM3TupleSwap F 3 = Eunit (F := F) 3 0 1 := rfl

lemma f4M3_swap_witness (F : Type*) [Field F] :
    f4M3 (witnessM3TupleSwap F) = Eunit (F := F) 3 0 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [f4M3, witnessM3TupleSwap, Eunit_mul, Matrix.mul_apply, Matrix.sub_apply, Eunit]

lemma g4M3_swap_witness (F : Type*) [Field F] :
    g4M3 (witnessM3TupleSwap F) = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [g4M3, witnessM3TupleSwap, Eunit_mul, Matrix.mul_apply, Matrix.sub_apply, Eunit]

theorem zeroSet_not_subset_M3_reverse (F : Type*) [Field F] :
    ¬ ({x : Fin 4 → M3 F | g4M3 x = 0} ⊆
        {x : Fin 4 → M3 F | f4M3 x = 0}) := by
  intro h
  have hf : f4M3 (witnessM3TupleSwap F) = 0 :=
    h (g4M3_swap_witness F)
  rw [f4M3_swap_witness F] at hf
  exact Eunit_ne_zero (F := F) (d := 3) (i := (0 : Fin 3)) (j := (1 : Fin 3)) hf

end Research.Zpd
