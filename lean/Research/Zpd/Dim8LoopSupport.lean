import Research.Zpd.Dim8BlocksHigh

/-!
# Loop-exclusion support analysis for the split `M₂(F)`-block strata

This candidate module supplies the zpd-only support lemmas for the
`prop:blocks` branch of the eight-dimensional classification:

* generic loop contradictions (`loop_contra_of_corner_dim_one`,
  `loop_contra_of_support_only_diag`) built on `fieldBlock_loop_contra`;
* diagonal-corner exclusions for `t = 3`, `t = 2`, and `t = 1`
  (`block_t3_diag_eq_zero`, `block_t2_diag_eq_zero`,
  `block_t1_diag_eq_zero`), with no `¬ IsTwoSidedZPDAlgebra` hypothesis;
* the resulting support reductions: for `t = 3` the radical is a single
  one-dimensional off-diagonal field corner and squares to zero
  (`block_t3_support_offdiag`), for `t = 2` the radical squares to zero
  (`block_t2_radical_sq_eq_bot`) and its support falls into the possible
  off-diagonal shapes (`block_t2_support_cases`), and for
  `t = 1` the radical is a single three-dimensional cross corner
  (`block_t1_cross_support`).

All names live in `Zpd.Dim8LoopSupport` and only reuse canonical modules.
-/

open scoped TensorProduct
open LinearMap

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option maxHeartbeats 800000

universe u

namespace Zpd
open Dim8BlocksFwd
open Dim8BlocksMain
open Dim8BlocksHigh
namespace Dim8LoopSupport

noncomputable section

variable {F : Type u} [Field F]

/-! ## Basic Peirce data for the block section -/

/-- The family of block idempotents attached to a section `σ`. -/
abbrev blockPeirce {A : Type u} [Ring A] [Algebra F A] {t : ℕ}
    (σ : BlockQuot F t →ₐ[F] A) : Option (Fin t) → A :=
  fun o => σ (blockComp (F := F) t o)

/-- The dimension of the Peirce corner `e_p J e_q` of the Jacobson radical. -/
abbrev cornerDim {A : Type u} [Ring A] [Algebra F A] [FiniteDimensional F A] {t : ℕ}
    (σ : BlockQuot F t →ₐ[F] A) (p q : Option (Fin t)) : ℕ :=
  Module.finrank F
    (peirceSub (F := F) (blockPeirce σ) (Ring.jacobson A) p q)

/-- The block idempotents form an orthogonal family. -/
lemma blockPeirce_mul {A : Type u} [Ring A] [Algebra F A] {t : ℕ}
    (σ : BlockQuot F t →ₐ[F] A) :
    ∀ p q : Option (Fin t),
      blockPeirce σ p * blockPeirce σ q =
        if p = q then blockPeirce σ p else 0 := by
  intro p q
  dsimp only [blockPeirce]
  rw [← map_mul, blockComp_mul]
  split_ifs with h
  · rfl
  · exact map_zero σ

/-- The block idempotents sum to one. -/
lemma blockPeirce_sum {A : Type u} [Ring A] [Algebra F A] {t : ℕ}
    (σ : BlockQuot F t →ₐ[F] A) :
    ∑ p : Option (Fin t), blockPeirce σ p = 1 := by
  dsimp only [blockPeirce]
  rw [← map_sum, blockComp_sum, map_one]

/-- The sum of the corner dimensions is the dimension of the radical. -/
lemma cornerDim_sum {A : Type u} [Ring A] [Algebra F A] [FiniteDimensional F A] {t : ℕ}
    (σ : BlockQuot F t →ₐ[F] A) :
    ∑ p : Option (Fin t), ∑ q : Option (Fin t), cornerDim (F := F) σ p q =
      Module.finrank F (idealSubmoduleF (F := F) (Ring.jacobson A)) := by
  exact (finrank_ideal_eq_sum_peirce (F := F) (e := blockPeirce σ)
    (Ring.jacobson A) (blockPeirce_mul σ) (blockPeirce_sum σ)).symm

/-- The same sum written over pairs. -/
lemma cornerDim_pair_sum {A : Type u} [Ring A] [Algebra F A] [FiniteDimensional F A]
    {t : ℕ} (σ : BlockQuot F t →ₐ[F] A) :
    ∑ x : Option (Fin t) × Option (Fin t), cornerDim (F := F) σ x.1 x.2 =
      Module.finrank F (idealSubmoduleF (F := F) (Ring.jacobson A)) := by
  rw [Fintype.sum_prod_type, cornerDim_sum]

/-! ## Elementary finite-sum arithmetic -/

/-- A sum over three distinct indices is at most the total sum. -/
lemma sum_triple_le_total {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : ι → ℕ) {i j k : ι} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    f i + (f j + f k) ≤ ∑ x, f x := by
  have hsub : ({i, j, k} : Finset ι) ⊆ Finset.univ := Finset.subset_univ _
  have h := Finset.sum_le_sum_of_subset_of_nonneg hsub
    (fun x _ _ => Nat.zero_le (f x))
  have hi : i ∉ ({j, k} : Finset ι) := by
    rw [Finset.mem_insert, Finset.mem_singleton]
    exact not_or.mpr ⟨hij, hik⟩
  have hsum3 : (∑ x ∈ ({i, j, k} : Finset ι), f x) = f i + (f j + f k) := by
    rw [Finset.sum_insert hi, Finset.sum_pair hjk]
  rwa [hsum3] at h

/-! ## Generic loop contradictions -/

/-- If a field-block diagonal corner is one-dimensional and no other corner
forms a two-way chain through it, then the algebra cannot be zpd. -/
lemma loop_contra_of_corner_dim_one
    {A : Type u} [Ring A] [Algebra F A] [FiniteDimensional F A] {t : ℕ}
    (σ : BlockQuot F t →ₐ[F] A) (π : A →ₐ[F] BlockQuot F t)
    (hπσ : ∀ b, π (σ b) = b)
    (hker : RingHom.ker (π : A →+* BlockQuot F t) = Ring.jacobson A)
    (hzpd : IsZPDAlgebra (K := F) (A := A))
    (i : Fin t)
    (hdii : cornerDim (F := F) σ (some i) (some i) = 1)
    (hno_two_way : ∀ q : Option (Fin t), q ≠ some i →
      cornerDim (F := F) σ (some i) q = 0 ∨
      cornerDim (F := F) σ q (some i) = 0) :
    False := by
  classical
  let J : Ideal A := Ring.jacobson A
  let e : Option (Fin t) → A := blockPeirce σ
  have he_mul : ∀ p q : Option (Fin t), e p * e q = if p = q then e p else 0 :=
    blockPeirce_mul σ
  have he_sum : ∑ p : Option (Fin t), e p = 1 := blockPeirce_sum σ
  have hJnil : IsNilpotent J :=
    (ZpdPaper.thm_radical_nilpotent (F := F) (A := A)).1
  have hdii' : Module.finrank F (peirceSub (F := F) e J (some i) (some i)) = 1 := hdii
  have hne : Module.finrank F (peirceSub (F := F) e J (some i) (some i)) ≠ 0 := by
    rw [hdii']
    norm_num
  obtain ⟨z, hzW, hz0⟩ := exists_nonzero_in_corner (F := F) (e := e) (J := J)
    (p := some i) (q := some i) hne
  -- every product through a corner `(some i, q)` back to `(some i, some i)` vanishes
  have hchain : ∀ q : Option (Fin t), ∀ z w : A,
      z ∈ peirceSub (F := F) e J (some i) q →
      w ∈ peirceSub (F := F) e J q (some i) → z * w = 0 := by
    intro q z0 w0 hz hw
    by_cases hqi : q = some i
    · subst hqi
      exact corner_mul_eq_zero_of_finrank_one (F := F) he_mul hJnil hdii' hz hw
    · rcases hno_two_way q hqi with hzero_q | hzero_q
      · have hz0' : z0 = 0 :=
          eq_zero_of_mem_peirceSub_of_finrank_zero (F := F) he_mul hzero_q hz
        rw [hz0', zero_mul]
      · have hw0' : w0 = 0 :=
          eq_zero_of_mem_peirceSub_of_finrank_zero (F := F) he_mul hzero_q hw
        rw [hw0', mul_zero]
  have hproj_zero : ∀ x y : idealSubmoduleF (F := F) J,
      e (some i) * ((x : A) * (y : A)) * e (some i) = 0 :=
    fun x y => peirce_projection_mul_eq_zero (F := F) he_mul he_sum (some i) hchain x y
  -- the nonzero corner element is not a product of two radical elements
  have hz2 : z ∉ J ^ 2 := by
    intro hzmem
    have hzJ2 : z ∈ J * J := by rwa [← ideal_sq_eq_mul]
    have hzero : e (some i) * z * e (some i) = 0 := by
      refine Submodule.mul_induction_on hzJ2 ?_ ?_
      · intro a ha b hb
        exact hproj_zero ⟨a, ha⟩ ⟨b, hb⟩
      · intro a b ha hb
        calc e (some i) * (a + b) * e (some i)
            = e (some i) * a * e (some i) + e (some i) * b * e (some i) := by
                rw [mul_add, add_mul]
          _ = 0 := by rw [ha, hb, add_zero]
    rw [hzW.2] at hzero
    exact hz0 hzero
  exact fieldBlock_loop_contra (F := F) σ π hπσ hker hzpd i hzW.1 hzW.2 hz2

/-- If the radical is supported only in one diagonal corner `(some i, some i)`
and is nonzero, then the algebra cannot be zpd (nilpotence produces an element
of that corner outside `J²`). -/
lemma loop_contra_of_support_only_diag
    {A : Type u} [Ring A] [Algebra F A] [FiniteDimensional F A] {t : ℕ}
    (σ : BlockQuot F t →ₐ[F] A) (π : A →ₐ[F] BlockQuot F t)
    (hπσ : ∀ b, π (σ b) = b)
    (hker : RingHom.ker (π : A →+* BlockQuot F t) = Ring.jacobson A)
    (hzpd : IsZPDAlgebra (K := F) (A := A))
    (i : Fin t)
    (hdim_pos : 0 < Module.finrank F (idealSubmoduleF (F := F) (Ring.jacobson A)))
    (hzero_other : ∀ p q : Option (Fin t), (p, q) ≠ (some i, some i) →
      cornerDim (F := F) σ p q = 0) :
    False := by
  classical
  let J : Ideal A := Ring.jacobson A
  let e : Option (Fin t) → A := blockPeirce σ
  have he_mul : ∀ p q : Option (Fin t), e p * e q = if p = q then e p else 0 :=
    blockPeirce_mul σ
  have he_sum : ∑ p : Option (Fin t), e p = 1 := blockPeirce_sum σ
  have hJnil : IsNilpotent J :=
    (ZpdPaper.thm_radical_nilpotent (F := F) (A := A)).1
  have hdim_pos' : 0 < Module.finrank F (idealSubmoduleF (F := F) J) := hdim_pos
  have hJ2ne : J ^ 2 ≠ J :=
    ideal_pow_two_ne_self_of_finrank_pos (F := F) J hJnil hdim_pos'
  have hJ2le : J ^ 2 ≤ J := by
    rw [ideal_sq_eq_mul]
    exact Ideal.mul_le_left (I := J) (J := J)
  have hex : ∃ z : A, z ∈ J ∧ z ∉ J ^ 2 := by
    by_contra h
    apply hJ2ne
    apply le_antisymm hJ2le
    intro x hx
    by_contra hx2
    exact h ⟨x, hx, hx2⟩
  obtain ⟨z, hzJ, hz2⟩ := hex
  let zJ : idealSubmoduleF (F := F) J := ⟨z, hzJ⟩
  -- only the `(some i, some i)` Peirce component of `z` survives
  have hcomp_zero : ∀ p q : Option (Fin t), (p, q) ≠ (some i, some i) →
      ((peirceComponent (F := F) e J he_mul p q zJ :
        peirceSub (F := F) e J p q) : A) = 0 := by
    intro p q hne
    exact eq_zero_of_mem_peirceSub_of_finrank_zero (F := F) he_mul
      (hzero_other p q hne) (peirceComponent (F := F) e J he_mul p q zJ).2
  have hzdiag : e (some i) * z * e (some i) = z := by
    calc e (some i) * z * e (some i)
        = ((peirceComponent (F := F) e J he_mul (some i) (some i) zJ :
            peirceSub (F := F) e J (some i) (some i)) : A) := rfl
      _ = ∑ p : Option (Fin t), ∑ q : Option (Fin t),
            ((peirceComponent (F := F) e J he_mul p q zJ :
              peirceSub (F := F) e J p q) : A) := by
          rw [Finset.sum_eq_single (some i)]
          · rw [Finset.sum_eq_single (some i)]
            · intro q _ hq
              exact hcomp_zero (some i) q (fun h => hq (congrArg Prod.snd h))
            · intro h
              exact absurd (Finset.mem_univ _) h
          · intro p _ hp
            apply Finset.sum_eq_zero
            intro q _
            exact hcomp_zero p q (fun h => hp (congrArg Prod.fst h))
          · intro h
            exact absurd (Finset.mem_univ _) h
      _ = (zJ : A) := sum_peirceComponent_eq (F := F) he_mul he_sum zJ
      _ = z := rfl
  exact fieldBlock_loop_contra (F := F) σ π hπσ hker hzpd i hzJ hzdiag hz2

/-! ## `t = 3`: diagonal exclusion and off-diagonal support -/

/-- In the `t = 3` stratum a nonzero diagonal field corner contradicts zpd. -/
lemma block_t3_diag_false
    {A : Type u} [Ring A] [Algebra F A] [FiniteDimensional F A]
    (σ : BlockQuot F 3 →ₐ[F] A) (π : A →ₐ[F] BlockQuot F 3)
    (hπσ : ∀ b, π (σ b) = b)
    (hker : RingHom.ker (π : A →+* BlockQuot F 3) = Ring.jacobson A)
    (hzpd : IsZPDAlgebra (K := F) (A := A))
    (hJeq : Module.finrank F (idealSubmoduleF (F := F) (Ring.jacobson A)) + (4 + 3) = 8)
    (i : Fin 3)
    (hdi : cornerDim (F := F) σ (some i) (some i) ≠ 0) : False := by
  classical
  let J : Ideal A := Ring.jacobson A
  let e : Option (Fin 3) → A := blockPeirce σ
  have he_mul : ∀ p q : Option (Fin 3), e p * e q = if p = q then e p else 0 :=
    blockPeirce_mul σ
  let d : Option (Fin 3) → Option (Fin 3) → ℕ := fun p q => cornerDim (F := F) σ p q
  have hJdim : Module.finrank F (idealSubmoduleF (F := F) J) = 1 := by
    have h := hJeq
    norm_num at h
    exact h
  have hsum_prod : ∑ x : Option (Fin 3) × Option (Fin 3), d x.1 x.2 = 1 := by
    rw [Fintype.sum_prod_type]
    change ∑ p : Option (Fin 3), ∑ q : Option (Fin 3), cornerDim (F := F) σ p q = 1
    rw [cornerDim_sum (F := F) σ, hJdim]
  have hge1 : 1 ≤ d (some i) (some i) := by
    have h := corner_lower_bound (F := F) (e := e) σ J (fun _ => rfl) he_mul
      (p := some i) (q := some i) hdi
    simpa only [cornerLB] using h
  have hle1 : d (some i) (some i) ≤ 1 := by
    have h := sum_le_total (fun x : Option (Fin 3) × Option (Fin 3) => d x.1 x.2)
      (some i, some i)
    rwa [hsum_prod] at h
  have hdi1 : d (some i) (some i) = 1 := le_antisymm hle1 hge1
  have hzero_other : ∀ p q : Option (Fin 3), (p, q) ≠ (some i, some i) →
      cornerDim (F := F) σ p q = 0 := by
    intro p q hne
    have hsum_eq : ∑ x : Option (Fin 3) × Option (Fin 3), d x.1 x.2 =
        d (some i) (some i) := by
      rw [hsum_prod, hdi1]
    exact eq_zero_of_sum_eq_eq (fun x : Option (Fin 3) × Option (Fin 3) => d x.1 x.2)
      (i := (some i, some i)) (j := (p, q)) hne hsum_eq
  have hdim_pos : 0 < Module.finrank F (idealSubmoduleF (F := F) (Ring.jacobson A)) := by
    rw [show Ring.jacobson A = J from rfl, hJdim]
    norm_num
  exact loop_contra_of_support_only_diag (F := F) σ π hπσ hker hzpd i hdim_pos hzero_other

/-- Every diagonal field corner vanishes in the zpd `t = 3` stratum. -/
lemma block_t3_diag_eq_zero
    {A : Type u} [Ring A] [Algebra F A] [FiniteDimensional F A]
    (σ : BlockQuot F 3 →ₐ[F] A) (π : A →ₐ[F] BlockQuot F 3)
    (hπσ : ∀ b, π (σ b) = b)
    (hker : RingHom.ker (π : A →+* BlockQuot F 3) = Ring.jacobson A)
    (hzpd : IsZPDAlgebra (K := F) (A := A))
    (hJeq : Module.finrank F (idealSubmoduleF (F := F) (Ring.jacobson A)) + (4 + 3) = 8)
    (i : Fin 3) :
    cornerDim (F := F) σ (some i) (some i) = 0 := by
  by_contra h
  exact block_t3_diag_false (F := F) σ π hπσ hker hzpd hJeq i h

/-- In the zpd `t = 3` stratum the one-dimensional radical is a single
off-diagonal field corner `(some i, some j)`, `i ≠ j`, and squares to zero. -/
lemma block_t3_support_offdiag
    {A : Type u} [Ring A] [Algebra F A] [FiniteDimensional F A]
    (σ : BlockQuot F 3 →ₐ[F] A) (π : A →ₐ[F] BlockQuot F 3)
    (hπσ : ∀ b, π (σ b) = b)
    (hker : RingHom.ker (π : A →+* BlockQuot F 3) = Ring.jacobson A)
    (hzpd : IsZPDAlgebra (K := F) (A := A))
    (hJeq : Module.finrank F (idealSubmoduleF (F := F) (Ring.jacobson A)) + (4 + 3) = 8) :
    ∃ i j : Fin 3, i ≠ j ∧
      cornerDim (F := F) σ (some i) (some j) = 1 ∧
      (∀ p q : Option (Fin 3), (p, q) ≠ (some i, some j) →
        cornerDim (F := F) σ p q = 0) ∧
      (Ring.jacobson A) * (Ring.jacobson A) = ⊥ := by
  classical
  let J : Ideal A := Ring.jacobson A
  let e : Option (Fin 3) → A := blockPeirce σ
  have he_mul : ∀ p q : Option (Fin 3), e p * e q = if p = q then e p else 0 :=
    blockPeirce_mul σ
  have he_sum : ∑ p : Option (Fin 3), e p = 1 := blockPeirce_sum σ
  let d : Option (Fin 3) → Option (Fin 3) → ℕ := fun p q => cornerDim (F := F) σ p q
  have hJdim : Module.finrank F (idealSubmoduleF (F := F) J) = 1 := by
    have h := hJeq
    norm_num at h
    exact h
  have hsum_prod : ∑ x : Option (Fin 3) × Option (Fin 3), d x.1 x.2 = 1 := by
    rw [Fintype.sum_prod_type]
    change ∑ p : Option (Fin 3), ∑ q : Option (Fin 3), cornerDim (F := F) σ p q = 1
    rw [cornerDim_sum (F := F) σ, hJdim]
  have hnn0 : d none none = 0 := by
    exact corner_eq_zero_of_lower_bound_gt
      (f := fun x : Option (Fin 3) × Option (Fin 3) => d x.1 x.2)
      (n := 1) (lb := 4) hsum_prod (by norm_num) (i := (none, none))
      (fun hne => by
        have h := corner_lower_bound (F := F) (e := e) σ J (fun _ => rfl) he_mul
          (p := none) (q := none) hne
        simpa only [cornerLB] using h)
  have hcrossL0 : ∀ i : Fin 3, d none (some i) = 0 := by
    intro i
    exact corner_eq_zero_of_lower_bound_gt
      (f := fun x : Option (Fin 3) × Option (Fin 3) => d x.1 x.2)
      (n := 1) (lb := 2) hsum_prod (by norm_num) (i := (none, some i))
      (fun hne => by
        have h := corner_lower_bound (F := F) (e := e) σ J (fun _ => rfl) he_mul
          (p := none) (q := some i) hne
        simpa only [cornerLB] using h)
  have hcrossR0 : ∀ i : Fin 3, d (some i) none = 0 := by
    intro i
    exact corner_eq_zero_of_lower_bound_gt
      (f := fun x : Option (Fin 3) × Option (Fin 3) => d x.1 x.2)
      (n := 1) (lb := 2) hsum_prod (by norm_num) (i := (some i, none))
      (fun hne => by
        have h := corner_lower_bound (F := F) (e := e) σ J (fun _ => rfl) he_mul
          (p := some i) (q := none) hne
        simpa only [cornerLB] using h)
  have hdiag0 : ∀ i : Fin 3, d (some i) (some i) = 0 := fun i =>
    block_t3_diag_eq_zero (F := F) σ π hπσ hker hzpd hJeq i
  have hsum_ne : (∑ x : Option (Fin 3) × Option (Fin 3), d x.1 x.2) ≠ 0 := by
    rw [hsum_prod]
    norm_num
  obtain ⟨x0, _, hx0ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum_ne
  rcases x0 with ⟨p0, q0⟩
  cases p0 with
  | none =>
    cases q0 with
    | none => exact absurd hnn0 hx0ne
    | some j => exact absurd (hcrossL0 j) hx0ne
  | some i =>
    cases q0 with
    | none => exact absurd (hcrossR0 i) hx0ne
    | some j =>
      by_cases hij : i = j
      · subst hij
        exact absurd (hdiag0 i) hx0ne
      · have hd_ne : d (some i) (some j) ≠ 0 := hx0ne
        have hge1 : 1 ≤ d (some i) (some j) := by
          have h := corner_lower_bound (F := F) (e := e) σ J (fun _ => rfl) he_mul
            (p := some i) (q := some j) hd_ne
          simpa only [cornerLB] using h
        have hle1 : d (some i) (some j) ≤ 1 := by
          have h := sum_le_total
            (fun x : Option (Fin 3) × Option (Fin 3) => d x.1 x.2) (some i, some j)
          rwa [hsum_prod] at h
        have hd1 : d (some i) (some j) = 1 := le_antisymm hle1 hge1
        have hzero_other : ∀ p q : Option (Fin 3), (p, q) ≠ (some i, some j) →
            cornerDim (F := F) σ p q = 0 := by
          intro p q hne
          have hsum_eq : ∑ x : Option (Fin 3) × Option (Fin 3), d x.1 x.2 =
              d (some i) (some j) := by
            rw [hsum_prod, hd1]
          exact eq_zero_of_sum_eq_eq
            (fun x : Option (Fin 3) × Option (Fin 3) => d x.1 x.2)
            (i := (some i, some j)) (j := (p, q)) hne hsum_eq
        have hJ2 : J * J = ⊥ := by
          refine ideal_mul_eq_bot_of_peirce_support (F := F) he_mul he_sum (I := J)
            (S := fun p q => p = some i ∧ q = some j) ?_ ?_
          · intro p q hS
            apply hzero_other p q
            intro h
            exact hS ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
          · intro p q r s hpq hrs hqr _
            rcases hpq with ⟨hp, hq⟩
            rcases hrs with ⟨hr, hs⟩
            have hji : j = i := by
              have h : some j = some i := hq.symm.trans (hqr.trans hr)
              exact Option.some.inj h
            exact hij hji.symm
        exact ⟨i, j, hij, hd1, hzero_other, hJ2⟩

/-! ## `t = 2`: diagonal exclusion and square-zero radical -/

/-- In the `t = 2` stratum a nonzero diagonal field corner contradicts zpd. -/
lemma block_t2_diag_false
    {A : Type u} [Ring A] [Algebra F A] [FiniteDimensional F A]
    (σ : BlockQuot F 2 →ₐ[F] A) (π : A →ₐ[F] BlockQuot F 2)
    (hπσ : ∀ b, π (σ b) = b)
    (hker : RingHom.ker (π : A →+* BlockQuot F 2) = Ring.jacobson A)
    (hzpd : IsZPDAlgebra (K := F) (A := A))
    (hJeq : Module.finrank F (idealSubmoduleF (F := F) (Ring.jacobson A)) + (4 + 2) = 8)
    (i : Fin 2)
    (hdi : cornerDim (F := F) σ (some i) (some i) ≠ 0) : False := by
  classical
  let J : Ideal A := Ring.jacobson A
  let e : Option (Fin 2) → A := blockPeirce σ
  have he_mul : ∀ p q : Option (Fin 2), e p * e q = if p = q then e p else 0 :=
    blockPeirce_mul σ
  let d : Option (Fin 2) → Option (Fin 2) → ℕ := fun p q => cornerDim (F := F) σ p q
  have hJdim : Module.finrank F (idealSubmoduleF (F := F) J) = 2 := by
    have h := hJeq
    norm_num at h
    exact h
  have hsum_prod : ∑ x : Option (Fin 2) × Option (Fin 2), d x.1 x.2 = 2 := by
    rw [Fintype.sum_prod_type]
    change ∑ p : Option (Fin 2), ∑ q : Option (Fin 2), cornerDim (F := F) σ p q = 2
    rw [cornerDim_sum (F := F) σ, hJdim]
  have hge1 : 1 ≤ d (some i) (some i) := by
    have h := corner_lower_bound (F := F) (e := e) σ J (fun _ => rfl) he_mul
      (p := some i) (q := some i) hdi
    simpa only [cornerLB] using h
  have hle2 : d (some i) (some i) ≤ 2 := by
    have h := sum_le_total (fun x : Option (Fin 2) × Option (Fin 2) => d x.1 x.2)
      (some i, some i)
    rwa [hsum_prod] at h
  by_cases hD2 : d (some i) (some i) = 2
  · -- the whole radical lies in the diagonal corner
    have hzero_other : ∀ p q : Option (Fin 2), (p, q) ≠ (some i, some i) →
        cornerDim (F := F) σ p q = 0 := by
      intro p q hne
      have hsum_eq : ∑ x : Option (Fin 2) × Option (Fin 2), d x.1 x.2 =
          d (some i) (some i) := by
        rw [hsum_prod, hD2]
      exact eq_zero_of_sum_eq_eq (fun x : Option (Fin 2) × Option (Fin 2) => d x.1 x.2)
        (i := (some i, some i)) (j := (p, q)) hne hsum_eq
    have hdim_pos : 0 < Module.finrank F (idealSubmoduleF (F := F) (Ring.jacobson A)) := by
      rw [show Ring.jacobson A = J from rfl, hJdim]
      norm_num
    exact loop_contra_of_support_only_diag (F := F) σ π hπσ hker hzpd i hdim_pos hzero_other
  · -- the diagonal corner is one-dimensional; no two-way chain can pass through it
    have hD1 : d (some i) (some i) = 1 := by
      have hlt : d (some i) (some i) < 2 := lt_of_le_of_ne hle2 hD2
      have hle1 : d (some i) (some i) ≤ 1 := Nat.lt_succ_iff.mp hlt
      exact le_antisymm hle1 hge1
    have hno_two_way : ∀ q : Option (Fin 2), q ≠ some i →
        cornerDim (F := F) σ (some i) q = 0 ∨
        cornerDim (F := F) σ q (some i) = 0 := by
      intro q hq
      by_cases hleft : d (some i) q = 0
      · exact Or.inl hleft
      · right
        by_contra hright
        have htriple : 3 ≤ d (some i) q +
            (d q (some i) + d (some i) (some i)) := by
          have ha : 1 ≤ d (some i) q := Nat.pos_of_ne_zero hleft
          have hb : 1 ≤ d q (some i) := Nat.pos_of_ne_zero hright
          have hc : 1 ≤ d (some i) (some i) := by rw [hD1]
          calc (3 : ℕ) = 1 + (1 + 1) := by norm_num
            _ ≤ d (some i) q + (d q (some i) + d (some i) (some i)) :=
                Nat.add_le_add ha (Nat.add_le_add hb hc)
        have hle_total : d (some i) q +
            (d q (some i) + d (some i) (some i)) ≤ 2 := by
          have hdist1 : (some i, q) ≠ (q, some i) := by
            intro h
            exact hq (congrArg Prod.fst h).symm
          have hdist2 : (some i, q) ≠ (some i, some i) := by
            intro h
            exact hq (congrArg Prod.snd h)
          have hdist3 : (q, some i) ≠ (some i, some i) := by
            intro h
            exact hq (congrArg Prod.fst h)
          have h := sum_triple_le_total
            (fun x : Option (Fin 2) × Option (Fin 2) => d x.1 x.2)
            (i := (some i, q)) (j := (q, some i)) (k := (some i, some i))
            hdist1 hdist2 hdist3
          rwa [hsum_prod] at h
        exact absurd (le_trans htriple hle_total) (by norm_num : ¬ ((3 : ℕ) ≤ 2))
    exact loop_contra_of_corner_dim_one (F := F) σ π hπσ hker hzpd i hD1 hno_two_way

/-- Every diagonal field corner vanishes in the zpd `t = 2` stratum. -/
lemma block_t2_diag_eq_zero
    {A : Type u} [Ring A] [Algebra F A] [FiniteDimensional F A]
    (σ : BlockQuot F 2 →ₐ[F] A) (π : A →ₐ[F] BlockQuot F 2)
    (hπσ : ∀ b, π (σ b) = b)
    (hker : RingHom.ker (π : A →+* BlockQuot F 2) = Ring.jacobson A)
    (hzpd : IsZPDAlgebra (K := F) (A := A))
    (hJeq : Module.finrank F (idealSubmoduleF (F := F) (Ring.jacobson A)) + (4 + 2) = 8)
    (i : Fin 2) :
    cornerDim (F := F) σ (some i) (some i) = 0 := by
  by_contra h
  exact block_t2_diag_false (F := F) σ π hπσ hker hzpd hJeq i h

/-- In the zpd `t = 2` stratum the radical squares to zero. -/
lemma block_t2_radical_sq_eq_bot
    {A : Type u} [Ring A] [Algebra F A] [FiniteDimensional F A]
    (σ : BlockQuot F 2 →ₐ[F] A) (π : A →ₐ[F] BlockQuot F 2)
    (hπσ : ∀ b, π (σ b) = b)
    (hker : RingHom.ker (π : A →+* BlockQuot F 2) = Ring.jacobson A)
    (hzpd : IsZPDAlgebra (K := F) (A := A))
    (hJeq : Module.finrank F (idealSubmoduleF (F := F) (Ring.jacobson A)) + (4 + 2) = 8) :
    (Ring.jacobson A) * (Ring.jacobson A) = ⊥ := by
  classical
  let J : Ideal A := Ring.jacobson A
  let e : Option (Fin 2) → A := blockPeirce σ
  have he_mul : ∀ p q : Option (Fin 2), e p * e q = if p = q then e p else 0 :=
    blockPeirce_mul σ
  have he_sum : ∑ p : Option (Fin 2), e p = 1 := blockPeirce_sum σ
  let d : Option (Fin 2) → Option (Fin 2) → ℕ := fun p q => cornerDim (F := F) σ p q
  have hJdim : Module.finrank F (idealSubmoduleF (F := F) J) = 2 := by
    have h := hJeq
    norm_num at h
    exact h
  have hsum_prod : ∑ x : Option (Fin 2) × Option (Fin 2), d x.1 x.2 = 2 := by
    rw [Fintype.sum_prod_type]
    change ∑ p : Option (Fin 2), ∑ q : Option (Fin 2), cornerDim (F := F) σ p q = 2
    rw [cornerDim_sum (F := F) σ, hJdim]
  have hnn0 : d none none = 0 := by
    exact corner_eq_zero_of_lower_bound_gt
      (f := fun x : Option (Fin 2) × Option (Fin 2) => d x.1 x.2)
      (n := 2) (lb := 4) hsum_prod (by norm_num) (i := (none, none))
      (fun hne => by
        have h := corner_lower_bound (F := F) (e := e) σ J (fun _ => rfl) he_mul
          (p := none) (q := none) hne
        simpa only [cornerLB] using h)
  have hdiag0 : ∀ i : Fin 2, d (some i) (some i) = 0 := fun i =>
    block_t2_diag_eq_zero (F := F) σ π hπσ hker hzpd hJeq i
  -- the support relation `d p q ≠ 0` has no composable chain landing in support
  have hsupp : ∀ p q r s : Option (Fin 2), d p q ≠ 0 → d r s ≠ 0 → q = r →
      d p s = 0 := by
    intro p q r s hpq hrs hqr
    subst hqr
    -- helper: a nonzero cross corner consumes the full two-dimensional radical
    have hcrossL : ∀ k : Fin 2, d none (some k) ≠ 0 →
        ∀ a b : Option (Fin 2), (a, b) ≠ (none, some k) → d a b = 0 := by
      intro k hnk a b hne
      have hge : 2 ≤ d none (some k) := by
        have h := corner_lower_bound (F := F) (e := e) σ J (fun _ => rfl) he_mul
          (p := none) (q := some k) hnk
        simpa only [cornerLB] using h
      have hle : d none (some k) ≤ 2 := by
        have h := sum_le_total
          (fun x : Option (Fin 2) × Option (Fin 2) => d x.1 x.2) (none, some k)
        rwa [hsum_prod] at h
      have hd2 : d none (some k) = 2 := le_antisymm hle hge
      have hsum_eq : ∑ x : Option (Fin 2) × Option (Fin 2), d x.1 x.2 =
          d none (some k) := by
        rw [hsum_prod, hd2]
      exact eq_zero_of_sum_eq_eq (fun x : Option (Fin 2) × Option (Fin 2) => d x.1 x.2)
        (i := (none, some k)) (j := (a, b)) hne hsum_eq
    cases p with
    | none =>
      cases q with
      | none => exact absurd hnn0 hpq
      | some k =>
        cases s with
        | none =>
          -- `none → some k → none`: both cross corners nonzero, killing the total
          have hge1 : 2 ≤ d none (some k) := by
            have h := corner_lower_bound (F := F) (e := e) σ J (fun _ => rfl) he_mul
              (p := none) (q := some k) hpq
            simpa only [cornerLB] using h
          have hge2 : 2 ≤ d (some k) none := by
            have h := corner_lower_bound (F := F) (e := e) σ J (fun _ => rfl) he_mul
              (p := some k) (q := none) hrs
            simpa only [cornerLB] using h
          have hne_pair : (none, some k) ≠ (some k, none) := by
            intro h
            have hf := congrArg Prod.fst h
            cases hf
          have hpair := sum_pair_le_total
            (fun x : Option (Fin 2) × Option (Fin 2) => d x.1 x.2) hne_pair
          rw [hsum_prod] at hpair
          have h4 : 4 ≤ d none (some k) + d (some k) none := Nat.add_le_add hge1 hge2
          exact absurd (le_trans h4 hpair) (by norm_num : ¬ ((4 : ℕ) ≤ 2))
        | some c =>
          -- `none → some k → some c`: either the second corner is diagonal or it is zero
          by_cases hck : c = k
          · rw [hck] at hrs
            exact absurd (hdiag0 k) hrs
          · exact hcrossL k hpq none (some c) (by
              intro h
              exact hck (Option.some.inj (congrArg Prod.snd h)))
    | some a =>
      cases q with
      | none =>
        cases s with
        | none => exact absurd hnn0 hrs
        | some c =>
          -- `some a → none → some c`: both cross corners nonzero
          have hge1 : 2 ≤ d (some a) none := by
            have h := corner_lower_bound (F := F) (e := e) σ J (fun _ => rfl) he_mul
              (p := some a) (q := none) hpq
            simpa only [cornerLB] using h
          have hge2 : 2 ≤ d none (some c) := by
            have h := corner_lower_bound (F := F) (e := e) σ J (fun _ => rfl) he_mul
              (p := none) (q := some c) hrs
            simpa only [cornerLB] using h
          have hne_pair : (some a, none) ≠ (none, some c) := by
            intro h
            have hf := congrArg Prod.fst h
            cases hf
          have hpair := sum_pair_le_total
            (fun x : Option (Fin 2) × Option (Fin 2) => d x.1 x.2) hne_pair
          rw [hsum_prod] at hpair
          have h4 : 4 ≤ d (some a) none + d none (some c) := Nat.add_le_add hge1 hge2
          exact absurd (le_trans h4 hpair) (by norm_num : ¬ ((4 : ℕ) ≤ 2))
      | some b =>
        have hab : a ≠ b := by
          intro h
          rw [h] at hpq
          exact absurd (hdiag0 b) hpq
        cases s with
        | none =>
          -- `some a → some b → none`: the cross corner gives a third positive corner
          have hge1 : 1 ≤ d (some a) (some b) := by
            have h := corner_lower_bound (F := F) (e := e) σ J (fun _ => rfl) he_mul
              (p := some a) (q := some b) hpq
            simpa only [cornerLB] using h
          have hge2 : 2 ≤ d (some b) none := by
            have h := corner_lower_bound (F := F) (e := e) σ J (fun _ => rfl) he_mul
              (p := some b) (q := none) hrs
            simpa only [cornerLB] using h
          have hne_pair : (some a, some b) ≠ (some b, none) := by
            intro h
            have hs := congrArg Prod.snd h
            cases hs
          have hpair := sum_pair_le_total
            (fun x : Option (Fin 2) × Option (Fin 2) => d x.1 x.2) hne_pair
          rw [hsum_prod] at hpair
          have h3 : 3 ≤ d (some a) (some b) + d (some b) none :=
            Nat.add_le_add hge1 hge2
          exact absurd (le_trans h3 hpair) (by norm_num : ¬ ((3 : ℕ) ≤ 2))
        | some c =>
          have hbc : b ≠ c := by
            intro h
            rw [h] at hrs
            exact absurd (hdiag0 c) hrs
          by_cases hac : a = c
          · rw [hac]
            exact hdiag0 c
          · exfalso
            have h1 : a = c := by
              fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all
            exact hac h1
  have hJ2 : J * J = ⊥ :=
    ideal_mul_eq_bot_of_peirce_support (F := F) he_mul he_sum (I := J)
      (S := fun p q => d p q ≠ 0)
      (by
        intro p q hS
        by_contra hne
        exact hS hne)
      (by
        intro p q r s hpq hrs hqr hne
        exact hne (hsupp p q r s hpq hrs hqr))
  exact hJ2

/-- In the zpd `t = 2` stratum the support of the two-dimensional radical is
one of the possible off-diagonal shapes: a single cross corner of dimension two,
a single field corner of dimension two, or two opposite field corners of
dimension one each. -/
lemma block_t2_support_cases
    {A : Type u} [Ring A] [Algebra F A] [FiniteDimensional F A]
    (σ : BlockQuot F 2 →ₐ[F] A) (π : A →ₐ[F] BlockQuot F 2)
    (hπσ : ∀ b, π (σ b) = b)
    (hker : RingHom.ker (π : A →+* BlockQuot F 2) = Ring.jacobson A)
    (hzpd : IsZPDAlgebra (K := F) (A := A))
    (hJeq : Module.finrank F (idealSubmoduleF (F := F) (Ring.jacobson A)) + (4 + 2) = 8) :
    (∃ i : Fin 2, cornerDim (F := F) σ none (some i) = 2 ∧
      ∀ p q : Option (Fin 2), (p, q) ≠ (none, some i) →
        cornerDim (F := F) σ p q = 0) ∨
    (∃ i : Fin 2, cornerDim (F := F) σ (some i) none = 2 ∧
      ∀ p q : Option (Fin 2), (p, q) ≠ (some i, none) →
        cornerDim (F := F) σ p q = 0) ∨
    (∃ i j : Fin 2, i ≠ j ∧ cornerDim (F := F) σ (some i) (some j) = 2 ∧
      ∀ p q : Option (Fin 2), (p, q) ≠ (some i, some j) →
        cornerDim (F := F) σ p q = 0) ∨
    (∃ i j : Fin 2, i ≠ j ∧ cornerDim (F := F) σ (some i) (some j) = 1 ∧
      cornerDim (F := F) σ (some j) (some i) = 1 ∧
      ∀ p q : Option (Fin 2), (p, q) ≠ (some i, some j) →
        (p, q) ≠ (some j, some i) → cornerDim (F := F) σ p q = 0) := by
  classical
  let J : Ideal A := Ring.jacobson A
  let e : Option (Fin 2) → A := blockPeirce σ
  have he_mul : ∀ p q : Option (Fin 2), e p * e q = if p = q then e p else 0 :=
    blockPeirce_mul σ
  let d : Option (Fin 2) → Option (Fin 2) → ℕ := fun p q => cornerDim (F := F) σ p q
  have hJdim : Module.finrank F (idealSubmoduleF (F := F) J) = 2 := by
    have h := hJeq
    norm_num at h
    exact h
  have hsum_prod : ∑ x : Option (Fin 2) × Option (Fin 2), d x.1 x.2 = 2 := by
    rw [Fintype.sum_prod_type]
    change ∑ p : Option (Fin 2), ∑ q : Option (Fin 2), cornerDim (F := F) σ p q = 2
    rw [cornerDim_sum (F := F) σ, hJdim]
  have hnn0 : d none none = 0 := by
    exact corner_eq_zero_of_lower_bound_gt
      (f := fun x : Option (Fin 2) × Option (Fin 2) => d x.1 x.2)
      (n := 2) (lb := 4) hsum_prod (by norm_num) (i := (none, none))
      (fun hne => by
        have h := corner_lower_bound (F := F) (e := e) σ J (fun _ => rfl) he_mul
          (p := none) (q := none) hne
        simpa only [cornerLB] using h)
  have hdiag0 : ∀ i : Fin 2, d (some i) (some i) = 0 := fun i =>
    block_t2_diag_eq_zero (F := F) σ π hπσ hker hzpd hJeq i
  have hcorner2 : ∀ p0 q0 : Option (Fin 2), 2 ≤ d p0 q0 →
      d p0 q0 = 2 ∧ ∀ p q : Option (Fin 2), (p, q) ≠ (p0, q0) → d p q = 0 := by
    intro p0 q0 hge
    have hle : d p0 q0 ≤ 2 := by
      have h := sum_le_total
        (fun x : Option (Fin 2) × Option (Fin 2) => d x.1 x.2) (p0, q0)
      rwa [hsum_prod] at h
    have hd2 : d p0 q0 = 2 := le_antisymm hle hge
    refine ⟨hd2, ?_⟩
    intro p q hne
    have hsum_eq : ∑ x : Option (Fin 2) × Option (Fin 2), d x.1 x.2 = d p0 q0 := by
      rw [hsum_prod, hd2]
    exact eq_zero_of_sum_eq_eq
      (fun x : Option (Fin 2) × Option (Fin 2) => d x.1 x.2)
      (i := (p0, q0)) (j := (p, q)) hne hsum_eq
  by_cases hL : ∃ i : Fin 2, d none (some i) ≠ 0
  · obtain ⟨i, hi⟩ := hL
    have hge : 2 ≤ d none (some i) := by
      have h := corner_lower_bound (F := F) (e := e) σ J (fun _ => rfl) he_mul
        (p := none) (q := some i) hi
      simpa only [cornerLB] using h
    obtain ⟨hd2, hzero⟩ := hcorner2 none (some i) hge
    exact Or.inl ⟨i, hd2, hzero⟩
  · by_cases hR : ∃ i : Fin 2, d (some i) none ≠ 0
    · obtain ⟨i, hi⟩ := hR
      have hge : 2 ≤ d (some i) none := by
        have h := corner_lower_bound (F := F) (e := e) σ J (fun _ => rfl) he_mul
          (p := some i) (q := none) hi
        simpa only [cornerLB] using h
      obtain ⟨hd2, hzero⟩ := hcorner2 (some i) none hge
      exact Or.inr (Or.inl ⟨i, hd2, hzero⟩)
    · have hL0 : ∀ i : Fin 2, d none (some i) = 0 := by
        intro i
        by_contra h
        exact hL ⟨i, h⟩
      have hR0 : ∀ i : Fin 2, d (some i) none = 0 := by
        intro i
        by_contra h
        exact hR ⟨i, h⟩
      have hsum_ne : (∑ x : Option (Fin 2) × Option (Fin 2), d x.1 x.2) ≠ 0 := by
        rw [hsum_prod]
        norm_num
      obtain ⟨x0, _, hx0ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum_ne
      rcases x0 with ⟨p0, q0⟩
      cases p0 with
      | none =>
        cases q0 with
        | none => exact absurd hnn0 hx0ne
        | some i => exact absurd (hL0 i) hx0ne
      | some a =>
        cases q0 with
        | none => exact absurd (hR0 a) hx0ne
        | some b =>
          by_cases hab : a = b
          · rw [hab] at hx0ne
            exact absurd (hdiag0 b) hx0ne
          · have hCne : d (some a) (some b) ≠ 0 := hx0ne
            have hCge1 : 1 ≤ d (some a) (some b) := by
              have h := corner_lower_bound (F := F) (e := e) σ J (fun _ => rfl) he_mul
                (p := some a) (q := some b) hCne
              simpa only [cornerLB] using h
            have hCle2 : d (some a) (some b) ≤ 2 := by
              have h := sum_le_total
                (fun x : Option (Fin 2) × Option (Fin 2) => d x.1 x.2) (some a, some b)
              rwa [hsum_prod] at h
            by_cases hC2 : d (some a) (some b) = 2
            · obtain ⟨hd2, hzero⟩ := hcorner2 (some a) (some b) (by rw [hC2])
              exact Or.inr (Or.inr (Or.inl ⟨a, b, hab, hd2, hzero⟩))
            · have hC1 : d (some a) (some b) = 1 := by
                have hlt : d (some a) (some b) < 2 := lt_of_le_of_ne hCle2 hC2
                have hle1 : d (some a) (some b) ≤ 1 := Nat.lt_succ_iff.mp hlt
                exact le_antisymm hle1 hCge1
              have hrem : ∑ x ∈ Finset.univ.erase (some a, some b), d x.1 x.2 = 1 := by
                have hsplit := Finset.sum_erase_add (s := Finset.univ)
                  (f := fun x : Option (Fin 2) × Option (Fin 2) => d x.1 x.2)
                  (Finset.mem_univ (some a, some b))
                rw [hsum_prod] at hsplit
                change ∑ x ∈ Finset.univ.erase (some a, some b), d x.1 x.2 +
                  d (some a) (some b) = 2 at hsplit
                rw [hC1] at hsplit
                have h' : ∑ x ∈ Finset.univ.erase (some a, some b), d x.1 x.2 + 1 = 1 + 1 := by
                  rw [hsplit]
                exact Nat.add_right_cancel h'
              have hrem_ne : (∑ x ∈ Finset.univ.erase (some a, some b), d x.1 x.2) ≠ 0 := by
                rw [hrem]
                norm_num
              obtain ⟨x1, hx1mem, hx1ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hrem_ne
              have hx1_ne_C : x1 ≠ (some a, some b) :=
                (Finset.mem_erase.mp hx1mem).1
              rcases x1 with ⟨p1, q1⟩
              have hx1_eq : (p1, q1) = (some b, some a) := by
                cases p1 with
                | none =>
                  cases q1 with
                  | none => exact absurd hnn0 hx1ne
                  | some k => exact absurd (hL0 k) hx1ne
                | some a' =>
                  cases q1 with
                  | none => exact absurd (hR0 a') hx1ne
                  | some b' =>
                    by_cases hab' : a' = b'
                    · rw [hab'] at hx1ne
                      exact absurd (hdiag0 b') hx1ne
                    · have hpair : (a', b') = (a, b) ∨ (a', b') = (b, a) := by
                        fin_cases a <;> fin_cases b <;> fin_cases a' <;>
                          fin_cases b' <;> simp_all
                      rcases hpair with hsame | hrev
                      · have hpair_eq : ((some a', some b') : Option (Fin 2) × Option (Fin 2)) =
                            (some a, some b) := by
                          rw [show a' = a from congrArg Prod.fst hsame,
                            show b' = b from congrArg Prod.snd hsame]
                        exact absurd hpair_eq hx1_ne_C
                      · rw [show a' = b from congrArg Prod.fst hrev,
                          show b' = a from congrArg Prod.snd hrev]
              have hp1 : p1 = some b := congrArg Prod.fst hx1_eq
              have hq1 : q1 = some a := congrArg Prod.snd hx1_eq
              have hrev_ne : d (some b) (some a) ≠ 0 := by
                rw [← hp1, ← hq1]
                exact hx1ne
              have hrev_le1 : d (some b) (some a) ≤ 1 := by
                have h := Finset.single_le_sum
                  (f := fun x : Option (Fin 2) × Option (Fin 2) => d x.1 x.2)
                  (fun x _ => Nat.zero_le (d x.1 x.2)) hx1mem
                rw [hrem] at h
                rw [← hp1, ← hq1]
                exact h
              have hrev_ge1 : 1 ≤ d (some b) (some a) := by
                have h := corner_lower_bound (F := F) (e := e) σ J (fun _ => rfl) he_mul
                  (p := some b) (q := some a) hrev_ne
                simpa only [cornerLB] using h
              have hrev1 : d (some b) (some a) = 1 := le_antisymm hrev_le1 hrev_ge1
              have hzero_other : ∀ p q : Option (Fin 2),
                  (p, q) ≠ (some a, some b) → (p, q) ≠ (some b, some a) →
                    cornerDim (F := F) σ p q = 0 := by
                intro p q hne1 hne2
                have hd0 : d p q = 0 := by
                  cases p with
                  | none =>
                    cases q with
                    | none => exact hnn0
                    | some k => exact hL0 k
                  | some a' =>
                    cases q with
                    | none => exact hR0 a'
                    | some b' =>
                      by_cases hab' : a' = b'
                      · rw [hab']
                        exact hdiag0 b'
                      · have hpair : (a', b') = (a, b) ∨ (a', b') = (b, a) := by
                          fin_cases a <;> fin_cases b <;> fin_cases a' <;>
                            fin_cases b' <;> simp_all
                        rcases hpair with hsame | hrev
                        · have hpair_eq : ((some a', some b') : Option (Fin 2) × Option (Fin 2)) =
                              (some a, some b) := by
                            rw [show a' = a from congrArg Prod.fst hsame,
                              show b' = b from congrArg Prod.snd hsame]
                          exact absurd hpair_eq hne1
                        · have hpair_eq : ((some a', some b') : Option (Fin 2) × Option (Fin 2)) =
                              (some b, some a) := by
                            rw [show a' = b from congrArg Prod.fst hrev,
                              show b' = a from congrArg Prod.snd hrev]
                          exact absurd hpair_eq hne2
                exact hd0
              exact Or.inr (Or.inr (Or.inr ⟨a, b, hab, hC1, hrev1, hzero_other⟩))

/-! ## `t = 1`: diagonal exclusion and cross-corner support -/

/-- In the `t = 1` stratum a nonzero diagonal corner contradicts zpd. -/
lemma block_t1_diag_false
    {A : Type u} [Ring A] [Algebra F A] [FiniteDimensional F A]
    (σ : BlockQuot F 1 →ₐ[F] A) (π : A →ₐ[F] BlockQuot F 1)
    (hπσ : ∀ b, π (σ b) = b)
    (hker : RingHom.ker (π : A →+* BlockQuot F 1) = Ring.jacobson A)
    (hzpd : IsZPDAlgebra (K := F) (A := A))
    (hJeq : Module.finrank F (idealSubmoduleF (F := F) (Ring.jacobson A)) + (4 + 1) = 8)
    (i : Fin 1)
    (hdi : cornerDim (F := F) σ (some i) (some i) ≠ 0) : False := by
  classical
  let J : Ideal A := Ring.jacobson A
  let e : Option (Fin 1) → A := blockPeirce σ
  have he_mul : ∀ p q : Option (Fin 1), e p * e q = if p = q then e p else 0 :=
    blockPeirce_mul σ
  let d : Option (Fin 1) → Option (Fin 1) → ℕ := fun p q => cornerDim (F := F) σ p q
  have hJdim : Module.finrank F (idealSubmoduleF (F := F) J) = 3 := by
    have h := hJeq
    norm_num at h
    exact h
  have hsum_prod : ∑ x : Option (Fin 1) × Option (Fin 1), d x.1 x.2 = 3 := by
    rw [Fintype.sum_prod_type]
    change ∑ p : Option (Fin 1), ∑ q : Option (Fin 1), cornerDim (F := F) σ p q = 3
    rw [cornerDim_sum (F := F) σ, hJdim]
  have hge1 : 1 ≤ d (some i) (some i) := by
    have h := corner_lower_bound (F := F) (e := e) σ J (fun _ => rfl) he_mul
      (p := some i) (q := some i) hdi
    simpa only [cornerLB] using h
  have hle3 : d (some i) (some i) ≤ 3 := by
    have h := sum_le_total (fun x : Option (Fin 1) × Option (Fin 1) => d x.1 x.2)
      (some i, some i)
    rwa [hsum_prod] at h
  -- any corner other than `(some i, some i)` has lower bound at least two
  have hother_lb : ∀ p q : Option (Fin 1), (p, q) ≠ (some i, some i) →
      d p q ≠ 0 → 2 ≤ d p q := by
    intro p q hne hpq
    have hcase : 2 ≤ cornerLB 1 p q := by
      cases p with
      | none =>
        cases q with
        | none => norm_num [cornerLB]
        | some k => norm_num [cornerLB]
      | some k =>
        cases q with
        | none => norm_num [cornerLB]
        | some l =>
          have hkl : (some k, some l) = (some i, some i) := by
            rw [show k = i from Subsingleton.elim k i,
              show l = i from Subsingleton.elim l i]
          exact absurd hkl hne
    exact le_trans hcase (corner_lower_bound (F := F) (e := e) σ J (fun _ => rfl) he_mul hpq)
  have hother_zero_of_two : d (some i) (some i) = 2 →
      ∀ p q : Option (Fin 1), (p, q) ≠ (some i, some i) → d p q = 0 := by
    intro hD2 p q hne
    by_contra hpq
    have hge2 : 2 ≤ d p q := hother_lb p q hne hpq
    have hpair := sum_pair_le_total
      (fun x : Option (Fin 1) × Option (Fin 1) => d x.1 x.2)
      (i := (p, q)) (j := (some i, some i)) hne
    rw [hsum_prod] at hpair
    have h4 : 4 ≤ d p q + d (some i) (some i) := by
      rw [hD2]
      exact Nat.add_le_add hge2 (by norm_num : (2 : ℕ) ≤ 2)
    exact absurd (le_trans h4 hpair) (by norm_num : ¬ ((4 : ℕ) ≤ 3))
  by_cases hD3 : d (some i) (some i) = 3
  · -- the whole radical lies in the diagonal corner
    have hzero_other : ∀ p q : Option (Fin 1), (p, q) ≠ (some i, some i) →
        cornerDim (F := F) σ p q = 0 := by
      intro p q hne
      by_contra hpq
      have hge2 : 2 ≤ d p q := hother_lb p q hne hpq
      have hpair := sum_pair_le_total
        (fun x : Option (Fin 1) × Option (Fin 1) => d x.1 x.2)
        (i := (p, q)) (j := (some i, some i)) hne
      rw [hsum_prod, hD3] at hpair
      exact absurd (le_trans (Nat.add_le_add hge2 (by norm_num : 3 ≤ 3)) hpair)
        (by norm_num : ¬ ((5 : ℕ) ≤ 3))
    have hdim_pos : 0 < Module.finrank F (idealSubmoduleF (F := F) (Ring.jacobson A)) := by
      rw [show Ring.jacobson A = J from rfl, hJdim]
      norm_num
    exact loop_contra_of_support_only_diag (F := F) σ π hπσ hker hzpd i hdim_pos hzero_other
  · by_cases hD2 : d (some i) (some i) = 2
    · -- total dimension would be two, not three
      have hzero_other := hother_zero_of_two hD2
      have hsum_only : ∑ x : Option (Fin 1) × Option (Fin 1), d x.1 x.2 =
          d (some i) (some i) := by
        rw [Finset.sum_eq_single (some i, some i)]
        · intro x _ hx
          exact hzero_other x.1 x.2 (fun h => hx h)
        · intro h
          exact absurd (Finset.mem_univ _) h
      rw [hsum_only, hD2] at hsum_prod
      exact absurd hsum_prod (by norm_num : ¬ ((2 : ℕ) = 3))
    · have hD1 : d (some i) (some i) = 1 := by
        have hlt3 : d (some i) (some i) < 3 := lt_of_le_of_ne hle3 hD3
        have hle2 : d (some i) (some i) ≤ 2 := Nat.lt_succ_iff.mp hlt3
        have hlt2 : d (some i) (some i) < 2 := lt_of_le_of_ne hle2 hD2
        have hle1 : d (some i) (some i) ≤ 1 := Nat.lt_succ_iff.mp hlt2
        exact le_antisymm hle1 hge1
      have hno_two_way : ∀ q : Option (Fin 1), q ≠ some i →
          cornerDim (F := F) σ (some i) q = 0 ∨
          cornerDim (F := F) σ q (some i) = 0 := by
        intro q hq
        cases q with
        | some k =>
          have hk : k = i := Subsingleton.elim k i
          exact absurd (show (some k : Option (Fin 1)) = some i by rw [hk]) hq
        | none =>
          by_cases hleft : d (some i) none = 0
          · exact Or.inl hleft
          · right
            by_contra hright
            have h1 : 2 ≤ d (some i) none := by
              have h := corner_lower_bound (F := F) (e := e) σ J (fun _ => rfl) he_mul
                (p := some i) (q := none) hleft
              simpa only [cornerLB] using h
            have h2 : 2 ≤ d none (some i) := by
              have h := corner_lower_bound (F := F) (e := e) σ J (fun _ => rfl) he_mul
                (p := none) (q := some i) hright
              simpa only [cornerLB] using h
            have hne_pair : (some i, none) ≠ (none, some i) := by
              intro h
              have hf := congrArg Prod.fst h
              cases hf
            have hpair := sum_pair_le_total
              (fun x : Option (Fin 1) × Option (Fin 1) => d x.1 x.2) hne_pair
            rw [hsum_prod] at hpair
            have h4 : 4 ≤ d (some i) none + d none (some i) := Nat.add_le_add h1 h2
            exact absurd (le_trans h4 hpair) (by norm_num : ¬ ((4 : ℕ) ≤ 3))
      exact loop_contra_of_corner_dim_one (F := F) σ π hπσ hker hzpd i hD1 hno_two_way

/-- Every diagonal field corner vanishes in the zpd `t = 1` stratum. -/
lemma block_t1_diag_eq_zero
    {A : Type u} [Ring A] [Algebra F A] [FiniteDimensional F A]
    (σ : BlockQuot F 1 →ₐ[F] A) (π : A →ₐ[F] BlockQuot F 1)
    (hπσ : ∀ b, π (σ b) = b)
    (hker : RingHom.ker (π : A →+* BlockQuot F 1) = Ring.jacobson A)
    (hzpd : IsZPDAlgebra (K := F) (A := A))
    (hJeq : Module.finrank F (idealSubmoduleF (F := F) (Ring.jacobson A)) + (4 + 1) = 8)
    (i : Fin 1) :
    cornerDim (F := F) σ (some i) (some i) = 0 := by
  by_contra h
  exact block_t1_diag_false (F := F) σ π hπσ hker hzpd hJeq i h

/-- In the zpd `t = 1` stratum the three-dimensional radical is a single
cross corner, of dimension three, and squares to zero. -/
lemma block_t1_cross_support
    {A : Type u} [Ring A] [Algebra F A] [FiniteDimensional F A]
    (σ : BlockQuot F 1 →ₐ[F] A) (π : A →ₐ[F] BlockQuot F 1)
    (hπσ : ∀ b, π (σ b) = b)
    (hker : RingHom.ker (π : A →+* BlockQuot F 1) = Ring.jacobson A)
    (hzpd : IsZPDAlgebra (K := F) (A := A))
    (hJeq : Module.finrank F (idealSubmoduleF (F := F) (Ring.jacobson A)) + (4 + 1) = 8)
    (i : Fin 1) :
    ((cornerDim (F := F) σ none (some i) = 3 ∧
        ∀ p q : Option (Fin 1), (p, q) ≠ (none, some i) →
          cornerDim (F := F) σ p q = 0) ∨
      (cornerDim (F := F) σ (some i) none = 3 ∧
        ∀ p q : Option (Fin 1), (p, q) ≠ (some i, none) →
          cornerDim (F := F) σ p q = 0)) ∧
      (Ring.jacobson A) * (Ring.jacobson A) = ⊥ := by
  classical
  let J : Ideal A := Ring.jacobson A
  let e : Option (Fin 1) → A := blockPeirce σ
  have he_mul : ∀ p q : Option (Fin 1), e p * e q = if p = q then e p else 0 :=
    blockPeirce_mul σ
  have he_sum : ∑ p : Option (Fin 1), e p = 1 := blockPeirce_sum σ
  let d : Option (Fin 1) → Option (Fin 1) → ℕ := fun p q => cornerDim (F := F) σ p q
  have hJdim : Module.finrank F (idealSubmoduleF (F := F) J) = 3 := by
    have h := hJeq
    norm_num at h
    exact h
  have hsum_prod : ∑ x : Option (Fin 1) × Option (Fin 1), d x.1 x.2 = 3 := by
    rw [Fintype.sum_prod_type]
    change ∑ p : Option (Fin 1), ∑ q : Option (Fin 1), cornerDim (F := F) σ p q = 3
    rw [cornerDim_sum (F := F) σ, hJdim]
  have hnn0 : d none none = 0 := by
    exact corner_eq_zero_of_lower_bound_gt
      (f := fun x : Option (Fin 1) × Option (Fin 1) => d x.1 x.2)
      (n := 3) (lb := 4) hsum_prod (by norm_num) (i := (none, none))
      (fun hne => by
        have h := corner_lower_bound (F := F) (e := e) σ J (fun _ => rfl) he_mul
          (p := none) (q := none) hne
        simpa only [cornerLB] using h)
  have hdiag0 : d (some i) (some i) = 0 :=
    block_t1_diag_eq_zero (F := F) σ π hπσ hker hzpd hJeq i
  -- the two cross corners cannot both be nonzero
  have hnot_both : d none (some i) ≠ 0 → d (some i) none ≠ 0 → False := by
    intro hL hR
    have h1 : 2 ≤ d none (some i) := by
      have h := corner_lower_bound (F := F) (e := e) σ J (fun _ => rfl) he_mul
        (p := none) (q := some i) hL
      simpa only [cornerLB] using h
    have h2 : 2 ≤ d (some i) none := by
      have h := corner_lower_bound (F := F) (e := e) σ J (fun _ => rfl) he_mul
        (p := some i) (q := none) hR
      simpa only [cornerLB] using h
    have hne_pair : (none, some i) ≠ (some i, none) := by
      intro h
      have hf := congrArg Prod.fst h
      cases hf
    have hpair := sum_pair_le_total
      (fun x : Option (Fin 1) × Option (Fin 1) => d x.1 x.2) hne_pair
    rw [hsum_prod] at hpair
    have h4 : 4 ≤ d none (some i) + d (some i) none := Nat.add_le_add h1 h2
    exact absurd (le_trans h4 hpair) (by norm_num : ¬ ((4 : ℕ) ≤ 3))
  have hnn_cases : d none (some i) = 0 ∨ d (some i) none = 0 := by
    by_cases hL : d none (some i) = 0
    · exact Or.inl hL
    · right
      by_contra hR
      exact hnot_both hL hR
  have hsum_only_corner : ∀ p0 q0 : Option (Fin 1),
      (∀ p q : Option (Fin 1), (p, q) ≠ (p0, q0) → d p q = 0) →
      ∑ x : Option (Fin 1) × Option (Fin 1), d x.1 x.2 = d p0 q0 := by
    intro p0 q0 hzero
    rw [Finset.sum_eq_single (p0, q0)]
    · intro x _ hx
      exact hzero x.1 x.2 (fun h => hx h)
    · intro h
      exact absurd (Finset.mem_univ _) h
  cases hnn_cases with
  | inl ha0 =>
    by_cases hb0 : d (some i) none = 0
    · -- all four corners vanish, contradicting total dimension three
      exfalso
      have hsum0 : ∑ x : Option (Fin 1) × Option (Fin 1), d x.1 x.2 = 0 := by
        apply Finset.sum_eq_zero
        intro x _
        rcases x with ⟨p, q⟩
        cases p with
        | none =>
          cases q with
          | none => exact hnn0
          | some k =>
            have hk : k = i := Subsingleton.elim k i
            rw [hk]
            exact ha0
        | some j =>
          have hj : j = i := Subsingleton.elim j i
          cases q with
          | none =>
            rw [hj]
            exact hb0
          | some k =>
            have hk : k = i := Subsingleton.elim k i
            rw [hj, hk]
            exact hdiag0
      rw [hsum_prod] at hsum0
      exact absurd hsum0 (by norm_num : ¬ ((3 : ℕ) = 0))
    · -- support is the single corner `(some i, none)`
      have hzero_other : ∀ p q : Option (Fin 1), (p, q) ≠ (some i, none) →
          cornerDim (F := F) σ p q = 0 := by
        intro p q hne
        cases p with
        | none =>
          cases q with
          | none => exact hnn0
          | some k =>
            have hk : k = i := Subsingleton.elim k i
            rw [hk]
            exact ha0
        | some j =>
          have hj : j = i := Subsingleton.elim j i
          cases q with
          | none =>
            exfalso
            apply hne
            rw [hj]
          | some k =>
            have hk : k = i := Subsingleton.elim k i
            rw [hj, hk]
            exact hdiag0
      have hb3 : d (some i) none = 3 := by
        have h := hsum_only_corner (some i) none hzero_other
        rw [← h]
        exact hsum_prod
      have hJ2 : J * J = ⊥ := by
        refine ideal_mul_eq_bot_of_peirce_support (F := F) he_mul he_sum (I := J)
          (S := fun p q => p = some i ∧ q = none) ?_ ?_
        · intro p q hS
          apply hzero_other p q
          intro h
          exact hS ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
        · intro p q r s hpq hrs hqr _
          rcases hpq with ⟨hp, hq⟩
          rcases hrs with ⟨hr, hs⟩
          have h : (none : Option (Fin 1)) = some i := by
            calc none = q := hq.symm
              _ = r := hqr
              _ = some i := hr
          cases h
      exact ⟨Or.inr ⟨hb3, hzero_other⟩, hJ2⟩
  | inr hb0 =>
    -- support is the single corner `(none, some i)`
    have hzero_other : ∀ p q : Option (Fin 1), (p, q) ≠ (none, some i) →
        cornerDim (F := F) σ p q = 0 := by
      intro p q hne
      cases p with
      | none =>
        cases q with
        | none => exact hnn0
        | some k =>
          have hk : k = i := Subsingleton.elim k i
          exfalso
          apply hne
          rw [hk]
      | some j =>
        have hj : j = i := Subsingleton.elim j i
        cases q with
        | none =>
          rw [hj]
          exact hb0
        | some k =>
          have hk : k = i := Subsingleton.elim k i
          rw [hj, hk]
          exact hdiag0
    have ha3 : d none (some i) = 3 := by
      have h := hsum_only_corner none (some i) hzero_other
      rw [← h]
      exact hsum_prod
    have hJ2 : J * J = ⊥ := by
      refine ideal_mul_eq_bot_of_peirce_support (F := F) he_mul he_sum (I := J)
        (S := fun p q => p = none ∧ q = some i) ?_ ?_
      · intro p q hS
        apply hzero_other p q
        intro h
        exact hS ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
      · intro p q r s hpq hrs hqr _
        rcases hpq with ⟨hp, hq⟩
        rcases hrs with ⟨hr, hs⟩
        have h2 : (some i : Option (Fin 1)) = none := by
          calc some i = q := hq.symm
            _ = r := hqr
            _ = none := hr
        cases h2
    exact ⟨Or.inl ⟨ha3, hzero_other⟩, hJ2⟩

/-- In the zpd `t = 1` stratum both cross-corner dimensions are different from
three (plug in the matrix-unit evenness lemmas
`finrank_peirceSub_none_some_ne_three` / `finrank_peirceSub_some_none_ne_three`). -/
lemma block_t1_false_of_cross_ne_three
    {A : Type u} [Ring A] [Algebra F A] [FiniteDimensional F A]
    (σ : BlockQuot F 1 →ₐ[F] A) (π : A →ₐ[F] BlockQuot F 1)
    (hπσ : ∀ b, π (σ b) = b)
    (hker : RingHom.ker (π : A →+* BlockQuot F 1) = Ring.jacobson A)
    (hzpd : IsZPDAlgebra (K := F) (A := A))
    (hJeq : Module.finrank F (idealSubmoduleF (F := F) (Ring.jacobson A)) + (4 + 1) = 8)
    (i : Fin 1)
    (hL : cornerDim (F := F) σ none (some i) ≠ 3)
    (hR : cornerDim (F := F) σ (some i) none ≠ 3) :
    False := by
  have hmain := block_t1_cross_support (F := F) σ π hπσ hker hzpd hJeq i
  rcases hmain.1 with ⟨h3, _⟩ | ⟨h3, _⟩
  · exact hL h3
  · exact hR h3

end

end Dim8LoopSupport
end Zpd
