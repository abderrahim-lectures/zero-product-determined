import Research.Zpd.Dim8BlocksHigh

/-!
# The `t = 1` block stratum from zpd alone

This candidate isolates the part of `Dim8BlocksHigh.block_t1_false` that does
not need the additional hypothesis `¬ IsTwoSidedZPDAlgebra`.  The only external
input is evenness of the two mixed `M₂`-field Peirce corners.  Such evenness is
the matrix-unit transport fact proved separately; keeping it as a hypothesis
makes this support argument independent of that construction.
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
namespace Dim8BlocksT1

noncomputable section

variable {F : Type u} [Field F]

/-- If the two mixed corners are even and their sum with the field diagonal
is three, the field diagonal cannot vanish.  The proof is reduction modulo two. -/
lemma t1_diagonal_ne_zero_of_cross_even {a b d : ℕ}
    (hsum : a + b + d = 3) (ha : Even a) (hb : Even b) : d ≠ 0 := by
  intro hd
  subst d
  simp only [add_zero] at hsum
  have hmod := congrArg (fun n : ℕ => n % 2) hsum
  rw [Nat.add_mod, Nat.even_iff.mp ha, Nat.even_iff.mp hb] at hmod
  norm_num at hmod

/-- If every Peirce corner except one diagonal corner vanishes, every element
of the ideal is fixed by the corresponding two-sided idempotent sandwich. -/
lemma eq_sandwich_of_peirce_support_single
    {A : Type u} [Ring A] [Algebra F A] [FiniteDimensional F A]
    {κ : Type*} [Fintype κ] [DecidableEq κ]
    {e : κ → A} {J : Ideal A} [J.IsTwoSided]
    (he_mul : ∀ p q : κ, e p * e q = if p = q then e p else 0)
    (he_sum : ∑ p : κ, e p = 1) (p : κ)
    (hzero : ∀ a b : κ, (a, b) ≠ (p, p) →
      Module.finrank F (peirceSub (F := F) e J a b) = 0)
    (x : idealSubmoduleF (F := F) J) :
    e p * (x : A) * e p = (x : A) := by
  classical
  let S : κ → κ → Prop := fun a b => a = p ∧ b = p
  have hzeroS : ∀ a b : κ, ¬ S a b →
      Module.finrank F (peirceSub (F := F) e J a b) = 0 := by
    intro a b hab
    apply hzero a b
    intro hpair
    apply hab
    exact ⟨congrArg Prod.fst hpair, congrArg Prod.snd hpair⟩
  have hsplit := eq_sum_surviving_peirceComponents (F := F) (e := e)
    he_mul he_sum S hzeroS x
  have hsum_eval :
      (∑ a : κ, ∑ b : κ,
        if S a b then
          ((peirceComponent (F := F) e J he_mul a b x :
            peirceSub (F := F) e J a b) : A)
        else 0) =
      ((peirceComponent (F := F) e J he_mul p p x :
        peirceSub (F := F) e J p p) : A) := by
    rw [Finset.sum_eq_single p]
    · rw [Finset.sum_eq_single p]
      · rw [if_pos ⟨rfl, rfl⟩]
      · intro q _ hq
        rw [if_neg]
        intro hpair
        exact hq hpair.2
      · intro hi
        exact absurd (Finset.mem_univ _) hi
    · intro a _ ha
      apply Finset.sum_eq_zero
      intro b _
      rw [if_neg]
      intro hpair
      exact ha hpair.1
    · intro hi
      exact absurd (Finset.mem_univ _) hi
  rw [hsum_eval] at hsplit
  change (x : A) = e p * (x : A) * e p at hsplit
  exact hsplit.symm

/-- A one-dimensional field diagonal corner survives modulo `J²` when all
products looping through that corner vanish.  This is the common final step of
the mixed-corner cases in the `t = 1` argument. -/
lemma fieldBlock_loop_contra_of_corner_finrank_one
    {A : Type u} [Ring A] [Algebra F A] [FiniteDimensional F A] {t : ℕ}
    (σ : BlockQuot F t →ₐ[F] A) (π : A →ₐ[F] BlockQuot F t)
    (hπσ : ∀ b, π (σ b) = b)
    (hker : RingHom.ker (π : A →+* BlockQuot F t) = Ring.jacobson A)
    (hzpd : IsZPDAlgebra (K := F) (A := A)) (i : Fin t)
    (e : Option (Fin t) → A)
    (he_eq : ∀ o : Option (Fin t), e o = σ (blockComp (F := F) t o))
    (he_mul : ∀ p q : Option (Fin t), e p * e q = if p = q then e p else 0)
    (he_sum : ∑ p : Option (Fin t), e p = 1)
    (hdim : Module.finrank F (peirceSub (F := F) e (Ring.jacobson A)
      (some i) (some i)) = 1)
    (hchain : ∀ q : Option (Fin t), ∀ z w : A,
      z ∈ peirceSub (F := F) e (Ring.jacobson A) (some i) q →
      w ∈ peirceSub (F := F) e (Ring.jacobson A) q (some i) → z * w = 0) :
    False := by
  classical
  let J : Ideal A := Ring.jacobson A
  change Module.finrank F (peirceSub (F := F) e J (some i) (some i)) = 1 at hdim
  change ∀ q : Option (Fin t), ∀ z w : A,
    z ∈ peirceSub (F := F) e J (some i) q →
    w ∈ peirceSub (F := F) e J q (some i) → z * w = 0 at hchain
  have hproj_zero : ∀ x y : idealSubmoduleF (F := F) J,
      e (some i) * ((x : A) * (y : A)) * e (some i) = 0 :=
    fun x y => peirce_projection_mul_eq_zero (F := F) he_mul he_sum (some i)
      hchain x y
  have hJ2_proj : ∀ z ∈ J * J, e (some i) * z * e (some i) = 0 := by
    intro z hz
    refine Submodule.mul_induction_on hz ?_ ?_
    · intro a ha b hb
      exact hproj_zero ⟨a, ha⟩ ⟨b, hb⟩
    · intro a b ha hb
      calc
        e (some i) * (a + b) * e (some i) =
            e (some i) * a * e (some i) + e (some i) * b * e (some i) := by
              rw [mul_add, add_mul]
        _ = 0 := by rw [ha, hb, add_zero]
  obtain ⟨z, hzW, hz0⟩ := exists_nonzero_in_corner (F := F) (e := e) (J := J)
    (p := some i) (q := some i) (by rw [hdim]; norm_num)
  have hz2 : z ∉ J ^ 2 := by
    rw [ideal_sq_eq_mul]
    intro hzmem
    have h0 := hJ2_proj z hzmem
    rw [hzW.2] at h0
    exact hz0 h0
  have hzdiag : σ (blockComp (F := F) t (some i)) * z *
      σ (blockComp (F := F) t (some i)) = z := by
    simpa only [he_eq] using hzW.2
  exact fieldBlock_loop_contra (F := F) σ π hπσ hker hzpd i hzW.1 hzdiag hz2

/-- If the whole radical is contained in one field diagonal corner, nilpotence
gives an element outside `J²`, and the loop lemma applies. -/
lemma fieldBlock_loop_contra_of_diagonal_ideal
    {A : Type u} [Ring A] [Algebra F A] [FiniteDimensional F A] {t : ℕ}
    (σ : BlockQuot F t →ₐ[F] A) (π : A →ₐ[F] BlockQuot F t)
    (hπσ : ∀ b, π (σ b) = b)
    (hker : RingHom.ker (π : A →+* BlockQuot F t) = Ring.jacobson A)
    (hzpd : IsZPDAlgebra (K := F) (A := A)) (i : Fin t)
    (e : Option (Fin t) → A)
    (he_eq : ∀ o : Option (Fin t), e o = σ (blockComp (F := F) t o))
    (hcorner : ∀ x ∈ Ring.jacobson A,
      e (some i) * x * e (some i) = x)
    (hpos : 0 < Module.finrank F
      (idealSubmoduleF (F := F) (Ring.jacobson A))) : False := by
  classical
  let J : Ideal A := Ring.jacobson A
  change ∀ x ∈ J, e (some i) * x * e (some i) = x at hcorner
  change 0 < Module.finrank F (idealSubmoduleF (F := F) J) at hpos
  have hJnil : IsNilpotent J :=
    (ZpdPaper.thm_radical_nilpotent (F := F) (A := A)).1
  have hJ2ne : J ^ 2 ≠ J :=
    ideal_pow_two_ne_self_of_finrank_pos (F := F) J hJnil hpos
  have hex_z : ∃ z : A, z ∈ J ∧ z ∉ J ^ 2 := by
    by_contra hno
    push Not at hno
    apply hJ2ne
    apply le_antisymm
    · rw [ideal_sq_eq_mul, Ideal.mul_le]
      intro a ha b hb
      exact J.mul_mem_left a hb
    · intro x hx
      exact hno x hx
  rcases hex_z with ⟨z, hzJ, hz2⟩
  have hzdiag : σ (blockComp (F := F) t (some i)) * z *
      σ (blockComp (F := F) t (some i)) = z := by
    simpa only [he_eq] using hcorner z hzJ
  exact fieldBlock_loop_contra (F := F) σ π hπσ hker hzpd i hzJ hzdiag hz2

/-- The `t = 1`, `dim J = 3` stratum is impossible for a zpd algebra, assuming
only the two mixed-corner evenness facts.  No non-2-zpd hypothesis is used. -/
lemma block_t1_zpd_false_of_cross_even
    {A : Type u} [Ring A] [Algebra F A] [FiniteDimensional F A]
    (σ : BlockQuot F 1 →ₐ[F] A) (π : A →ₐ[F] BlockQuot F 1)
    (hπσ : ∀ b, π (σ b) = b)
    (hker : RingHom.ker (π : A →+* BlockQuot F 1) = Ring.jacobson A)
    (hzpd : IsZPDAlgebra (K := F) (A := A))
    (hJeq : Module.finrank F (idealSubmoduleF (F := F) (Ring.jacobson A)) +
      (4 + 1) = 8)
    (hcross_left_even : Even (Module.finrank F (peirceSub (F := F)
      (fun o : Option (Fin 1) => σ (blockComp (F := F) 1 o))
      (Ring.jacobson A) none (some 0))))
    (hcross_right_even : Even (Module.finrank F (peirceSub (F := F)
      (fun o : Option (Fin 1) => σ (blockComp (F := F) 1 o))
      (Ring.jacobson A) (some 0) none))) : False := by
  classical
  let J : Ideal A := Ring.jacobson A
  let e : Option (Fin 1) → A := fun o => σ (blockComp (F := F) 1 o)
  let ow : Option (Fin 1) := some 0
  let d : Option (Fin 1) → Option (Fin 1) → ℕ := fun p q =>
    Module.finrank F (peirceSub (F := F) e J p q)
  have he_eq : ∀ o : Option (Fin 1), e o = σ (blockComp (F := F) 1 o) :=
    fun _ => rfl
  have he_mul : ∀ p q : Option (Fin 1),
      e p * e q = if p = q then e p else 0 := by
    intro p q
    dsimp only [e]
    rw [← map_mul, blockComp_mul]
    split_ifs with h
    · rfl
    · exact map_zero σ
  have he_sum : ∑ p : Option (Fin 1), e p = 1 := by
    dsimp only [e]
    rw [← map_sum, blockComp_sum, map_one]
  have hJnil : IsNilpotent J :=
    (ZpdPaper.thm_radical_nilpotent (F := F) (A := A)).1
  have hsum_total :
      ∑ p : Option (Fin 1), ∑ q : Option (Fin 1), d p q =
        Module.finrank F (idealSubmoduleF (F := F) J) := by
    exact (finrank_ideal_eq_sum_peirce (F := F) e J he_mul he_sum).symm
  norm_num at hJeq
  have hsum_prod :
      ∑ x : Option (Fin 1) × Option (Fin 1), d x.1 x.2 = 3 := by
    rw [Fintype.sum_prod_type, hsum_total, hJeq]
  let f1 : Option (Fin 1) × Option (Fin 1) → ℕ := fun x => d x.1 x.2
  have hnn0 : d none none = 0 := by
    exact corner_eq_zero_of_lower_bound_gt (n := 3) (lb := 4) (f := f1)
      hsum_prod (by norm_num) (i := (none, none))
      (fun hne => by
        have h := corner_lower_bound (F := F) (e := e) σ J he_eq he_mul
          (p := none) (q := none) hne
        simpa only [cornerLB] using h)
  have habd : d none (some 0) + d (some 0) none + d (some 0) (some 0) = 3 := by
    have h := hsum_prod
    norm_num [Fintype.sum_prod_type] at h ⊢
    rw [hnn0] at h
    norm_num at h ⊢
    simpa only [Nat.add_assoc] using h
  change Even (d none (some 0)) at hcross_left_even
  change Even (d (some 0) none) at hcross_right_even
  have hDne : d ow ow ≠ 0 := by
    change d (some 0) (some 0) ≠ 0
    exact t1_diagonal_ne_zero_of_cross_even habd
      hcross_left_even hcross_right_even
  have hDge1 : 1 ≤ d ow ow := by
    have h := corner_lower_bound (F := F) (e := e) σ J he_eq he_mul
      (p := ow) (q := ow) hDne
    simpa only [cornerLB] using h
  have hnotboth : ¬ (d none ow ≠ 0 ∧ d ow none ≠ 0) := by
    intro hAB
    have hA2 : 2 ≤ d none ow := by
      have h := corner_lower_bound (F := F) (e := e) σ J he_eq he_mul
        (p := none) (q := ow) hAB.1
      simpa only [cornerLB] using h
    have hB2 : 2 ≤ d ow none := by
      have h := corner_lower_bound (F := F) (e := e) σ J he_eq he_mul
        (p := ow) (q := none) hAB.2
      simpa only [cornerLB] using h
    have hpair := sum_pair_le_total f1 (i := (none, ow)) (j := (ow, none))
      (by
        intro h
        have h1 : (none : Option (Fin 1)) = ow := congrArg Prod.fst h
        simp only [ow] at h1
        cases h1)
    rw [hsum_prod] at hpair
    have h4 : 4 ≤ d none ow + d ow none := Nat.add_le_add hA2 hB2
    have h43 : 4 ≤ 3 := le_trans h4 hpair
    norm_num at h43
  by_cases hcross : d none ow ≠ 0 ∨ d ow none ≠ 0
  · rcases hcross with hA | hB
    · have hB0 : d ow none = 0 := by
        by_contra hBne
        exact hnotboth ⟨hA, hBne⟩
      have hA2 : 2 ≤ d none ow := by
        have h := corner_lower_bound (F := F) (e := e) σ J he_eq he_mul
          (p := none) (q := ow) hA
        simpa only [cornerLB] using h
      have hDle1 : d ow ow ≤ 1 := by
        by_contra hnot
        have hDge2 : 2 ≤ d ow ow := Nat.succ_le_of_lt (Nat.lt_of_not_le hnot)
        have hpair := sum_pair_le_total f1 (i := (none, ow)) (j := (ow, ow))
          (by
            intro h
            have h1 : (none : Option (Fin 1)) = ow := congrArg Prod.fst h
            simp only [ow] at h1
            cases h1)
        rw [hsum_prod] at hpair
        have h4 : 4 ≤ d none ow + d ow ow := Nat.add_le_add hA2 hDge2
        have h43 : 4 ≤ 3 := le_trans h4 hpair
        norm_num at h43
      have hD1 : d ow ow = 1 := le_antisymm hDle1 hDge1
      have hchain : ∀ q : Option (Fin 1), ∀ z w : A,
          z ∈ peirceSub (F := F) e J ow q →
          w ∈ peirceSub (F := F) e J q ow → z * w = 0 := by
        intro q z w hz hw
        cases q with
        | some j =>
          fin_cases j
          exact corner_mul_eq_zero_of_finrank_one (F := F) he_mul hJnil hD1 hz hw
        | none =>
          by_cases hz0 : z = 0
          · rw [hz0, zero_mul]
          · exfalso
            have hdz : d ow none ≠ 0 := by
              intro hzero
              exact hz0 (eq_zero_of_mem_peirceSub_of_finrank_zero (F := F)
                he_mul hzero hz)
            exact hdz hB0
      apply fieldBlock_loop_contra_of_corner_finrank_one (F := F)
        σ π hπσ hker hzpd 0 e he_eq he_mul he_sum ?_ hchain
      change d ow ow = 1
      exact hD1
    · have hA0 : d none ow = 0 := by
        by_contra hAne
        exact hnotboth ⟨hAne, hB⟩
      have hB2 : 2 ≤ d ow none := by
        have h := corner_lower_bound (F := F) (e := e) σ J he_eq he_mul
          (p := ow) (q := none) hB
        simpa only [cornerLB] using h
      have hDle1 : d ow ow ≤ 1 := by
        by_contra hnot
        have hDge2 : 2 ≤ d ow ow := Nat.succ_le_of_lt (Nat.lt_of_not_le hnot)
        have hpair := sum_pair_le_total f1 (i := (ow, none)) (j := (ow, ow))
          (by
            intro h
            have h1 : (none : Option (Fin 1)) = ow := congrArg Prod.snd h
            simp only [ow] at h1
            cases h1)
        rw [hsum_prod] at hpair
        have h4 : 4 ≤ d ow none + d ow ow := Nat.add_le_add hB2 hDge2
        have h43 : 4 ≤ 3 := le_trans h4 hpair
        norm_num at h43
      have hD1 : d ow ow = 1 := le_antisymm hDle1 hDge1
      have hchain : ∀ q : Option (Fin 1), ∀ z w : A,
          z ∈ peirceSub (F := F) e J ow q →
          w ∈ peirceSub (F := F) e J q ow → z * w = 0 := by
        intro q z w hz hw
        cases q with
        | some j =>
          fin_cases j
          exact corner_mul_eq_zero_of_finrank_one (F := F) he_mul hJnil hD1 hz hw
        | none =>
          by_cases hw0 : w = 0
          · rw [hw0, mul_zero]
          · exfalso
            have hdw : d none ow ≠ 0 := by
              intro hzero
              exact hw0 (eq_zero_of_mem_peirceSub_of_finrank_zero (F := F)
                he_mul hzero hw)
            exact hdw hA0
      apply fieldBlock_loop_contra_of_corner_finrank_one (F := F)
        σ π hπσ hker hzpd 0 e he_eq he_mul he_sum ?_ hchain
      change d ow ow = 1
      exact hD1
  · push Not at hcross
    have hA0 : d none ow = 0 := hcross.1
    have hB0 : d ow none = 0 := hcross.2
    have hzero_other : ∀ p q : Option (Fin 1), (p, q) ≠ (ow, ow) → d p q = 0 := by
      intro p q hpq
      by_contra hne
      apply hpq
      cases p with
      | none =>
        cases q with
        | none => exact absurd hnn0 hne
        | some j =>
          fin_cases j
          exact absurd hA0 hne
      | some i =>
        fin_cases i
        cases q with
        | none => exact absurd hB0 hne
        | some j =>
          fin_cases j
          rfl
    have hJcorner : ∀ x ∈ J, e ow * x * e ow = x := by
      intro x hx
      let xJ : idealSubmoduleF (F := F) J := ⟨x, hx⟩
      exact eq_sandwich_of_peirce_support_single (F := F) (e := e)
        he_mul he_sum ow hzero_other xJ
    have hpos : 0 < Module.finrank F (idealSubmoduleF (F := F) J) := by
      rw [hJeq]
      norm_num
    apply fieldBlock_loop_contra_of_diagonal_ideal (F := F)
      σ π hπσ hker hzpd 0 e he_eq ?_ hpos
    simpa only [ow] using hJcorner

end

end Dim8BlocksT1
end Zpd
