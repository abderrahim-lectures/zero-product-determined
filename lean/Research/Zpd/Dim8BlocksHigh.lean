import Research.Zpd.Dim8FactorReduction
import Research.Zpd.Dim8Mixed
import Research.Zpd.Dim8Loop
import Research.Zpd.Dim8SplitLift
import Research.Zpd.Dim8CensusExistence
import Research.Zpd.Dim8WedderburnMalcev
import Research.Zpd.Dim8Transport
import Research.Zpd.Dim8BlocksForward
import Research.Zpd.Dim8BlocksMain

open scoped TensorProduct
open LinearMap

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option maxHeartbeats 800000

universe u v

namespace Zpd
open Dim8BlocksFwd
open Dim8BlocksMain
namespace Dim8BlocksHigh

noncomputable section

variable {F : Type u} [Field F]

/-! ## A nonzero `M₂`-block corner has dimension at least four -/

lemma corner_none_none_dim_ge_four
    {A : Type u} [Ring A] [Algebra F A] [FiniteDimensional F A] {t : ℕ}
    (σ : BlockQuot F t →ₐ[F] A) (I : Ideal A) [I.IsTwoSided]
    (e : Option (Fin t) → A)
    (he_eq : ∀ o : Option (Fin t), e o = σ (blockComp (F := F) t o))
    (he_mul : ∀ p q : Option (Fin t), e p * e q = if p = q then e p else 0)
    {z : A} (hzW : z ∈ peirceSub (F := F) e I none none) (hz0 : z ≠ 0) :
    4 ≤ Module.finrank F (peirceSub (F := F) e I none none) := by
  classical
  let M : Mat2Units A := liftedM2 σ
  let E : Fin 2 → Fin 2 → A := fun i j => liftE σ i j
  have hE00 : E 0 0 = M.P := rfl
  have hE11 : E 1 1 = M.Q := rfl
  have he_none : e none = M.e0 := by
    rw [he_eq none]
    rfl
  have hsum_e : E 0 0 + E 1 1 = e none := by
    change M.P + M.Q = e none
    exact M.sum_PQ.trans he_none.symm
  have hE_mul : ∀ i j k l : Fin 2,
      E i j * E k l = if j = k then E i l else 0 :=
    fun i j k l => liftE_mul σ i j k l
  have hE_e0_left : ∀ i j : Fin 2, e none * E i j = E i j := by
    intro i j
    rw [← hsum_e, add_mul, hE_mul, hE_mul]
    fin_cases i <;> norm_num [ite_true, ite_false]
  have hE_e0_right : ∀ i j : Fin 2, E i j * e none = E i j := by
    intro i j
    rw [← hsum_e, mul_add, hE_mul, hE_mul]
    fin_cases j <;> norm_num [ite_true, ite_false]
  have hz_left : e none * z = z :=
    peirce_left_of_mem (F := F) (e := e) he_mul hzW
  have hz_right : z * e none = z :=
    peirce_right_of_mem (F := F) (e := e) he_mul hzW
  let w : Fin 2 → Fin 2 → A := fun a b => E a a * z * E b b
  have hzsplit : ∑ a : Fin 2, ∑ b : Fin 2, w a b = z := by
    rw [Fin.sum_univ_two]
    simp only [Fin.sum_univ_two]
    dsimp only [w]
    calc E 0 0 * z * E 0 0 + E 0 0 * z * E 1 1 +
          (E 1 1 * z * E 0 0 + E 1 1 * z * E 1 1)
        = (E 0 0 + E 1 1) * z * (E 0 0 + E 1 1) := by noncomm_ring
      _ = e none * z * e none := by rw [hsum_e]
      _ = z := by rw [hz_left, hz_right]
  have hex_w : ∃ a b : Fin 2, w a b ≠ 0 := by
    by_contra h
    push Not at h
    have hzero : (∑ a : Fin 2, ∑ b : Fin 2, w a b) = 0 := by
      apply Finset.sum_eq_zero; intro a _
      apply Finset.sum_eq_zero; intro b _
      exact h a b
    exact hz0 (hzsplit.symm.trans hzero)
  obtain ⟨a, b, hw_ne⟩ := hex_w
  have hwI : w a b ∈ I := by
    dsimp only [w]
    exact I.mul_mem_right (E b b) (I.mul_mem_left (E a a) hzW.1)
  let y : Fin 2 × Fin 2 → A := fun p => E p.1 a * w a b * E b p.2
  have hyI : ∀ p, y p ∈ I := by
    intro p
    exact I.mul_mem_right (E b p.2) (I.mul_mem_left (E p.1 a) hwI)
  have hyW : ∀ p, y p ∈ peirceSub (F := F) e I none none := by
    intro p
    refine ⟨hyI p, ?_⟩
    dsimp only [y]
    calc e none * (E p.1 a * w a b * E b p.2) * e none
        = (e none * E p.1 a) * w a b * (E b p.2 * e none) := by noncomm_ring
      _ = E p.1 a * w a b * E b p.2 := by
          rw [hE_e0_left p.1 a, hE_e0_right b p.2]
  have hy_ne : ∀ p, y p ≠ 0 := by
    intro p hpzero
    have hrev : E a p.1 * y p * E p.2 b = w a b := by
      dsimp only [y]
      calc E a p.1 * (E p.1 a * w a b * E b p.2) * E p.2 b
          = (E a p.1 * E p.1 a) * w a b * (E b p.2 * E p.2 b) := by
              noncomm_ring
        _ = E a a * w a b * E b b := by
              rw [hE_mul, hE_mul]
              simp only [if_true]
        _ = w a b := by
              dsimp only [w]
              have hEaa : E a a * E a a = E a a := by
                rw [hE_mul]
                simp only [if_true]
              have hEbb : E b b * E b b = E b b := by
                rw [hE_mul]
                simp only [if_true]
              calc E a a * (E a a * z * E b b) * E b b
                  = (E a a * E a a) * z * (E b b * E b b) := by noncomm_ring
                _ = E a a * z * E b b := by rw [hEaa, hEbb]
    have h0 : E a p.1 * y p * E p.2 b = 0 := by rw [hpzero, mul_zero, zero_mul]
    exact hw_ne (hrev.symm.trans h0)
  have hy_prim : ∀ p : Fin 2 × Fin 2,
      E p.1 p.1 * y p * E p.2 p.2 = y p := by
    intro p
    dsimp only [y]
    calc E p.1 p.1 * (E p.1 a * w a b * E b p.2) * E p.2 p.2
        = (E p.1 p.1 * E p.1 a) * w a b * (E b p.2 * E p.2 p.2) := by
            noncomm_ring
      _ = E p.1 a * w a b * E b p.2 := by
            rw [hE_mul, hE_mul]
            simp only [if_true]
  have hproj : ∀ (i j : Fin 2) (p : Fin 2 × Fin 2),
      E i i * y p * E j j = if p = (i, j) then y (i, j) else 0 := by
    intro i j p
    by_cases hpi : p.1 = i
    · by_cases hpj : p.2 = j
      · have hp_eq : p = (i, j) := Prod.ext hpi hpj
        rw [if_pos hp_eq, hp_eq]
        exact hy_prim (i, j)
      · have hp_ne : p ≠ (i, j) := by
          intro hp; exact hpj (congrArg Prod.snd hp)
        rw [if_neg hp_ne]
        rw [← hy_prim p]
        calc E i i * (E p.1 p.1 * y p * E p.2 p.2) * E j j
            = (E i i * E p.1 p.1) * y p * (E p.2 p.2 * E j j) := by
                noncomm_ring
          _ = 0 := by
                have h2 : E p.2 p.2 * E j j = 0 := by
                  rw [hE_mul]
                  exact if_neg hpj
                simp only [h2, mul_zero]
    · have hp_ne : p ≠ (i, j) := by
          intro hp; exact hpi (congrArg Prod.fst hp)
      rw [if_neg hp_ne]
      rw [← hy_prim p]
      calc E i i * (E p.1 p.1 * y p * E p.2 p.2) * E j j
          = (E i i * E p.1 p.1) * y p * (E p.2 p.2 * E j j) := by
              noncomm_ring
        _ = 0 := by
              have h1 : E i i * E p.1 p.1 = 0 := by
                rw [hE_mul]
                exact if_neg (fun h => hpi h.symm)
              simp only [h1, zero_mul]
  let Y : Fin 2 × Fin 2 → peirceSub (F := F) e I none none :=
    fun p => ⟨y p, hyW p⟩
  have hli : LinearIndependent F Y := by
    rw [Fintype.linearIndependent_iff]
    intro c hc p
    rcases p with ⟨i, j⟩
    have hsumW : ∑ p : Fin 2 × Fin 2, c p • Y p = 0 := hc
    have hsumA : ∑ p : Fin 2 × Fin 2, c p • y p = 0 := by
      have h := congrArg Subtype.val hsumW
      simpa only [Y, Submodule.coe_sum, Submodule.coe_smul_of_tower,
        Submodule.coe_zero] using h
    let projL : A →ₗ[F] A :=
      (LinearMap.mulRight F (E j j)).comp (LinearMap.mulLeft F (E i i))
    have hproj_apply : ∀ u : A, projL u = E i i * u * E j j := fun u => rfl
    have hp := congrArg projL hsumA
    have hmap : projL (∑ p : Fin 2 × Fin 2, c p • y p) =
        ∑ p : Fin 2 × Fin 2, c p • projL (y p) := by
      rw [map_sum]
      refine Finset.sum_congr rfl (fun p _ => ?_)
      rw [map_smul]
    rw [map_zero] at hp
    rw [hmap] at hp
    have hterm : (∑ p : Fin 2 × Fin 2, c p • projL (y p)) =
        c (i, j) • y (i, j) := by
      calc (∑ p : Fin 2 × Fin 2, c p • projL (y p))
          = ∑ p : Fin 2 × Fin 2, c p •
              (if p = (i, j) then y (i, j) else 0) := by
              refine Finset.sum_congr rfl (fun p _ => ?_)
              rw [hproj_apply, hproj i j p]
        _ = c (i, j) • y (i, j) := by
              rw [Finset.sum_eq_single (i, j)]
              · rw [if_pos rfl]
              · intro p _ hpne
                rw [if_neg hpne, smul_zero]
              · intro hij
                exact absurd (Finset.mem_univ (i, j)) hij
    rw [hterm] at hp
    rcases smul_eq_zero.mp hp with hcij | hyzero
    · exact hcij
    · exact absurd hyzero (hy_ne (i, j))
  have hle := hli.fintype_card_le_finrank (R := F)
    (M := peirceSub (F := F) e I none none)
  have hcard : Fintype.card (Fin 2 × Fin 2) = 4 := by
    rw [Fintype.card_prod, Fintype.card_fin]
  rwa [hcard] at hle

lemma fieldBlock_loop_contra
    {A : Type u} [Ring A] [Algebra F A] [FiniteDimensional F A] {t : ℕ}
    (σ : BlockQuot F t →ₐ[F] A) (π : A →ₐ[F] BlockQuot F t)
    (hπσ : ∀ b, π (σ b) = b)
    (hker : RingHom.ker (π : A →+* BlockQuot F t) = Ring.jacobson A)
    (hzpd : IsZPDAlgebra (K := F) (A := A))
    (i : Fin t) {z : A} (hzJ : z ∈ Ring.jacobson A)
    (hzdiag : (fun o : Option (Fin t) => σ (blockComp (F := F) t o)) (some i) * z *
      (fun o : Option (Fin t) => σ (blockComp (F := F) t o)) (some i) = z)
    (hz2 : z ∉ Ring.jacobson A ^ 2) : False := by
  classical
  let J : Ideal A := Ring.jacobson A
  let S0 : Subalgebra F A := σ.range
  let e : Option (Fin t) → A := fun o => σ (blockComp (F := F) t o)
  have hlift : ZpdPaper.IsSemisimpleLift F A S0 J :=
    isSemisimpleLift_of_section (F := F) σ π hπσ hker
  have he_mul : ∀ p q : Option (Fin t), e p * e q = if p = q then e p else 0 := by
    intro p q
    dsimp only [e]
    rw [← map_mul, blockComp_mul]
    split_ifs with h
    · rfl
    · exact map_zero σ
  have he_idem : IsIdempotentElem (e (some i)) := by
    change e (some i) * e (some i) = e (some i)
    rw [he_mul]
    simp only [if_true]
  have he_corner : ∀ s ∈ S0, ∃ c : F,
      e (some i) * s * e (some i) = c • e (some i) := by
    rintro s ⟨b, rfl⟩
    refine ⟨b.2 i, ?_⟩
    change σ (blockComp (F := F) t (some i)) * σ b *
        σ (blockComp (F := F) t (some i)) =
      b.2 i • σ (blockComp (F := F) t (some i))
    rw [← map_mul, ← map_mul, ← map_smul, blockComp_some_sandwich i b]
  have hsub_one : (1 : A) - e (some i) =
      σ ((1 : BlockQuot F t) - blockComp (F := F) t (some i)) := by
    dsimp only [e]
    rw [map_sub, map_one]
  have he_left : ∀ s ∈ S0, e (some i) * s * (1 - e (some i)) = 0 := by
    rintro s ⟨b, rfl⟩
    rw [hsub_one]
    change σ (blockComp (F := F) t (some i)) * σ b *
        σ ((1 : BlockQuot F t) - blockComp (F := F) t (some i)) = 0
    rw [← map_mul, ← map_mul]
    have hzero := blockComp_some_cross_left_zero (F := F) i b
    rw [hzero, map_zero]
  have he_right : ∀ s ∈ S0, (1 - e (some i)) * s * e (some i) = 0 := by
    rintro s ⟨b, rfl⟩
    rw [hsub_one]
    change σ ((1 : BlockQuot F t) - blockComp (F := F) t (some i)) * σ b *
        σ (blockComp (F := F) t (some i)) = 0
    rw [← map_mul, ← map_mul]
    have hzero := blockComp_some_cross_right_zero (F := F) i b
    rw [hzero, map_zero]
  have hloop := Zpd.PaperDim8.lem_loop (F := F) (A := A)
    hzpd S0 hlift (e (some i))
    ⟨blockComp (F := F) t (some i), rfl⟩ he_idem he_corner he_left he_right
  have hmem := hloop z hzJ
  rw [hzdiag] at hmem
  exact hz2 hmem

def cornerLB (t : ℕ) : Option (Fin t) → Option (Fin t) → ℕ
  | none, none => 4
  | none, some _ => 2
  | some _, none => 2
  | some _, some _ => 1

lemma exists_nonzero_in_corner
    {A : Type u} [Ring A] [Algebra F A] [FiniteDimensional F A]
    {κ : Type*} [Fintype κ] [DecidableEq κ]
    {e : κ → A} {J : Ideal A} {p q : κ}
    (hne : Module.finrank F (peirceSub (F := F) e J p q) ≠ 0) :
    ∃ z : A, z ∈ peirceSub (F := F) e J p q ∧ z ≠ 0 := by
  haveI : Nontrivial (peirceSub (F := F) e J p q) :=
    Module.nontrivial_of_finrank_pos (R := F)
      (M := peirceSub (F := F) e J p q) (Nat.pos_of_ne_zero hne)
  obtain ⟨z, hz0⟩ := exists_ne (0 : peirceSub (F := F) e J p q)
  refine ⟨z.1, z.2, ?_⟩
  intro hzval
  apply hz0
  apply Subtype.ext
  exact hzval

lemma corner_lower_bound
    {A : Type u} [Ring A] [Algebra F A] [FiniteDimensional F A] {t : ℕ}
    (σ : BlockQuot F t →ₐ[F] A) (J : Ideal A) [J.IsTwoSided]
    {e : Option (Fin t) → A}
    (he_eq : ∀ o : Option (Fin t), e o = σ (blockComp (F := F) t o))
    (he_mul : ∀ p q : Option (Fin t), e p * e q = if p = q then e p else 0)
    {p q : Option (Fin t)}
    (hne : Module.finrank F (peirceSub (F := F) e J p q) ≠ 0) :
    cornerLB t p q ≤ Module.finrank F (peirceSub (F := F) e J p q) := by
  classical
  have hM_e0 : (liftedM2 σ).e0 = e none := by
    rw [he_eq none]
    rfl
  obtain ⟨z, hzW, hz0⟩ := exists_nonzero_in_corner (F := F) hne
  cases p with
  | none =>
    cases q with
    | none =>
      exact corner_none_none_dim_ge_four (F := F) σ J e he_eq he_mul hzW hz0
    | some i =>
      exact cross_left_dim_ge_two (F := F) (I := J) he_mul (liftedM2 σ) hM_e0 hzW hz0
  | some i =>
    cases q with
    | none =>
      exact cross_right_dim_ge_two (F := F) (I := J) he_mul (liftedM2 σ) hM_e0 hzW hz0
    | some j =>
      exact one_le_finrank_of_mem_ne_zero hzW hz0

lemma corner_eq_zero_of_lower_bound_gt
    {ι : Type*} [Fintype ι] [DecidableEq ι] (f : ι → ℕ) {n lb : ℕ}
    (hsum : ∑ x, f x = n) (hgt : n < lb) {i : ι}
    (hlb : f i ≠ 0 → lb ≤ f i) : f i = 0 := by
  by_contra hne
  have h1 := hlb hne
  have h2 := sum_le_total f i
  rw [hsum] at h2
  have hln : lb ≤ n := le_trans h1 h2
  exact (Nat.lt_irrefl lb) (lt_of_le_of_lt hln hgt)

lemma ideal_mul_self_eq_bot_of_finrank_one
    {A : Type u} [Ring A] [Algebra F A] [FiniteDimensional F A]
    (J : Ideal A) [J.IsTwoSided] (hJnil : IsNilpotent J)
    (hdim : Module.finrank F (idealSubmoduleF (F := F) J) = 1) :
    J * J = ⊥ := by
  classical
  haveI : Nontrivial (idealSubmoduleF (F := F) J) :=
    Module.nontrivial_of_finrank_pos (R := F)
      (M := idealSubmoduleF (F := F) J) (by rw [hdim]; norm_num)
  obtain ⟨z, hz0⟩ := exists_ne (0 : idealSubmoduleF (F := F) J)
  have hzJ : (z : A) ∈ J := z.2
  have hzzJ : (z : A) * (z : A) ∈ J := J.mul_mem_left (z : A) hzJ
  have hzzmem : (z : A) * (z : A) ∈ idealSubmoduleF (F := F) J := hzzJ
  have hz0A : (z : A) ≠ 0 := fun h => hz0 (Subtype.ext h)
  obtain ⟨lam, hlam⟩ := exists_smul_eq_of_finrank_eq_one (F := F)
    (W := idealSubmoduleF (F := F) J) hdim z.2 hz0A hzzmem
  have hz_nil : IsNilpotent (z : A) := by
    rcases hJnil with ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have hpow : (z : A) ^ n ∈ J ^ n := Ideal.pow_mem_pow hzJ n
    simpa [hn] using hpow
  have hzsq : (z : A) * (z : A) = 0 := by
    by_contra hsq_ne
    have hlam_ne : lam ≠ 0 := by
      intro h0
      apply hsq_ne
      rw [← hlam, h0, zero_smul]
    have hpow : ∀ r : ℕ, (z : A) ^ (r + 1) = (lam ^ r) • (z : A) := by
      intro r
      induction r with
      | zero => rw [pow_one, pow_zero, one_smul]
      | succ r ih =>
          calc (z : A) ^ (r + 1 + 1) = (z : A) ^ (r + 1) * (z : A) := by
                rw [pow_succ]
            _ = ((lam ^ r) • (z : A)) * (z : A) := by rw [ih]
            _ = (lam ^ r) • ((z : A) * (z : A)) := by rw [smul_mul_assoc]
            _ = (lam ^ r) • (lam • (z : A)) := by rw [← hlam]
            _ = (lam ^ r * lam) • (z : A) := by rw [smul_smul]
            _ = (lam ^ (r + 1)) • (z : A) := by rw [pow_succ]
    rcases hz_nil with ⟨m, hm⟩
    cases m with
    | zero =>
        have h1 : (1 : A) = 0 := by simpa using hm
        have hzA0 : (z : A) = 0 := by
          calc (z : A) = (z : A) * 1 := (mul_one _).symm
            _ = (z : A) * 0 := by rw [h1]
            _ = 0 := mul_zero _
        exact hz0 (Subtype.ext hzA0)
    | succ k =>
        have hk : (lam ^ k) • (z : A) = 0 := by
          rw [hpow k] at hm
          exact hm
        rcases smul_eq_zero.mp hk with hp | hzA0
        · have hk0 : lam = 0 := by
            rcases Nat.eq_zero_or_pos k with hkzero | hkpos
            · subst hkzero
              rw [pow_zero] at hp
              exact absurd hp one_ne_zero
            · exact (pow_eq_zero_iff (Nat.pos_iff_ne_zero.mp hkpos)).mp hp
          exact hlam_ne hk0
        · exact hz0 (Subtype.ext hzA0)
  rw [eq_bot_iff, Ideal.mul_le]
  intro x hx y hy
  rw [Ideal.mem_bot]
  have hxmem : x ∈ idealSubmoduleF (F := F) J := hx
  have hymem : y ∈ idealSubmoduleF (F := F) J := hy
  obtain ⟨c, hc⟩ := exists_smul_eq_of_finrank_eq_one (F := F)
    (W := idealSubmoduleF (F := F) J) hdim z.2 hz0A hxmem
  obtain ⟨d, hd⟩ := exists_smul_eq_of_finrank_eq_one (F := F)
    (W := idealSubmoduleF (F := F) J) hdim z.2 hz0A hymem
  have hcval : c • (z : A) = x := hc
  have hdval : d • (z : A) = y := hd
  calc x * y = (c • (z : A)) * (d • (z : A)) := by rw [hcval, hdval]
    _ = (c * d) • ((z : A) * (z : A)) := by rw [smul_mul_smul_comm]
    _ = 0 := by rw [hzsq, smul_zero]

lemma mixed_contra
    {A : Type u} [Ring A] [Algebra F A] [FiniteDimensional F A] {t : ℕ}
    (σ : BlockQuot F t →ₐ[F] A) (π : A →ₐ[F] BlockQuot F t)
    (hπσ : ∀ b, π (σ b) = b)
    (hker : RingHom.ker (π : A →+* BlockQuot F t) = Ring.jacobson A)
    (hnot2 : ¬ IsTwoSidedZPDAlgebra (K := F) (A := A))
    (S : Option (Fin t) → Option (Fin t) → Prop)
    (hzero : ∀ p q : Option (Fin t), ¬ S p q →
      Module.finrank F (peirceSub (F := F)
        (fun o => σ (blockComp (F := F) t o)) (Ring.jacobson A) p q) = 0)
    (hdiag : ∀ p : Option (Fin t), ¬ S p p)
    (hsupp : ∀ p q r s : Option (Fin t), S p q → S r s → q = r → ¬ S p s) :
    False := by
  have h2 := twoSided_of_block_support (F := F) σ π hπσ hker S hzero hdiag hsupp
  exact hnot2 h2

lemma finset_eq_zero_of_sum_eq_of_eq
    {ι : Type*} [DecidableEq ι] {s : Finset ι} (f : ι → ℕ)
    {a b : ι} (hba : b ≠ a) (ha : a ∈ s) (hb : b ∈ s)
    (hsum : ∑ x ∈ s, f x = f a) : f b = 0 := by
  have hsplit := Finset.sum_erase_add (s := s) (f := f) ha
  rw [hsum] at hsplit
  have hplus : ∑ x ∈ s.erase a, f x + f a = 0 + f a := by
    rw [hsplit]
    simp only [zero_add]
  have hzero : ∑ x ∈ s.erase a, f x = 0 := Nat.add_right_cancel hplus
  have hble : f b ≤ ∑ x ∈ s.erase a, f x :=
    Finset.single_le_sum (f := f) (fun x _ => Nat.zero_le (f x))
      (Finset.mem_erase.mpr ⟨hba, hb⟩)
  rw [hzero] at hble
  exact Nat.eq_zero_of_le_zero hble

lemma ideal_pow_two_ne_self_of_finrank_pos
    {A : Type u} [Ring A] [Algebra F A] [FiniteDimensional F A]
    (J : Ideal A) [J.IsTwoSided] (hJnil : IsNilpotent J)
    (hpos : 0 < Module.finrank F (idealSubmoduleF (F := F) J)) :
    J ^ 2 ≠ J := by
  intro h2
  have hJne : J ≠ ⊥ := by
    intro hbot
    have h0 : Module.finrank F (idealSubmoduleF (F := F) J) = 0 := by
      change Module.finrank F (idealSubmoduleF (F := F) J) = 0
      rw [hbot]
      change Module.finrank F (⊥ : Submodule F A) = 0
      exact finrank_bot F A
    rw [h0] at hpos
    norm_num at hpos
  have hpow2 : J ^ 2 = J * J := by
    have h := Submodule.pow_succ (M := J) (n := 1)
    rw [Submodule.pow_one] at h
    simpa using h
  have hpow : ∀ k : ℕ, J ^ (k + 1) = J := by
    intro k
    induction k with
    | zero =>
        have h := Submodule.pow_one (M := J)
        simpa using h
    | succ k ih =>
        calc J ^ (k + 1 + 1) = J ^ (k + 1) * J :=
              Submodule.pow_succ (M := J) (n := k + 1)
          _ = J * J := by rw [ih]
          _ = J ^ 2 := hpow2.symm
          _ = J := h2
  rcases hJnil with ⟨n, hn⟩
  cases n with
  | zero =>
      have htopbot : (⊤ : Ideal A) = ⊥ := by
        have h := hn
        rw [Submodule.pow_zero, Ideal.one_eq_top] at h
        exact h
      apply hJne
      apply eq_bot_iff.mpr
      intro x hx
      have hxtop : x ∈ (⊤ : Ideal A) := trivial
      rw [htopbot] at hxtop
      exact Ideal.mem_bot.mp hxtop
  | succ k =>
      have hJbot : J = ⊥ := by
        have h := hpow k
        rw [hn] at h
        exact h.symm
      exact hJne hJbot


lemma ideal_sq_eq_mul {A : Type u} [Ring A] (J : Ideal A) :
    J ^ 2 = J * J := by
  have h := Submodule.pow_succ (M := J) (n := 1)
  rw [Submodule.pow_one] at h
  simpa using h

lemma sq_eq_zero_of_corner_finrank_one
    {A : Type u} [Ring A] [Algebra F A] [FiniteDimensional F A]
    {κ : Type*} [Fintype κ] [DecidableEq κ] {e : κ → A}
    (he_mul : ∀ p q : κ, e p * e q = if p = q then e p else 0)
    {I : Ideal A} [I.IsTwoSided] (hInil : IsNilpotent I)
    {p : κ} (hdim : Module.finrank F (peirceSub (F := F) e I p p) = 1)
    {x : A} (hxW : x ∈ peirceSub (F := F) e I p p) :
    x * x = 0 := by
  classical
  by_cases hx0 : x = 0
  · rw [hx0, zero_mul]
  have hx2mem : x * x ∈ peirceSub (F := F) e I p p :=
    peirceSub_mul_mem (F := F) e he_mul hxW hxW rfl
  obtain ⟨lam, hlam⟩ := exists_smul_eq_of_finrank_eq_one (F := F)
    (W := peirceSub (F := F) e I p p) hdim hxW hx0 hx2mem
  have hx_nil : IsNilpotent x := by
    rcases hInil with ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have hpow : x ^ n ∈ I ^ n := Ideal.pow_mem_pow hxW.1 n
    simpa [hn] using hpow
  have hpow : ∀ r : ℕ, x ^ (r + 1) = (lam ^ r) • x := by
    intro r
    induction r with
    | zero => rw [pow_one, pow_zero, one_smul]
    | succ r ih =>
        calc x ^ (r + 1 + 1) = x ^ (r + 1) * x := by rw [pow_succ]
          _ = ((lam ^ r) • x) * x := by rw [ih]
          _ = (lam ^ r) • (x * x) := by rw [smul_mul_assoc]
          _ = (lam ^ r) • (lam • x) := by rw [← hlam]
          _ = (lam ^ r * lam) • x := by rw [smul_smul]
          _ = (lam ^ (r + 1)) • x := by rw [pow_succ]
  have hlam0 : lam = 0 := by
    by_contra hlamne
    rcases hx_nil with ⟨m, hm⟩
    cases m with
    | zero =>
        have h1 : (1 : A) = 0 := by simpa using hm
        have hxzero : x = 0 := by
          calc x = x * 1 := (mul_one x).symm
            _ = x * 0 := by rw [h1]
            _ = 0 := mul_zero x
        exact hx0 hxzero
    | succ k =>
        have hk : (lam ^ k) • x = 0 := by
          rw [hpow k] at hm
          exact hm
        rcases smul_eq_zero.mp hk with hp | hxzero
        · have hk0 : lam = 0 := by
            rcases Nat.eq_zero_or_pos k with hkzero | hkpos
            · subst hkzero
              rw [pow_zero] at hp
              exact absurd hp one_ne_zero
            · exact (pow_eq_zero_iff (Nat.pos_iff_ne_zero.mp hkpos)).mp hp
          exact hlamne hk0
        · exact hx0 hxzero
  rw [← hlam, hlam0, zero_smul]

lemma corner_mul_eq_zero_of_finrank_one
    {A : Type u} [Ring A] [Algebra F A] [FiniteDimensional F A]
    {κ : Type*} [Fintype κ] [DecidableEq κ] {e : κ → A}
    (he_mul : ∀ p q : κ, e p * e q = if p = q then e p else 0)
    {I : Ideal A} [I.IsTwoSided] (hInil : IsNilpotent I)
    {p : κ} (hdim : Module.finrank F (peirceSub (F := F) e I p p) = 1)
    {z w : A} (hz : z ∈ peirceSub (F := F) e I p p)
    (hw : w ∈ peirceSub (F := F) e I p p) : z * w = 0 := by
  classical
  have hne : Module.finrank F (peirceSub (F := F) e I p p) ≠ 0 := by
    rw [hdim]; norm_num
  obtain ⟨x, hxW, hx0⟩ := exists_nonzero_in_corner (F := F) hne
  have hx_sq : x * x = 0 :=
    sq_eq_zero_of_corner_finrank_one (F := F) he_mul hInil hdim hxW
  obtain ⟨c, hc⟩ := exists_smul_eq_of_finrank_eq_one (F := F)
    (W := peirceSub (F := F) e I p p) hdim hxW hx0 hz
  obtain ⟨d, hd⟩ := exists_smul_eq_of_finrank_eq_one (F := F)
    (W := peirceSub (F := F) e I p p) hdim hxW hx0 hw
  have hcval : c • x = z := hc
  have hdval : d • x = w := hd
  calc z * w = (c • x) * (d • x) := by rw [hcval, hdval]
    _ = (c * d) • (x * x) := by rw [smul_mul_smul_comm]
    _ = 0 := by rw [hx_sq, smul_zero]

lemma peirce_projection_mul_eq_zero
    {A : Type u} [Ring A] [Algebra F A] [FiniteDimensional F A]
    {κ : Type*} [Fintype κ] [DecidableEq κ] {e : κ → A}
    (he_mul : ∀ p q : κ, e p * e q = if p = q then e p else 0)
    (he_sum : ∑ p : κ, e p = 1)
    {I : Ideal A} [I.IsTwoSided] (i : κ)
    (hchain : ∀ q : κ, ∀ z w : A,
      z ∈ peirceSub (F := F) e I i q →
      w ∈ peirceSub (F := F) e I q i → z * w = 0)
    (x y : idealSubmoduleF (F := F) I) :
    e i * ((x : A) * (y : A)) * e i = 0 := by
  classical
  let cx : κ → κ → A := fun p q =>
    ((peirceComponent (F := F) e I he_mul p q x :
      peirceSub (F := F) e I p q) : A)
  let cy : κ → κ → A := fun p q =>
    ((peirceComponent (F := F) e I he_mul p q y :
      peirceSub (F := F) e I p q) : A)
  have hcx : ∀ p q, cx p q ∈ peirceSub (F := F) e I p q :=
    fun p q => (peirceComponent (F := F) e I he_mul p q x).2
  have hcy : ∀ p q, cy p q ∈ peirceSub (F := F) e I p q :=
    fun p q => (peirceComponent (F := F) e I he_mul p q y).2
  have hxsum : (x : A) = ∑ p : κ, ∑ q : κ, cx p q :=
    (sum_peirceComponent_eq (F := F) he_mul he_sum x).symm
  have hysum : (y : A) = ∑ p : κ, ∑ q : κ, cy p q :=
    (sum_peirceComponent_eq (F := F) he_mul he_sum y).symm
  have hprod_eq : (x : A) * (y : A) =
      ∑ p : κ, ∑ q : κ, ∑ r : κ, ∑ s : κ, cx p q * cy r s := by
    calc (x : A) * (y : A)
        = (∑ p : κ, ∑ q : κ, cx p q) * (∑ r : κ, ∑ s : κ, cy r s) := by
            rw [hxsum, hysum]
        _ = ∑ p : κ, (∑ q : κ, cx p q) * (∑ r : κ, ∑ s : κ, cy r s) := by
            rw [Finset.sum_mul]
        _ = ∑ p : κ, ∑ q : κ, cx p q * (∑ r : κ, ∑ s : κ, cy r s) := by
            refine Finset.sum_congr rfl (fun p _ => ?_)
            rw [Finset.sum_mul]
        _ = ∑ p : κ, ∑ q : κ, ∑ r : κ, cx p q * (∑ s : κ, cy r s) := by
            refine Finset.sum_congr rfl (fun p _ => Finset.sum_congr rfl (fun q _ => ?_))
            rw [Finset.mul_sum]
        _ = ∑ p : κ, ∑ q : κ, ∑ r : κ, ∑ s : κ, cx p q * cy r s := by
            refine Finset.sum_congr rfl (fun p _ => Finset.sum_congr rfl (fun q _ =>
              Finset.sum_congr rfl (fun r _ => ?_)))
            rw [Finset.mul_sum]
  let L : A →ₗ[F] A :=
    (LinearMap.mulRight F (e i)).comp (LinearMap.mulLeft F (e i))
  have hL : ∀ u : A, L u = e i * u * e i := fun u => rfl
  rw [← hL, hprod_eq]
  have hLsum : L (∑ p : κ, ∑ q : κ, ∑ r : κ, ∑ s : κ, cx p q * cy r s) =
      ∑ p : κ, ∑ q : κ, ∑ r : κ, ∑ s : κ, L (cx p q * cy r s) := by
    calc L (∑ p : κ, ∑ q : κ, ∑ r : κ, ∑ s : κ, cx p q * cy r s)
        = ∑ p : κ, L (∑ q : κ, ∑ r : κ, ∑ s : κ, cx p q * cy r s) := by
            rw [map_sum]
      _ = ∑ p : κ, ∑ q : κ, L (∑ r : κ, ∑ s : κ, cx p q * cy r s) := by
            refine Finset.sum_congr rfl (fun p _ => ?_)
            rw [map_sum]
      _ = ∑ p : κ, ∑ q : κ, ∑ r : κ, L (∑ s : κ, cx p q * cy r s) := by
            refine Finset.sum_congr rfl (fun p _ => Finset.sum_congr rfl (fun q _ => ?_))
            rw [map_sum]
      _ = ∑ p : κ, ∑ q : κ, ∑ r : κ, ∑ s : κ, L (cx p q * cy r s) := by
            refine Finset.sum_congr rfl (fun p _ => Finset.sum_congr rfl (fun q _ =>
              Finset.sum_congr rfl (fun r _ => ?_)))
            rw [map_sum]
  rw [hLsum]
  have sandwich_zero : ∀ (p s : κ) (z : A),
      z ∈ peirceSub (F := F) e I p s → p ≠ i ∨ s ≠ i → e i * z * e i = 0 := by
    intro p s z hz hmis
    have hzc := hz.2
    have hzeq : e i * z * e i = e i * (e p * z * e s) * e i := by rw [hzc]
    calc e i * z * e i = e i * (e p * z * e s) * e i := hzeq
      _ = (e i * e p) * z * (e s * e i) := by noncomm_ring
      _ = 0 := by
          rcases hmis with hp | hs
          · simp only [he_orth e he_mul (Ne.symm hp), zero_mul]
          · simp only [he_orth e he_mul hs, mul_zero]
  apply Finset.sum_eq_zero
  intro p _
  apply Finset.sum_eq_zero
  intro q _
  apply Finset.sum_eq_zero
  intro r _
  apply Finset.sum_eq_zero
  intro s _
  rw [hL]
  by_cases hqr : q = r
  · subst hqr
    have hzmem := peirceSub_mul_mem (F := F) e he_mul (hcx p q) (hcy q s) rfl
    by_cases hpi : p = i
    · by_cases hsi : s = i
      · have hcx' : cx i q ∈ peirceSub (F := F) e I i q := by
          have h := hcx p q
          rwa [hpi] at h
        have hcy' : cy q i ∈ peirceSub (F := F) e I q i := by
          have h := hcy q s
          rwa [hsi] at h
        have hprod0 : cx i q * cy q i = 0 := hchain q (cx i q) (cy q i) hcx' hcy'
        rw [hpi, hsi, hprod0, mul_zero, zero_mul]
      · exact sandwich_zero p s (cx p q * cy q s) hzmem (Or.inr hsi)
    · exact sandwich_zero p s (cx p q * cy q s) hzmem (Or.inl hpi)
  · have hz := peirceSub_mul_eq_zero (F := F) e he_mul (hcx p q) (hcy r s) hqr
    rw [hz, mul_zero, zero_mul]


private lemma fin2_eq_of_ne_of_ne {b a c : Fin 2} (hab : a ≠ b) (hcb : c ≠ b) :
    a = c := by
  fin_cases b <;> fin_cases a <;> fin_cases c <;> simp_all

lemma block_t4_false
    {A : Type u} [Ring A] [Algebra F A] [FiniteDimensional F A]
    (σ : BlockQuot F 4 →ₐ[F] A) (π : A →ₐ[F] BlockQuot F 4)
    (hπσ : ∀ b, π (σ b) = b)
    (hker : RingHom.ker (π : A →+* BlockQuot F 4) = Ring.jacobson A)
    (hzpd : IsZPDAlgebra (K := F) (A := A))
    (hnot2 : ¬ IsTwoSidedZPDAlgebra (K := F) (A := A))
    (hJeq : Module.finrank F (idealSubmoduleF (F := F) (Ring.jacobson A)) + (4 + 4) = 8) : False := by
  classical
  let J : Ideal A := Ring.jacobson A
  let e : Option (Fin 4) → A := fun o => σ (blockComp (F := F) 4 o)
  have he_eq : ∀ o : Option (Fin 4), e o = σ (blockComp (F := F) 4 o) := fun _ => rfl
  have he_mul : ∀ p q : Option (Fin 4), e p * e q = if p = q then e p else 0 := by
    intro p q
    dsimp only [e]
    rw [← map_mul, blockComp_mul]
    split_ifs with h
    · rfl
    · exact map_zero σ
  have he_sum : ∑ p : Option (Fin 4), e p = 1 := by
    dsimp only [e]
    rw [← map_sum, blockComp_sum, map_one]
  have hJnil : IsNilpotent J :=
    (ZpdPaper.thm_radical_nilpotent (F := F) (A := A)).1
  have hlift : ZpdPaper.IsSemisimpleLift F A σ.range J :=
    isSemisimpleLift_of_section (F := F) σ π hπσ hker
  let d : Option (Fin 4) → Option (Fin 4) → ℕ := fun p q =>
    Module.finrank F (peirceSub (F := F) e J p q)
  have hsum_total :
      ∑ p : Option (Fin 4), ∑ q : Option (Fin 4), d p q =
        Module.finrank F (idealSubmoduleF (F := F) J) := by
    exact (finrank_ideal_eq_sum_peirce (F := F) e J he_mul he_sum).symm
  have hJeq0 : Module.finrank F (idealSubmoduleF (F := F) J) = 0 := by
    have h := hJeq
    change Module.finrank F (idealSubmoduleF (F := F) J) + (4 + 4) = 8 at h
    exact Nat.add_right_cancel (h.trans (Nat.zero_add 8).symm)
  have hsum_prod :
      ∑ x : Option (Fin 4) × Option (Fin 4), d x.1 x.2 = 0 := by
    rw [Fintype.sum_prod_type, hsum_total, hJeq0]
  have hzero_all : ∀ p q : Option (Fin 4), d p q = 0 := by
    intro p q
    exact corner_eq_zero_of_lower_bound_gt (n := 0) (lb := cornerLB 4 p q)
      (f := fun x : Option (Fin 4) × Option (Fin 4) => d x.1 x.2)
      hsum_prod (by cases p <;> cases q <;> norm_num [cornerLB]) (i := (p, q))
      (fun hne => corner_lower_bound (F := F) (e := e) σ J he_eq he_mul hne)
  have hJbot : J = ⊥ := by
    apply eq_bot_iff.mpr
    intro z hz
    rw [Ideal.mem_bot]
    let zJ : idealSubmoduleF (F := F) J := ⟨z, hz⟩
    have hsumz := sum_peirceComponent_eq (F := F) (e := e) he_mul he_sum zJ
    change (zJ : A) = 0
    rw [← hsumz]
    apply Finset.sum_eq_zero
    intro p _
    apply Finset.sum_eq_zero
    intro q _
    exact eq_zero_of_mem_peirceSub_of_finrank_zero (F := F) he_mul
      (hzero_all p q) (peirceComponent (F := F) e J he_mul p q zJ).2
  have hS0top : σ.range.toSubmodule = ⊤ := by
    have hsup := hlift.1
    rw [hJbot] at hsup
    simpa only [Submodule.restrictScalars_bot, sup_bot_eq] using hsup
  have hσsurj : Function.Surjective σ := by
    intro y
    have hy : y ∈ σ.range.toSubmodule := by rw [hS0top]; trivial
    exact hy
  have hσinj : Function.Injective σ :=
    algHom_injective_of_left_inverse σ π hπσ
  let eQA : BlockQuot F 4 ≃ₐ[F] A := AlgEquiv.ofBijective σ ⟨hσinj, hσsurj⟩
  exact hnot2 (Dim8Aux.isTwoSidedZPDAlgebra_of_algEquiv eQA
    (blockQuot_isTwoSidedZPDAlgebra (F := F) 4))

lemma block_t3_false
    {A : Type u} [Ring A] [Algebra F A] [FiniteDimensional F A]
    (σ : BlockQuot F 3 →ₐ[F] A) (π : A →ₐ[F] BlockQuot F 3)
    (hπσ : ∀ b, π (σ b) = b)
    (hker : RingHom.ker (π : A →+* BlockQuot F 3) = Ring.jacobson A)
    (hzpd : IsZPDAlgebra (K := F) (A := A))
    (hnot2 : ¬ IsTwoSidedZPDAlgebra (K := F) (A := A))
    (hJeq : Module.finrank F (idealSubmoduleF (F := F) (Ring.jacobson A)) + (4 + 3) = 8) : False := by
  classical
  let J : Ideal A := Ring.jacobson A
  let e : Option (Fin 3) → A := fun o => σ (blockComp (F := F) 3 o)
  have he_eq : ∀ o : Option (Fin 3), e o = σ (blockComp (F := F) 3 o) := fun _ => rfl
  have he_mul : ∀ p q : Option (Fin 3), e p * e q = if p = q then e p else 0 := by
    intro p q
    dsimp only [e]
    rw [← map_mul, blockComp_mul]
    split_ifs with h
    · rfl
    · exact map_zero σ
  have he_sum : ∑ p : Option (Fin 3), e p = 1 := by
    dsimp only [e]
    rw [← map_sum, blockComp_sum, map_one]
  have hJnil : IsNilpotent J :=
    (ZpdPaper.thm_radical_nilpotent (F := F) (A := A)).1
  have hlift : ZpdPaper.IsSemisimpleLift F A σ.range J :=
    isSemisimpleLift_of_section (F := F) σ π hπσ hker
  let d : Option (Fin 3) → Option (Fin 3) → ℕ := fun p q =>
    Module.finrank F (peirceSub (F := F) e J p q)
  have hsum_total :
      ∑ p : Option (Fin 3), ∑ q : Option (Fin 3), d p q =
        Module.finrank F (idealSubmoduleF (F := F) J) := by
    exact (finrank_ideal_eq_sum_peirce (F := F) e J he_mul he_sum).symm
  norm_num at hJeq
  have hsum_prod :
      ∑ x : Option (Fin 3) × Option (Fin 3), d x.1 x.2 = 1 := by
    rw [Fintype.sum_prod_type, hsum_total, hJeq]
  have hsum_ne : (∑ x : Option (Fin 3) × Option (Fin 3), d x.1 x.2) ≠ 0 := by
    rw [hsum_prod]; norm_num
  obtain ⟨x0, hx0mem, hx0ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum_ne
  rcases x0 with ⟨p0, q0⟩
  have hd_le : d p0 q0 ≤ 1 := by
    have h := sum_le_total (fun x : Option (Fin 3) × Option (Fin 3) => d x.1 x.2) (p0, q0)
    rw [hsum_prod] at h
    exact h
  have hd_ge : cornerLB 3 p0 q0 ≤ d p0 q0 :=
    corner_lower_bound (F := F) (e := e) σ J he_eq he_mul hx0ne
  cases p0 with
  | none =>
    cases q0 with
    | none =>
      have hlb : 4 ≤ d none none := by
        simpa only [cornerLB] using hd_ge
      have : 4 ≤ 1 := le_trans hlb hd_le
      norm_num at this
    | some j =>
      have hlb : 2 ≤ d none (some j) := by
        simpa only [cornerLB] using hd_ge
      have : 2 ≤ 1 := le_trans hlb hd_le
      norm_num at this
  | some i =>
    cases q0 with
    | none =>
      have hlb : 2 ≤ d (some i) none := by
        simpa only [cornerLB] using hd_ge
      have : 2 ≤ 1 := le_trans hlb hd_le
      norm_num at this
    | some j =>
      have hge1 : 1 ≤ d (some i) (some j) := by
        simpa only [cornerLB] using hd_ge
      have hd1 : d (some i) (some j) = 1 := le_antisymm hd_le hge1
      have hsum_eq_corner :
          ∑ x : Option (Fin 3) × Option (Fin 3), d x.1 x.2 =
            d (some i) (some j) := by
        rw [hsum_prod, hd1]
      have hzero_other : ∀ p q : Option (Fin 3),
          (p, q) ≠ (some i, some j) → d p q = 0 := by
        intro p q hne
        exact eq_zero_of_sum_eq_eq
          (fun x : Option (Fin 3) × Option (Fin 3) => d x.1 x.2)
          (i := (some i, some j)) (j := (p, q)) hne hsum_eq_corner
      by_cases hij : i = j
      · subst hij
        have hdii : d (some i) (some i) = 1 := by simpa using hd1
        have hJdim1 : Module.finrank F (idealSubmoduleF (F := F) J) = 1 := by
          simpa using hJeq
        have hJ2 : J * J = ⊥ :=
          ideal_mul_self_eq_bot_of_finrank_one (F := F) J hJnil hJdim1
        obtain ⟨z, hzW, hz0⟩ := exists_nonzero_in_corner (F := F) (e := e) (J := J)
          (p := some i) (q := some i) (by change d (some i) (some i) ≠ 0; rw [hdii]; norm_num)
        have hz2 : z ∉ J ^ 2 := by
          rw [ideal_sq_eq_mul, hJ2]
          intro hzbot
          exact hz0 (Ideal.mem_bot.mp hzbot)
        exact fieldBlock_loop_contra (F := F) σ π hπσ hker hzpd i hzW.1 hzW.2 hz2
      · let S : Option (Fin 3) → Option (Fin 3) → Prop :=
          fun p q => p = some i ∧ q = some j
        have hzero : ∀ p q : Option (Fin 3), ¬ S p q → d p q = 0 := by
          intro p q hS
          apply hzero_other p q
          intro h
          exact hS ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
        have hdiag : ∀ p : Option (Fin 3), ¬ S p p := by
          intro p hpS
          exact hij (Option.some.inj (hpS.1.symm.trans hpS.2))
        have hsupp : ∀ p q r s : Option (Fin 3), S p q → S r s → q = r → ¬ S p s := by
          intro p q r s hpq hrs hqr hps
          have hq1 : q = some j := hpq.2
          have hq2 : q = some i := by rw [hqr]; exact hrs.1
          exact hij (Option.some.inj (hq2.symm.trans hq1))
        exact mixed_contra (F := F) σ π hπσ hker hnot2 S hzero hdiag hsupp

lemma block_t2_false
    {A : Type u} [Ring A] [Algebra F A] [FiniteDimensional F A]
    (σ : BlockQuot F 2 →ₐ[F] A) (π : A →ₐ[F] BlockQuot F 2)
    (hπσ : ∀ b, π (σ b) = b)
    (hker : RingHom.ker (π : A →+* BlockQuot F 2) = Ring.jacobson A)
    (hzpd : IsZPDAlgebra (K := F) (A := A))
    (hnot2 : ¬ IsTwoSidedZPDAlgebra (K := F) (A := A))
    (hJeq : Module.finrank F (idealSubmoduleF (F := F) (Ring.jacobson A)) + (4 + 2) = 8) : False := by
  classical
  let J : Ideal A := Ring.jacobson A
  let e : Option (Fin 2) → A := fun o => σ (blockComp (F := F) 2 o)
  have he_eq : ∀ o : Option (Fin 2), e o = σ (blockComp (F := F) 2 o) := fun _ => rfl
  have he_mul : ∀ p q : Option (Fin 2), e p * e q = if p = q then e p else 0 := by
    intro p q
    dsimp only [e]
    rw [← map_mul, blockComp_mul]
    split_ifs with h
    · rfl
    · exact map_zero σ
  have he_sum : ∑ p : Option (Fin 2), e p = 1 := by
    dsimp only [e]
    rw [← map_sum, blockComp_sum, map_one]
  have hJnil : IsNilpotent J :=
    (ZpdPaper.thm_radical_nilpotent (F := F) (A := A)).1
  have hlift : ZpdPaper.IsSemisimpleLift F A σ.range J :=
    isSemisimpleLift_of_section (F := F) σ π hπσ hker
  let d : Option (Fin 2) → Option (Fin 2) → ℕ := fun p q =>
    Module.finrank F (peirceSub (F := F) e J p q)
  have hsum_total :
      ∑ p : Option (Fin 2), ∑ q : Option (Fin 2), d p q =
        Module.finrank F (idealSubmoduleF (F := F) J) := by
    exact (finrank_ideal_eq_sum_peirce (F := F) e J he_mul he_sum).symm
  norm_num at hJeq
  have hsum_prod :
      ∑ x : Option (Fin 2) × Option (Fin 2), d x.1 x.2 = 2 := by
    rw [Fintype.sum_prod_type, hsum_total, hJeq]
  let f2 : Option (Fin 2) × Option (Fin 2) → ℕ := fun x => d x.1 x.2
  have cross_left_contra : ∀ i : Fin 2, d none (some i) ≠ 0 → False := by
    intro i hne
    have hge : 2 ≤ d none (some i) := by
      have h := corner_lower_bound (F := F) (e := e) σ J he_eq he_mul
        (p := none) (q := some i) hne
      simpa only [cornerLB] using h
    have hle : d none (some i) ≤ 2 := by
      have h := sum_le_total f2 (none, some i)
      rw [hsum_prod] at h
      exact h
    have hd2 : d none (some i) = 2 := le_antisymm hle hge
    have hsum_eq : ∑ x, f2 x = f2 (none, some i) := by
      rw [hsum_prod]
      change (2 : ℕ) = d none (some i)
      rw [hd2]
    have hzero : ∀ p q : Option (Fin 2), ¬ (p = none ∧ q = some i) → d p q = 0 := by
      intro p q hnS
      have hne_pair : (p, q) ≠ (none, some i) := by
        intro h
        exact hnS ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
      exact eq_zero_of_sum_eq_eq f2 (i := (none, some i)) (j := (p, q)) hne_pair hsum_eq
    have hdiag : ∀ p : Option (Fin 2), ¬ (p = none ∧ p = some i) := by
      intro p hp
      have h : (none : Option (Fin 2)) = some i := hp.1.symm.trans hp.2
      cases h
    have hsupp : ∀ p q r s : Option (Fin 2),
        (p = none ∧ q = some i) → (r = none ∧ s = some i) → q = r →
          ¬ (p = none ∧ s = some i) := by
      intro p q r s hpq hrs hqr hps
      have h : (some i : Option (Fin 2)) = none := by
        calc some i = q := hpq.2.symm
          _ = r := hqr
          _ = none := hrs.1
      cases h
    exact mixed_contra (F := F) σ π hπσ hker hnot2
      (fun p q => p = none ∧ q = some i) hzero hdiag hsupp
  have cross_right_contra : ∀ i : Fin 2, d (some i) none ≠ 0 → False := by
    intro i hne
    have hge : 2 ≤ d (some i) none := by
      have h := corner_lower_bound (F := F) (e := e) σ J he_eq he_mul
        (p := some i) (q := none) hne
      simpa only [cornerLB] using h
    have hle : d (some i) none ≤ 2 := by
      have h := sum_le_total f2 (some i, none)
      rw [hsum_prod] at h
      exact h
    have hd2 : d (some i) none = 2 := le_antisymm hle hge
    have hsum_eq : ∑ x, f2 x = f2 (some i, none) := by
      rw [hsum_prod]
      change (2 : ℕ) = d (some i) none
      rw [hd2]
    have hzero : ∀ p q : Option (Fin 2), ¬ (p = some i ∧ q = none) → d p q = 0 := by
      intro p q hnS
      have hne_pair : (p, q) ≠ (some i, none) := by
        intro h
        exact hnS ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
      exact eq_zero_of_sum_eq_eq f2 (i := (some i, none)) (j := (p, q)) hne_pair hsum_eq
    have hdiag : ∀ p : Option (Fin 2), ¬ (p = some i ∧ p = none) := by
      intro p hp
      have h : (some i : Option (Fin 2)) = none := hp.1.symm.trans hp.2
      cases h
    have hsupp : ∀ p q r s : Option (Fin 2),
        (p = some i ∧ q = none) → (r = some i ∧ s = none) → q = r →
          ¬ (p = some i ∧ s = none) := by
      intro p q r s hpq hrs hqr hps
      have h : (none : Option (Fin 2)) = some i := by
        calc none = q := hpq.2.symm
          _ = r := hqr
          _ = some i := hrs.1
      cases h
    exact mixed_contra (F := F) σ π hπσ hker hnot2
      (fun p q => p = some i ∧ q = none) hzero hdiag hsupp
  have hleft0 : ∀ i : Fin 2, d none (some i) = 0 := by
    intro i
    by_contra h
    exact cross_left_contra i h
  have hright0 : ∀ i : Fin 2, d (some i) none = 0 := by
    intro i
    by_contra h
    exact cross_right_contra i h
  have hnn0 : d none none = 0 := by
    exact corner_eq_zero_of_lower_bound_gt (n := 2) (lb := 4) (f := f2)
      hsum_prod (by norm_num) (i := (none, none))
      (fun hne => by
        have h := corner_lower_bound (F := F) (e := e) σ J he_eq he_mul
          (p := none) (q := none) hne
        simpa only [cornerLB] using h)
  by_cases hdiag_ex : ∃ i : Fin 2, d (some i) (some i) ≠ 0
  · obtain ⟨i, hdi⟩ := hdiag_ex
    have hge1 : 1 ≤ d (some i) (some i) := by
      have h := corner_lower_bound (F := F) (e := e) σ J he_eq he_mul
        (p := some i) (q := some i) hdi
      simpa only [cornerLB] using h
    have hle2 : d (some i) (some i) ≤ 2 := by
      have h := sum_le_total f2 (some i, some i)
      rw [hsum_prod] at h
      exact h
    by_cases hD2 : d (some i) (some i) = 2
    · have hsum_eqD : ∑ x, f2 x = f2 (some i, some i) := by
        rw [hsum_prod]
        change (2 : ℕ) = d (some i) (some i)
        rw [hD2]
      have hzero_other : ∀ p q : Option (Fin 2),
          (p, q) ≠ (some i, some i) → d p q = 0 := by
        intro p q hne
        exact eq_zero_of_sum_eq_eq f2 (i := (some i, some i)) (j := (p, q)) hne hsum_eqD
      have hJcorner : ∀ x ∈ J, e (some i) * x * e (some i) = x := by
        intro x hx
        let xJ : idealSubmoduleF (F := F) J := ⟨x, hx⟩
        have hSz := eq_sum_surviving_peirceComponents (F := F) (e := e) he_mul he_sum
          (S := fun p q => p = some i ∧ q = some i)
          (by
            intro p q hS
            apply hzero_other p q
            intro h
            exact hS ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩) xJ
        have hsum_eval :
            (∑ p : Option (Fin 2), ∑ q : Option (Fin 2),
              if p = some i ∧ q = some i then
                ((peirceComponent (F := F) e J he_mul p q xJ :
                  peirceSub (F := F) e J p q) : A)
              else 0) =
            ((peirceComponent (F := F) e J he_mul (some i) (some i) xJ :
              peirceSub (F := F) e J (some i) (some i)) : A) := by
          rw [Finset.sum_eq_single (some i)]
          · rw [Finset.sum_eq_single (some i)]
            · rw [if_pos ⟨rfl, rfl⟩]
            · intro q _ hq
              rw [if_neg]
              intro hpair
              exact hq hpair.2
            · intro hi
              exact absurd (Finset.mem_univ _) hi
          · intro p _ hp
            apply Finset.sum_eq_zero
            intro q _
            rw [if_neg]
            intro hpair
            exact hp hpair.1
          · intro hi
            exact absurd (Finset.mem_univ _) hi
        have hxe : x = e (some i) * x * e (some i) := by
          change (xJ : A) = e (some i) * x * e (some i)
          rw [hSz, hsum_eval]
          rfl
        exact hxe.symm
      have hJ2ne : J ^ 2 ≠ J := by
        apply ideal_pow_two_ne_self_of_finrank_pos (F := F) J hJnil
        rw [hJeq]
        norm_num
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
      exact fieldBlock_loop_contra (F := F) σ π hπσ hker hzpd i hzJ
        (hJcorner z hzJ) hz2
    · have hD1 : d (some i) (some i) = 1 := by
        have hle1 : d (some i) (some i) ≤ 1 := by
          by_contra hle
          have h2 : 2 ≤ d (some i) (some i) :=
            Nat.succ_le_of_lt (Nat.lt_of_not_le hle)
          exact hD2 (le_antisymm hle2 h2)
        exact le_antisymm hle1 hge1
      have hsum_other : ∑ x ∈ Finset.univ.erase (some i, some i), f2 x = 1 := by
        have hsplit := Finset.sum_erase_add (s := Finset.univ) (f := f2)
          (Finset.mem_univ (some i, some i))
        rw [hsum_prod] at hsplit
        change ∑ x ∈ Finset.univ.erase (some i, some i), f2 x +
          d (some i) (some i) = 2 at hsplit
        rw [hD1] at hsplit
        have h' : ∑ x ∈ Finset.univ.erase (some i, some i), f2 x + 1 = 1 + 1 := by
          rw [hsplit]
        exact Nat.add_right_cancel h'
      have hne_other : (∑ x ∈ Finset.univ.erase (some i, some i), f2 x) ≠ 0 := by
        rw [hsum_other]
        norm_num
      obtain ⟨C, hCmem, hCne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne_other
      have hCd1 : d C.1 C.2 = 1 := by
        have hleC : d C.1 C.2 ≤ 1 := by
          have h := Finset.single_le_sum (f := f2) (fun x _ => Nat.zero_le (f2 x)) hCmem
          rw [hsum_other] at h
          exact h
        have hgeC : 1 ≤ d C.1 C.2 := by
          have hlb1 : 1 ≤ cornerLB 2 C.1 C.2 := by
            cases C.1 <;> cases C.2 <;> norm_num [cornerLB]
          exact le_trans hlb1 (corner_lower_bound (F := F) (e := e) σ J he_eq he_mul hCne)
        exact le_antisymm hleC hgeC
      have hzero_except : ∀ p q : Option (Fin 2),
          (p, q) ≠ (some i, some i) → (p, q) ≠ C → d p q = 0 := by
        intro p q hpi hC
        have hsum_eqC :
            ∑ x ∈ Finset.univ.erase (some i, some i), f2 x = f2 C := by
          rw [hsum_other]
          change (1 : ℕ) = d C.1 C.2
          rw [hCd1]
        exact finset_eq_zero_of_sum_eq_of_eq f2 (a := C) (b := (p, q))
          hC hCmem (Finset.mem_erase.mpr ⟨hpi, Finset.mem_univ _⟩) hsum_eqC
      have hchain : ∀ q : Option (Fin 2), ∀ z w : A,
          z ∈ peirceSub (F := F) e J (some i) q →
          w ∈ peirceSub (F := F) e J q (some i) → z * w = 0 := by
        intro q z w hz hw
        by_cases hqi : q = some i
        · subst hqi
          exact corner_mul_eq_zero_of_finrank_one (F := F) he_mul hJnil hD1 hz hw
        · by_cases hz0 : z = 0
          · rw [hz0, zero_mul]
          · by_cases hw0 : w = 0
            · rw [hw0, mul_zero]
            · exfalso
              have hdz : d (some i) q ≠ 0 := by
                intro hzero
                exact hz0 (eq_zero_of_mem_peirceSub_of_finrank_zero (F := F) he_mul hzero hz)
              have hdw : d q (some i) ≠ 0 := by
                intro hzero
                exact hw0 (eq_zero_of_mem_peirceSub_of_finrank_zero (F := F) he_mul hzero hw)
              have hCz : (some i, q) = C := by
                by_contra hne
                exact hdz (hzero_except (some i) q
                  (by intro h; exact hqi (congrArg Prod.snd h)) hne)
              have hCw : (q, some i) = C := by
                by_contra hne
                exact hdw (hzero_except q (some i)
                  (by intro h; exact hqi (congrArg Prod.fst h)) hne)
              have hq_eq : q = some i := by
                have h1 : C.1 = some i := (congrArg Prod.fst hCz).symm
                have h2 : C.1 = q := (congrArg Prod.fst hCw).symm
                exact h2.symm.trans h1
              exact hqi hq_eq
      have hproj_zero : ∀ x y : idealSubmoduleF (F := F) J,
          e (some i) * ((x : A) * (y : A)) * e (some i) = 0 :=
        fun x y => peirce_projection_mul_eq_zero (F := F) he_mul he_sum (some i) hchain x y
      have hJ2_proj : ∀ z ∈ J * J,
          e (some i) * z * e (some i) = 0 := by
        intro z hz
        refine Submodule.mul_induction_on hz ?_ ?_
        · intro a ha b hb
          exact hproj_zero ⟨a, ha⟩ ⟨b, hb⟩
        · intro a b ha hb
          calc e (some i) * (a + b) * e (some i)
              = e (some i) * a * e (some i) + e (some i) * b * e (some i) := by
                  rw [mul_add, add_mul]
            _ = 0 := by rw [ha, hb, add_zero]
      obtain ⟨z, hzW, hz0⟩ := exists_nonzero_in_corner (F := F) (e := e) (J := J)
        (p := some i) (q := some i) (by change d (some i) (some i) ≠ 0; rw [hD1]; norm_num)
      have hz2 : z ∉ J ^ 2 := by
        rw [ideal_sq_eq_mul]
        intro hzmem
        have h0 := hJ2_proj z hzmem
        rw [hzW.2] at h0
        exact hz0 h0
      exact fieldBlock_loop_contra (F := F) σ π hπσ hker hzpd i hzW.1 hzW.2 hz2
  · push Not at hdiag_ex
    let S : Option (Fin 2) → Option (Fin 2) → Prop := fun p q =>
      ∃ a b : Fin 2, a ≠ b ∧ p = some a ∧ q = some b
    have hzero : ∀ p q : Option (Fin 2), ¬ S p q → d p q = 0 := by
      intro p q hS
      cases p with
      | none =>
        cases q with
        | none => exact hnn0
        | some j => exact hleft0 j
      | some a =>
        cases q with
        | none => exact hright0 a
        | some b =>
          by_cases hab : a = b
          · subst hab
            exact hdiag_ex a
          · exfalso
            exact hS ⟨a, b, hab, rfl, rfl⟩
    have hdiag : ∀ p : Option (Fin 2), ¬ S p p := by
      intro p hp
      rcases hp with ⟨a, b, hab, hp1, hp2⟩
      exact hab (Option.some.inj (hp1.symm.trans hp2))
    have hsupp : ∀ p q r s : Option (Fin 2), S p q → S r s → q = r → ¬ S p s := by
      intro p q r s hpq hrs hqr hps
      rcases hpq with ⟨a1, b1, hab1, hp, hq⟩
      rcases hrs with ⟨a2, b2, hab2, hr, hs⟩
      have hb1a2 : b1 = a2 := by
        have h : some b1 = some a2 := hq.symm.trans (hqr.trans hr)
        exact Option.some.inj h
      have hb2b1 : b2 ≠ b1 := by
        intro h
        exact hab2 (hb1a2.symm.trans h.symm)
      have ha1b2 : a1 = b2 := fin2_eq_of_ne_of_ne hab1 hb2b1
      rcases hps with ⟨a3, b3, hab3, hp3, hs3⟩
      have ha31 : a3 = a1 := Option.some.inj (hp3.symm.trans hp)
      have hb32 : b3 = b2 := Option.some.inj (hs3.symm.trans hs)
      apply hab3
      rw [ha31, hb32]
      exact ha1b2
    exact mixed_contra (F := F) σ π hπσ hker hnot2 S hzero hdiag hsupp

lemma block_t1_false
    {A : Type u} [Ring A] [Algebra F A] [FiniteDimensional F A]
    (σ : BlockQuot F 1 →ₐ[F] A) (π : A →ₐ[F] BlockQuot F 1)
    (hπσ : ∀ b, π (σ b) = b)
    (hker : RingHom.ker (π : A →+* BlockQuot F 1) = Ring.jacobson A)
    (hzpd : IsZPDAlgebra (K := F) (A := A))
    (hnot2 : ¬ IsTwoSidedZPDAlgebra (K := F) (A := A))
    (hJeq : Module.finrank F (idealSubmoduleF (F := F) (Ring.jacobson A)) + (4 + 1) = 8) : False := by
  classical
  let J : Ideal A := Ring.jacobson A
  let e : Option (Fin 1) → A := fun o => σ (blockComp (F := F) 1 o)
  have he_eq : ∀ o : Option (Fin 1), e o = σ (blockComp (F := F) 1 o) := fun _ => rfl
  have he_mul : ∀ p q : Option (Fin 1), e p * e q = if p = q then e p else 0 := by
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
  have hlift : ZpdPaper.IsSemisimpleLift F A σ.range J :=
    isSemisimpleLift_of_section (F := F) σ π hπσ hker
  let d : Option (Fin 1) → Option (Fin 1) → ℕ := fun p q =>
    Module.finrank F (peirceSub (F := F) e J p q)
  have hsum_total :
      ∑ p : Option (Fin 1), ∑ q : Option (Fin 1), d p q =
        Module.finrank F (idealSubmoduleF (F := F) J) := by
    exact (finrank_ideal_eq_sum_peirce (F := F) e J he_mul he_sum).symm
  norm_num at hJeq
  let ow : Option (Fin 1) := some 0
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
  by_cases hDzero : d ow ow = 0
  · have hA_or_B : d none ow ≠ 0 ∨ d ow none ≠ 0 := by
      by_contra h
      push Not at h
      have hsum0 : (∑ x : Option (Fin 1) × Option (Fin 1), d x.1 x.2) = 0 := by
        -- all four corners vanish
        apply Finset.sum_eq_zero
        intro x _
        rcases x with ⟨p, q⟩
        cases p with
        | none =>
          cases q with
          | none => exact hnn0
          | some j =>
            fin_cases j
            exact h.1
        | some i =>
          fin_cases i
          cases q with
          | none => exact h.2
          | some j =>
            fin_cases j
            exact hDzero
      rw [hsum_prod] at hsum0
      norm_num at hsum0
    by_cases hA0 : d none ow = 0
    · -- support only the right cross corner
      let S : Option (Fin 1) → Option (Fin 1) → Prop := fun p q => p = ow ∧ q = none
      have hzero : ∀ p q : Option (Fin 1), ¬ S p q → d p q = 0 := by
        intro p q hS
        cases p with
        | none =>
          cases q with
          | none => exact hnn0
          | some j =>
            fin_cases j
            exact hA0
        | some i =>
          fin_cases i
          cases q with
          | none =>
            exfalso
            exact hS ⟨rfl, rfl⟩
          | some j =>
            fin_cases j
            exact hDzero
      have hdiag : ∀ p : Option (Fin 1), ¬ S p p := by
        intro p hp
        have h : ow = none := hp.1.symm.trans hp.2
        simp only [ow] at h
        cases h
      have hsupp : ∀ p q r s : Option (Fin 1), S p q → S r s → q = r → ¬ S p s := by
        intro p q r s hpq hrs hqr hps
        have h : (none : Option (Fin 1)) = ow := by
          calc none = q := hpq.2.symm
            _ = r := hqr
            _ = ow := hrs.1
        simp only [ow] at h
        cases h
      exact mixed_contra (F := F) σ π hπσ hker hnot2 S hzero hdiag hsupp
    · have hB0 : d ow none = 0 := by
        by_contra hBne
        exact hnotboth ⟨hA0, hBne⟩
      let S : Option (Fin 1) → Option (Fin 1) → Prop := fun p q => p = none ∧ q = ow
      have hzero : ∀ p q : Option (Fin 1), ¬ S p q → d p q = 0 := by
        intro p q hS
        cases p with
        | none =>
          cases q with
          | none => exact hnn0
          | some j =>
            fin_cases j
            exfalso
            exact hS ⟨rfl, rfl⟩
        | some i =>
          fin_cases i
          cases q with
          | none => exact hB0
          | some j =>
            fin_cases j
            exact hDzero
      have hdiag : ∀ p : Option (Fin 1), ¬ S p p := by
        intro p hp
        have h : (none : Option (Fin 1)) = ow := hp.1.symm.trans hp.2
        simp only [ow] at h
        cases h
      have hsupp : ∀ p q r s : Option (Fin 1), S p q → S r s → q = r → ¬ S p s := by
        intro p q r s hpq hrs hqr hps
        have h : ow = none := by
          calc ow = q := hpq.2.symm
            _ = r := hqr
            _ = none := hrs.1
        simp only [ow] at h
        cases h
      exact mixed_contra (F := F) σ π hπσ hker hnot2 S hzero hdiag hsupp
  · -- diagonal corner nonzero
    have hDge1 : 1 ≤ d ow ow := by
      have hne : d ow ow ≠ 0 := by
        intro hzero
        exact hDzero (by change d ow ow = 0; exact hzero)
      have h := corner_lower_bound (F := F) (e := e) σ J he_eq he_mul
        (p := ow) (q := ow) hne
      simpa only [cornerLB] using h
    by_cases hcross : d none ow ≠ 0 ∨ d ow none ≠ 0
    · rcases hcross with hA | hB
      · have hB0 : d ow none = 0 := by
          by_contra hBne
          exact hnotboth ⟨hA, hBne⟩
        have hDle1 : d ow ow ≤ 1 := by
          by_contra hnot
          have hDge2 : 2 ≤ d ow ow := Nat.succ_le_of_lt (Nat.lt_of_not_le hnot)
          have hA2 : 2 ≤ d none ow := by
            have h := corner_lower_bound (F := F) (e := e) σ J he_eq he_mul
              (p := none) (q := ow) hA
            simpa only [cornerLB] using h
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
                exact hz0 (eq_zero_of_mem_peirceSub_of_finrank_zero (F := F) he_mul hzero hz)
              exact hdz hB0
        have hproj_zero : ∀ x y : idealSubmoduleF (F := F) J,
            e ow * ((x : A) * (y : A)) * e ow = 0 :=
          fun x y => peirce_projection_mul_eq_zero (F := F) he_mul he_sum ow hchain x y
        have hJ2_proj : ∀ z ∈ J * J, e ow * z * e ow = 0 := by
          intro z hz
          refine Submodule.mul_induction_on hz ?_ ?_
          · intro a ha b hb
            exact hproj_zero ⟨a, ha⟩ ⟨b, hb⟩
          · intro a b ha hb
            calc e ow * (a + b) * e ow
                = e ow * a * e ow + e ow * b * e ow := by
                    rw [mul_add, add_mul]
              _ = 0 := by rw [ha, hb, add_zero]
        obtain ⟨z, hzW, hz0⟩ := exists_nonzero_in_corner (F := F) (e := e) (J := J)
          (p := ow) (q := ow) (by change d ow ow ≠ 0; rw [hD1]; norm_num)
        have hz2 : z ∉ J ^ 2 := by
          rw [ideal_sq_eq_mul]
          intro hzmem
          have h0 := hJ2_proj z hzmem
          rw [hzW.2] at h0
          exact hz0 h0
        exact fieldBlock_loop_contra (F := F) σ π hπσ hker hzpd 0 hzW.1 hzW.2 hz2
      · -- symmetric: the incoming cross corner is nonzero
        have hA0 : d none ow = 0 := by
          by_contra hAne
          exact hnotboth ⟨hAne, hB⟩
        have hDle1 : d ow ow ≤ 1 := by
          by_contra hnot
          have hDge2 : 2 ≤ d ow ow := Nat.succ_le_of_lt (Nat.lt_of_not_le hnot)
          have hB2 : 2 ≤ d ow none := by
            have h := corner_lower_bound (F := F) (e := e) σ J he_eq he_mul
              (p := ow) (q := none) hB
            simpa only [cornerLB] using h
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
                exact hw0 (eq_zero_of_mem_peirceSub_of_finrank_zero (F := F) he_mul hzero hw)
              exact hdw hA0
        have hproj_zero : ∀ x y : idealSubmoduleF (F := F) J,
            e ow * ((x : A) * (y : A)) * e ow = 0 :=
          fun x y => peirce_projection_mul_eq_zero (F := F) he_mul he_sum ow hchain x y
        have hJ2_proj : ∀ z ∈ J * J, e ow * z * e ow = 0 := by
          intro z hz
          refine Submodule.mul_induction_on hz ?_ ?_
          · intro a ha b hb
            exact hproj_zero ⟨a, ha⟩ ⟨b, hb⟩
          · intro a b ha hb
            calc e ow * (a + b) * e ow
                = e ow * a * e ow + e ow * b * e ow := by
                    rw [mul_add, add_mul]
              _ = 0 := by rw [ha, hb, add_zero]
        obtain ⟨z, hzW, hz0⟩ := exists_nonzero_in_corner (F := F) (e := e) (J := J)
          (p := ow) (q := ow) (by change d ow ow ≠ 0; rw [hD1]; norm_num)
        have hz2 : z ∉ J ^ 2 := by
          rw [ideal_sq_eq_mul]
          intro hzmem
          have h0 := hJ2_proj z hzmem
          rw [hzW.2] at h0
          exact hz0 h0
        exact fieldBlock_loop_contra (F := F) σ π hπσ hker hzpd 0 hzW.1 hzW.2 hz2
    · push Not at hcross
      have hA0 : d none ow = 0 := hcross.1
      have hB0 : d ow none = 0 := hcross.2
      -- J is supported only on the diagonal field corner
      have hJcorner : ∀ x ∈ J, e ow * x * e ow = x := by
        intro x hx
        let xJ : idealSubmoduleF (F := F) J := ⟨x, hx⟩
        have hSz := eq_sum_surviving_peirceComponents (F := F) (e := e) he_mul he_sum
          (S := fun p q => p = ow ∧ q = ow)
          (by
            intro p q hS
            by_contra hpq
            apply hS
            cases p with
            | none =>
              cases q with
              | none => exact absurd hnn0 hpq
              | some j =>
                fin_cases j
                exact absurd hA0 hpq
            | some i =>
              fin_cases i
              cases q with
              | none => exact absurd hB0 hpq
              | some j =>
                fin_cases j
                exact ⟨rfl, rfl⟩) xJ
        have hsum_eval :
            (∑ p : Option (Fin 1), ∑ q : Option (Fin 1),
              if p = ow ∧ q = ow then
                ((peirceComponent (F := F) e J he_mul p q xJ :
                  peirceSub (F := F) e J p q) : A)
              else 0) =
            ((peirceComponent (F := F) e J he_mul ow ow xJ :
              peirceSub (F := F) e J ow ow) : A) := by
          rw [Finset.sum_eq_single ow]
          · rw [Finset.sum_eq_single ow]
            · rw [if_pos ⟨rfl, rfl⟩]
            · intro q _ hq
              rw [if_neg]
              intro hpair
              exact hq hpair.2
            · intro hi
              exact absurd (Finset.mem_univ _) hi
          · intro p _ hp
            apply Finset.sum_eq_zero
            intro q _
            rw [if_neg]
            intro hpair
            exact hp hpair.1
          · intro hi
            exact absurd (Finset.mem_univ _) hi
        have hxe : x = e ow * x * e ow := by
          change (xJ : A) = e ow * x * e ow
          rw [hSz, hsum_eval]
          rfl
        exact hxe.symm
      have hJ2ne : J ^ 2 ≠ J := by
        apply ideal_pow_two_ne_self_of_finrank_pos (F := F) J hJnil
        rw [hJeq]
        norm_num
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
      exact fieldBlock_loop_contra (F := F) σ π hπσ hker hzpd 0 hzJ
        (hJcorner z hzJ) hz2

lemma block_high_t_false
    {A : Type u} [Ring A] [Algebra F A] [FiniteDimensional F A] {t : ℕ}
    (σ : BlockQuot F t →ₐ[F] A) (π : A →ₐ[F] BlockQuot F t)
    (hπσ : ∀ b, π (σ b) = b)
    (hker : RingHom.ker (π : A →+* BlockQuot F t) = Ring.jacobson A)
    (hzpd : IsZPDAlgebra (K := F) (A := A))
    (hnot2 : ¬ IsTwoSidedZPDAlgebra (K := F) (A := A))
    (hJeq : Module.finrank F (idealSubmoduleF (F := F) (Ring.jacobson A)) + (4 + t) = 8)
    (ht1 : 1 ≤ t) (ht4 : t ≤ 4) : False := by
  interval_cases t
  · exact block_t1_false (F := F) σ π hπσ hker hzpd hnot2 hJeq
  · exact block_t2_false (F := F) σ π hπσ hker hzpd hnot2 hJeq
  · exact block_t3_false (F := F) σ π hπσ hker hzpd hnot2 hJeq
  · exact block_t4_false (F := F) σ π hπσ hker hzpd hnot2 hJeq

end

end Dim8BlocksHigh
end Zpd
