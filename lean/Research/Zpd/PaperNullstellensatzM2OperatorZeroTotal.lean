import Research.Zpd.PaperNullstellensatzM2OperatorFactorization
import Research.Zpd.PaperNullstellensatzM2HalfDetected

/-!
# Finite-relation operators close the zero-total source case

A finite-relation operator is compatible with matrix similarity. On a
staircase pencil its source and target evaluations lie on one matrix-unit
line, so every detected allowed partition gives an eigenvalue of the same
operator. Permutation similarities identify these eigenvalues even when the
partitions have different positive cardinalities. The empty partition is
handled separately by the existing nonzero-total theorem; in the zero-total
case it is undetected.

The sole remaining premise is `PmEvaluationRelation`. Ordinary zero-locus
inclusion is not claimed to imply that premise.
-/

open scoped BigOperators
open Classical

namespace Zpd.PaperM2.OperatorFactorization

open Zpd.PaperM2.PartitionKernel
open Zpd.PaperM2.StaircasePencil

universe u v

variable {F : Type u} [Field F]

/-- Conjugation of an ordered product, with the two inverse identities kept
explicit so that no matrix inverse API is needed. -/
lemma wordProd_conj {A : Type v} [Monoid A] (P Q : A)
    (hPQ : P * Q = 1) (hQP : Q * P = 1) (m : ℕ) (x : Fin m → A) :
    P * Zpd.PaperM2.wordProd m x * Q =
      Zpd.PaperM2.wordProd m (fun i => P * x i * Q) := by
  induction m with
  | zero =>
      simpa only [Zpd.PaperM2.wordProd, List.ofFn_zero, List.prod_nil,
        mul_one] using hPQ
  | succ n ih =>
      rw [Zpd.PaperM2.wordProd_succ, Zpd.PaperM2.wordProd_succ]
      calc
        P * (x 0 * Zpd.PaperM2.wordProd n (fun i => x i.succ)) * Q =
            (P * x 0 * Q) *
              (P * Zpd.PaperM2.wordProd n (fun i => x i.succ) * Q) := by
                simp only [mul_assoc]
                rw [← mul_assoc Q P
                  ((Zpd.PaperM2.wordProd n (fun i => x i.succ)) * Q), hQP, one_mul]
        _ = (P * x 0 * Q) *
              Zpd.PaperM2.wordProd n (fun i => P * x i.succ * Q) := by
                rw [ih]

/-- Matrix-polynomial evaluation commutes with similarity. -/
lemma evalPm_conj {m d : ℕ} (f : Equiv.Perm (Fin m) → F)
    (P Q : Matrix (Fin d) (Fin d) F)
    (hPQ : P * Q = 1) (hQP : Q * P = 1)
    (x : Fin m → Matrix (Fin d) (Fin d) F) :
    P * Zpd.PaperM2.evalPm F m d f x * Q =
      Zpd.PaperM2.evalPm F m d f (fun i => P * x i * Q) := by
  unfold Zpd.PaperM2.evalPm
  calc
    P * (∑ σ : Equiv.Perm (Fin m), f σ •
        Zpd.PaperM2.wordEvalPm F m d σ x) * Q =
        ∑ σ : Equiv.Perm (Fin m), f σ •
          (P * Zpd.PaperM2.wordEvalPm F m d σ x * Q) := by
            simp only [Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul,
              Matrix.smul_mul]
    _ = ∑ σ : Equiv.Perm (Fin m), f σ •
        Zpd.PaperM2.wordEvalPm F m d σ (fun i => P * x i * Q) := by
          apply Finset.sum_congr rfl
          intro σ _hσ
          unfold Zpd.PaperM2.wordEvalPm
          rw [wordProd_conj P Q hPQ hQP]

/-- The two inverse identities for a permutation matrix and its inverse. -/
lemma permMatrix_mul_inv {d : ℕ} (e : Equiv.Perm (Fin d)) :
    e.permMatrix F * (e⁻¹).permMatrix F = 1 ∧
      (e⁻¹).permMatrix F * e.permMatrix F = 1 := by
  constructor
  · have h := Matrix.permMatrix_mul (R := F) e⁻¹ e
    rw [inv_mul_cancel, Matrix.permMatrix_one] at h
    exact h.symm
  · have h := Matrix.permMatrix_mul (R := F) e e⁻¹
    rw [mul_inv_cancel, Matrix.permMatrix_one] at h
    exact h.symm

/-- A linear factorization of matrix evaluations is similarity-equivariant on
source evaluation values. -/
lemma map_evalPm_conj {m d : ℕ} {f g : Equiv.Perm (Fin m) → F}
    (T : Matrix (Fin d) (Fin d) F →ₗ[F] Matrix (Fin d) (Fin d) F)
    (hT : ∀ x, Zpd.PaperM2.evalPm F m d g x =
      T (Zpd.PaperM2.evalPm F m d f x))
    (e : Equiv.Perm (Fin d)) (x : Fin m → Matrix (Fin d) (Fin d) F) :
    T (e.permMatrix F * Zpd.PaperM2.evalPm F m d f x *
      (e⁻¹).permMatrix F) =
      e.permMatrix F * T (Zpd.PaperM2.evalPm F m d f x) *
        (e⁻¹).permMatrix F := by
  obtain ⟨hPQ, hQP⟩ := permMatrix_mul_inv (F := F) e
  calc
    T (e.permMatrix F * Zpd.PaperM2.evalPm F m d f x *
        (e⁻¹).permMatrix F) =
        T (Zpd.PaperM2.evalPm F m d f
          (fun i => e.permMatrix F * x i * (e⁻¹).permMatrix F)) := by
            rw [evalPm_conj f _ _ hPQ hQP]
    _ = Zpd.PaperM2.evalPm F m d g
          (fun i => e.permMatrix F * x i * (e⁻¹).permMatrix F) :=
            (hT _).symm
    _ = e.permMatrix F * Zpd.PaperM2.evalPm F m d g x *
        (e⁻¹).permMatrix F := by
          rw [evalPm_conj g _ _ hPQ hQP]
    _ = e.permMatrix F * T (Zpd.PaperM2.evalPm F m d f x) *
        (e⁻¹).permMatrix F := by rw [hT x]

/-- Similarity by a permutation matrix acts contravariantly on the indices of
an elementary matrix. -/
lemma permMatrix_conj_mu {d : ℕ} (e : Equiv.Perm (Fin d)) (a b : Fin d) :
    e.permMatrix F * Zpd.PaperM2.mu F d a b * (e⁻¹).permMatrix F =
      Zpd.PaperM2.mu F d (e.symm a) (e.symm b) := by
  rw [Matrix.mul_assoc]
  simp only [Zpd.PaperM2.mu, Equiv.Perm.permMatrix]
  rw [PEquiv.mul_toMatrix_toPEquiv, PEquiv.toMatrix_toPEquiv_mul]
  simp only [Matrix.submatrix_submatrix, Function.id_comp, Function.comp_id]
  rw [Matrix.submatrix_single_equiv]
  rfl

/-- Swapping two nonzero staircase vertices fixes the initial vertex and
moves the final matrix-unit index. -/
lemma permMatrix_swap_mu {d : ℕ} {z i j : Fin d}
    (hzi : z ≠ i) (hzj : z ≠ j) :
    (Equiv.swap i j).permMatrix F * Zpd.PaperM2.mu F d z i *
        ((Equiv.swap i j)⁻¹).permMatrix F = Zpd.PaperM2.mu F d z j := by
  have h := permMatrix_conj_mu (F := F) (Equiv.swap i j) z i
  simpa only [Equiv.symm_swap, Equiv.swap_apply_of_ne_of_ne hzi hzj,
    Equiv.swap_apply_left] using h

/-- On one detected staircase block, the factorization operator acts as the
local partition scalar on the pencil's matrix unit. -/
lemma map_pencil_mu_eq_smul {m d : ℕ} {f g : Equiv.Perm (Fin (m + 1)) → F}
    (T : Matrix (Fin d) (Fin d) F →ₗ[F] Matrix (Fin d) (Fin d) F)
    (hT : ∀ x, Zpd.PaperM2.evalPm F (m + 1) d g x =
      T (Zpd.PaperM2.evalPm F (m + 1) d f x))
    (U : Finset (Fin (m + 1))) (hs : U.card < d) (σ : Equiv.Perm (Fin (m + 1)))
    (hσ : partSum f U σ ≠ 0) {lam : F}
    (hlam : ∀ τ, partSum g U τ = lam * partSum f U τ) :
    T (Zpd.PaperM2.mu F d (zeroIdx U hs) (cardIdx U hs)) =
      lam • Zpd.PaperM2.mu F d (zeroIdx U hs) (cardIdx U hs) := by
  have he := hT (unitPoint F U σ hs)
  rw [evalPm_unitPoint, evalPm_unitPoint, map_smul, hlam σ] at he
  have he' : partSum f U σ •
      T (Zpd.PaperM2.mu F d (zeroIdx U hs) (cardIdx U hs)) =
      partSum f U σ •
        (lam • Zpd.PaperM2.mu F d (zeroIdx U hs) (cardIdx U hs)) := by
    calc
      partSum f U σ • T (Zpd.PaperM2.mu F d (zeroIdx U hs) (cardIdx U hs)) =
          (lam * partSum f U σ) •
            Zpd.PaperM2.mu F d (zeroIdx U hs) (cardIdx U hs) := he.symm
      _ = (partSum f U σ * lam) •
            Zpd.PaperM2.mu F d (zeroIdx U hs) (cardIdx U hs) := by
              rw [mul_comm]
      _ = partSum f U σ •
            (lam • Zpd.PaperM2.mu F d (zeroIdx U hs) (cardIdx U hs)) := by
              rw [smul_smul]
  exact smul_right_injective _ hσ he'

/-- In the zero-total case every detected partition has positive cardinality:
the unique empty block sum is exactly the coefficient total. -/
lemma card_ne_zero_of_detected_of_sum_eq_zero {m : ℕ}
    {f : Equiv.Perm (Fin m) → F} {U : Finset (Fin m)}
    (hU : Detected f U) (hf : (∑ σ, f σ) = 0) : U.card ≠ 0 := by
  obtain ⟨σ, hσ⟩ := hU
  intro hcard
  have hUe : U = ∅ := Finset.card_eq_zero.mp hcard
  subst U
  rw [partSum_empty] at hσ
  exact hσ hf

/-- The initial staircase vertex differs from every final vertex of positive
cardinality, independently of the proof of the cardinality bound. -/
lemma zeroIdx_ne_cardIdx_of_card_ne_zero {m d : ℕ}
    (U : Finset (Fin m)) (hs : U.card < d)
    (V : Finset (Fin m)) (ht : V.card < d) (hV : V.card ≠ 0) :
    zeroIdx U hs ≠ cardIdx V ht := by
  intro h
  have hv := congrArg Fin.val h
  change (0 : ℕ) = V.card at hv
  exact hV hv.symm

/-- All detected allowed partition scalars coincide in the zero-total case.
A permutation similarity moves one positive-cardinality pencil direction to
the other while fixing the initial staircase vertex. -/
lemma lam_eq_of_detected_of_map_evalPm {m d : ℕ}
    {f g : Equiv.Perm (Fin (m + 1)) → F}
    (T : Matrix (Fin d) (Fin d) F →ₗ[F] Matrix (Fin d) (Fin d) F)
    (hT : ∀ x, Zpd.PaperM2.evalPm F (m + 1) d g x =
      T (Zpd.PaperM2.evalPm F (m + 1) d f x))
    {U V : Finset (Fin (m + 1))} (hs : U.card < d) (ht : V.card < d)
    {lamU lamV : F}
    (hU : ∀ σ, partSum g U σ = lamU * partSum f U σ)
    (hV : ∀ σ, partSum g V σ = lamV * partSum f V σ)
    (hUdet : Detected f U) (hVdet : Detected f V)
    (hf : (∑ σ, f σ) = 0) : lamU = lamV := by
  obtain ⟨σ, hσ⟩ := hUdet
  obtain ⟨τ, hτ⟩ := hVdet
  have hUmu := map_pencil_mu_eq_smul T hT U hs σ hσ hU
  have hVmu := map_pencil_mu_eq_smul T hT V ht τ hτ hV
  have hUcard : U.card ≠ 0 :=
    card_ne_zero_of_detected_of_sum_eq_zero ⟨σ, hσ⟩ hf
  have hVcard : V.card ≠ 0 :=
    card_ne_zero_of_detected_of_sum_eq_zero ⟨τ, hτ⟩ hf
  have hzi : zeroIdx U hs ≠ cardIdx U hs :=
    zeroIdx_ne_cardIdx_of_card_ne_zero U hs U hs hUcard
  have hzj : zeroIdx U hs ≠ cardIdx V ht :=
    zeroIdx_ne_cardIdx_of_card_ne_zero U hs V ht hVcard
  have hswap := permMatrix_swap_mu (F := F) hzi hzj
  have he := map_evalPm_conj T hT
    (Equiv.swap (cardIdx U hs) (cardIdx V ht)) (unitPoint F U σ hs)
  simp only [evalPm_unitPoint, map_smul, Matrix.mul_smul, Matrix.smul_mul,
    hUmu, hswap, smul_smul] at he
  rw [← smul_smul] at he
  have hTV : T (Zpd.PaperM2.mu F d (zeroIdx U hs) (cardIdx V ht)) =
      lamU • Zpd.PaperM2.mu F d (zeroIdx U hs) (cardIdx V ht) :=
    smul_right_injective _ hσ he
  have hzero : zeroIdx U hs = zeroIdx V ht := by
    apply Fin.ext
    rfl
  rw [← hzero] at hVmu
  have heq : lamU • Zpd.PaperM2.mu F d (zeroIdx U hs) (cardIdx V ht) =
      lamV • Zpd.PaperM2.mu F d (zeroIdx U hs) (cardIdx V ht) :=
    hTV.symm.trans hVmu
  exact smul_left_injective F
    (Zpd.PaperM2.mu_ne_zero F (zeroIdx U hs) (cardIdx V ht)) heq

/-- **Zero-total closure under finite-relation preservation.** The ordinary
partition equations are supplied by zero-locus inclusion; the linear operator
supplied by the stronger relation premise synchronizes all their scalars. -/
theorem exists_smul_of_pmEvaluationRelation_of_sum_eq_zero {m d : ℕ}
    (hd : 2 ≤ d) (hm : 1 ≤ m) (hsource : m < 2 * d - 3)
    {f g : Equiv.Perm (Fin m) → F}
    (hP : PartitionProp f g d)
    (T : Matrix (Fin d) (Fin d) F →ₗ[F] Matrix (Fin d) (Fin d) F)
    (hT : ∀ x, Zpd.PaperM2.evalPm F m d g x =
      T (Zpd.PaperM2.evalPm F m d f x))
    (hf : (∑ σ, f σ) = 0) : ∃ lam : F, g = lam • f := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  by_cases hfzero : f = 0
  · subst f
    refine ⟨0, ?_⟩
    funext σ
    obtain ⟨U, hUcard, hUisol⟩ := singletonCover_source hd hm hsource σ
    have hUallowed : U.card < d := by omega
    obtain ⟨lamU, hU⟩ := hP U hUallowed
    have hcoeff := hU σ
    rw [partSum_of_singleton g hUisol, partSum_zero, mul_zero] at hcoeff
    simpa only [Pi.smul_apply, Pi.zero_apply, smul_eq_mul, mul_zero] using hcoeff
  · obtain ⟨V, hVcard, hVdet⟩ :=
      Zpd.PaperM2.HalfDetected.exists_detected_card_half f hfzero
    have hVallowed : V.card < d := by omega
    obtain ⟨lam0, hV⟩ := hP V hVallowed
    refine ⟨lam0, ?_⟩
    funext σ
    obtain ⟨U, hUcard, hUisol⟩ := singletonCover_source hd hm hsource σ
    have hUallowed : U.card < d := by omega
    obtain ⟨lamU, hU⟩ := hP U hUallowed
    have hcoeff := hU σ
    rw [partSum_of_singleton g hUisol, partSum_of_singleton f hUisol] at hcoeff
    by_cases hσ : f σ = 0
    · rw [hσ, mul_zero] at hcoeff
      simpa only [Pi.smul_apply, smul_eq_mul, hσ, mul_zero] using hcoeff
    · have hUdet : Detected f U := detected_of_isolates hUisol hσ
      have hlam : lam0 = lamU := lam_eq_of_detected_of_map_evalPm
        T hT hVallowed hUallowed hV hU hVdet hUdet hf
      rw [← hlam] at hcoeff
      simpa only [Pi.smul_apply, smul_eq_mul] using hcoeff

/-- Finite-relation preservation gives the corrected coefficient-level source
conclusion throughout the source range. Degree zero uses the direct large
partition case; nonzero totals use the existing closure; zero totals use the
new similarity synchronization. -/
theorem exists_smul_of_pmEvaluationRelation {m d : ℕ}
    (hd : 2 ≤ d) (hsource : m < 2 * d - 3)
    {f g : Equiv.Perm (Fin m) → F} (h : PmEvaluationRelation (d := d) f g) :
    ∃ lam : F, g = lam • f := by
  have hZ : Zpd.PaperM2.ZPm F m d f ⊆ Zpd.PaperM2.ZPm F m d g :=
    pmEvaluationRelation_zeroLocus h
  have hP : PartitionProp f g d :=
    Zpd.PaperM2.StaircasePencil.partitionProp_of_zeroLocus f g hZ
  by_cases hm : 1 ≤ m
  · by_cases hf : (∑ σ, f σ) = 0
    · obtain ⟨T, hT⟩ := (pmEvaluationRelation_iff_exists_linearMap f g).mp h
      exact exists_smul_of_pmEvaluationRelation_of_sum_eq_zero
        hd hm hsource hP T hT hf
    · exact Zpd.PaperM2.StaircasePencil.exists_smul_of_partitionProp_of_sum_f_ne_zero
        f g hd hm hsource hP hf
  · exact partitionProp_of_le hd (by omega) hP

/-- Scalar multiplication of coefficients acts as scalar multiplication on every
matrix evaluation. -/
lemma evalPm_smul {m d : ℕ} (c : F) (f : Equiv.Perm (Fin m) → F)
    (x : Fin m → Matrix (Fin d) (Fin d) F) :
    Zpd.PaperM2.evalPm F m d (c • f) x =
      c • Zpd.PaperM2.evalPm F m d f x := by
  unfold Zpd.PaperM2.evalPm
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro σ _hσ
  rw [Pi.smul_apply, smul_eq_mul, smul_smul]

/-- Scalar proportionality supplies a particularly simple finite-relation
operator, namely scalar multiplication on the matrix algebra. -/
theorem pmEvaluationRelation_of_smul {m d : ℕ}
    {f g : Equiv.Perm (Fin m) → F} (lam : F) (h : g = lam • f) :
    PmEvaluationRelation (d := d) f g := by
  apply evaluationRelation_of_exists_linearMap
  refine ⟨lam • LinearMap.id, ?_⟩
  intro x
  rw [h, evalPm_smul]
  rfl

/-- Nonzero source totals give an unconditional finite-relation upgrade in the
source range; this is not inferred from pointwise inclusion alone in the
remaining zero-total case. -/
theorem pmEvaluationRelation_of_zeroLocus_of_sum_f_ne_zero {m d : ℕ}
    (hd : 2 ≤ d) (hm : 1 ≤ m) (hsource : m < 2 * d - 3)
    {f g : Equiv.Perm (Fin m) → F}
    (hZ : Zpd.PaperM2.ZPm F m d f ⊆ Zpd.PaperM2.ZPm F m d g)
    (hf : (∑ σ, f σ) ≠ 0) : PmEvaluationRelation (d := d) f g := by
  have hP : PartitionProp f g d :=
    Zpd.PaperM2.StaircasePencil.partitionProp_of_zeroLocus f g hZ
  obtain ⟨lam, hlam⟩ :=
    Zpd.PaperM2.StaircasePencil.exists_smul_of_partitionProp_of_sum_f_ne_zero
      f g hd hm hsource hP hf
  exact pmEvaluationRelation_of_smul lam hlam

/-- The already proved matrix-size-at-most-six source region also gives the
finite-relation upgrade unconditionally. -/
theorem pmEvaluationRelation_of_zeroLocus_of_le_six {d m : ℕ}
    (hd6 : d ≤ 6) (hd : 2 ≤ d) (hsource : m < 2 * d - 3)
    {f g : Equiv.Perm (Fin m) → F}
    (hZ : Zpd.PaperM2.ZPm F m d f ⊆ Zpd.PaperM2.ZPm F m d g) :
    PmEvaluationRelation (d := d) f g := by
  obtain ⟨lam, hlam⟩ :=
    Zpd.PaperM2.Integration.paper_thm_source_of_le_six d m hd6 hd hsource f g hZ
  exact pmEvaluationRelation_of_smul lam hlam

/-- Only the zero-total finite-relation upgrade remains necessary. The other
branches are discharged directly from the ordinary staircase equations. -/
theorem paper_thm_source_statement_of_zeroTotalPmEvaluationUpgrade {d m : ℕ}
    (hupgrade : ∀ f g : Equiv.Perm (Fin m) → F,
      Zpd.PaperM2.ZPm F m d f ⊆ Zpd.PaperM2.ZPm F m d g →
        (∑ σ, f σ) = 0 → PmEvaluationRelation (d := d) f g) :
    Zpd.PaperM2.paper_thm_source_statement F d m := by
  intro hd hsource f g hZ
  have hP : PartitionProp f g d :=
    Zpd.PaperM2.StaircasePencil.partitionProp_of_zeroLocus f g hZ
  by_cases hm : 1 ≤ m
  · by_cases hf : (∑ σ, f σ) = 0
    · exact exists_smul_of_pmEvaluationRelation hd hsource (hupgrade f g hZ hf)
    · exact Zpd.PaperM2.StaircasePencil.exists_smul_of_partitionProp_of_sum_f_ne_zero
        f g hd hm hsource hP hf
  · exact partitionProp_of_le hd (by omega) hP

/-- The corrected source statement is exactly equivalent to its zero-total
finite-relation upgrade. No nonzero-total or additional existence premise is
needed in either direction. -/
theorem paper_thm_source_statement_iff_zeroTotalPmEvaluationUpgrade {d m : ℕ}
    (hd : 2 ≤ d) (hsource : m < 2 * d - 3) :
    Zpd.PaperM2.paper_thm_source_statement F d m ↔
      ∀ f g : Equiv.Perm (Fin m) → F,
        Zpd.PaperM2.ZPm F m d f ⊆ Zpd.PaperM2.ZPm F m d g →
          (∑ σ, f σ) = 0 → PmEvaluationRelation (d := d) f g := by
  constructor
  · intro h f g hZ _hf
    obtain ⟨lam, hlam⟩ := h hd hsource f g hZ
    exact pmEvaluationRelation_of_smul lam hlam
  · exact paper_thm_source_statement_of_zeroTotalPmEvaluationUpgrade

/-- The all-cases operator premise also suffices, but is stronger than the
zero-total-only premise used above. -/
theorem paper_thm_source_statement_of_pmEvaluationUpgrade {d m : ℕ}
    (hupgrade : ∀ f g : Equiv.Perm (Fin m) → F,
      Zpd.PaperM2.ZPm F m d f ⊆ Zpd.PaperM2.ZPm F m d g →
        PmEvaluationRelation (d := d) f g) :
    Zpd.PaperM2.paper_thm_source_statement F d m := by
  intro hd hsource f g hZ
  exact exists_smul_of_pmEvaluationRelation hd hsource (hupgrade f g hZ)

/-- In the source range, finite-relation preservation is an exact reformulation
of the corrected source conclusion, not an extra existence conclusion. -/
theorem paper_thm_source_statement_iff_pmEvaluationUpgrade {d m : ℕ}
    (hd : 2 ≤ d) (hsource : m < 2 * d - 3) :
    Zpd.PaperM2.paper_thm_source_statement F d m ↔
      ∀ f g : Equiv.Perm (Fin m) → F,
        Zpd.PaperM2.ZPm F m d f ⊆ Zpd.PaperM2.ZPm F m d g →
          PmEvaluationRelation (d := d) f g := by
  constructor
  · intro h f g hZ
    obtain ⟨lam, hlam⟩ := h hd hsource f g hZ
    exact pmEvaluationRelation_of_smul lam hlam
  · exact paper_thm_source_statement_of_pmEvaluationUpgrade

end Zpd.PaperM2.OperatorFactorization
