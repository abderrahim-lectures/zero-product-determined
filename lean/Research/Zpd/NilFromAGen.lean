import Research.Zpd.NilGradedGen
import Research.Zpd.NilFormGen
import Research.Zpd.Dim7NilPure

set_option maxHeartbeats 4000000


/-!
# From a nilpotent seven-dimensional algebra to its trilinear model

This module completes `thm:nilpotent`: every nilpotent `Alg7` in the
decomposition class admits coordinates in which its multiplication is
`ZpdDim7Nil.nilMul T` for a trilinear form `T` on `K^2`; the annihilator
dimensions force `T` to be a pure tensor, and `Dim7NilFormTransport`
delivers the five explicit classes.
-/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 4000000

open Zpd.Dim7
open ZpdDim7Nil
open ZpdNilClassGen
open ZpdNilBridge
open ZpdNilBridgeGen
open ZpdNilForm
open ZpdNilFormGen

namespace ZpdNilFromAGen

variable {K : Type*} [Field K]

/-- `A² ≤ V·V + A³` when `V` is a complement of `A²`. -/
lemma A2_le_mulSub_VV_sup_A3 (A : Alg7Gen K) (V : Submodule K (V7 K))
    (hV : IsCompl (Zpd.Dim7Gen.A2 A) V) :
    Zpd.Dim7Gen.A2 A ≤ mulSub A V V ⊔ Zpd.Dim7Gen.apow A 2 := by
  have htop : Zpd.Dim7Gen.A2 A = mulSub A ⊤ ⊤ := by
    rw [Zpd.Dim7Gen.A2_eq]
    exact (mulSub_top_eq_powStep A ⊤).symm
  have hVpart : mulSub A V ⊤ ≤ mulSub A V V ⊔ Zpd.Dim7Gen.apow A 2 := by
    have htop2 : (⊤ : Submodule K (V7 K)) = V ⊔ Zpd.Dim7Gen.A2 A := by
      rw [sup_comm]
      exact hV.sup_eq_top.symm
    have h2 : mulSub A V (Zpd.Dim7Gen.A2 A) ≤ Zpd.Dim7Gen.apow A 2 := by
      calc mulSub A V (Zpd.Dim7Gen.A2 A) ≤ mulSub A ⊤ (Zpd.Dim7Gen.A2 A) := mulSub_mono A le_top le_rfl
        _ = Zpd.Dim7Gen.apow A 2 := mulSub_top_right_eq_apow A 1
    calc mulSub A V ⊤ = mulSub A V (V ⊔ Zpd.Dim7Gen.A2 A) := by rw [htop2]
      _ = mulSub A V V ⊔ mulSub A V (Zpd.Dim7Gen.A2 A) := mulSub_sup_right A V V (Zpd.Dim7Gen.A2 A)
      _ ≤ mulSub A V V ⊔ Zpd.Dim7Gen.apow A 2 := sup_le le_sup_left (le_trans h2 le_sup_right)
  calc Zpd.Dim7Gen.A2 A = mulSub A ⊤ ⊤ := htop
    _ = mulSub A (Zpd.Dim7Gen.A2 A ⊔ V) ⊤ :=
        (congrArg (fun S => mulSub A S ⊤) hV.sup_eq_top).symm
    _ = mulSub A (Zpd.Dim7Gen.A2 A) ⊤ ⊔ mulSub A V ⊤ := mulSub_sup_left A (Zpd.Dim7Gen.A2 A) V ⊤
    _ = Zpd.Dim7Gen.apow A 2 ⊔ mulSub A V ⊤ := by
        rw [show mulSub A (Zpd.Dim7Gen.A2 A) ⊤ = Zpd.Dim7Gen.apow A 2 from (apow_succ_mulSub A 1).symm]
    _ ≤ mulSub A V V ⊔ Zpd.Dim7Gen.apow A 2 := sup_le le_sup_right hVpart

/-- The linear map `B2 K → Zpd.Dim7Gen.A2 A` sending the `(i,j)`-coordinate vector to
the product `v_i * v_j`, for a chosen pair of generators `v : Fin 2 → V7 K`. -/
noncomputable def betaA2 (A : Alg7Gen K) (v : Fin 2 → V7 K) : B2 K →ₗ[K] Zpd.Dim7Gen.A2 A :=
  (Pi.basisFun K (Fin 2 × Fin 2)).constr K
    (fun p : Fin 2 × Fin 2 =>
      (⟨A.mul (v p.1) (v p.2), Zpd.Dim7Gen.mul_mem_A2 A _ _⟩ : Zpd.Dim7Gen.A2 A))

lemma betaA2_apply (A : Alg7Gen K) (v : Fin 2 → V7 K) (B : B2 K) :
    betaA2 A v B =
      ∑ p : Fin 2 × Fin 2, B p • (⟨A.mul (v p.1) (v p.2), Zpd.Dim7Gen.mul_mem_A2 A _ _⟩ : Zpd.Dim7Gen.A2 A) := by
  conv_lhs => rw [← (Pi.basisFun K (Fin 2 × Fin 2)).sum_repr B]
  simp only [map_sum, map_smul, betaA2, Pi.basisFun_repr]
  apply Finset.sum_congr rfl
  intro p hp
  rw [(Pi.basisFun K (Fin 2 × Fin 2)).constr_basis]

lemma betaA2_outer (A : Alg7Gen K) (v : Fin 2 → V7 K) (a b : Fin 2) :
    betaA2 A v (outer (stdV (K := K) a) (stdV (K := K) b)) =
      (⟨A.mul (v a) (v b), Zpd.Dim7Gen.mul_mem_A2 A _ _⟩ : Zpd.Dim7Gen.A2 A) := by
  have houter : outer (stdV (K := K) a) (stdV (K := K) b) =
      (Pi.basisFun K (Fin 2 × Fin 2)) (a,b) := by
    ext p
    rcases p with ⟨i,j⟩
    fin_cases a <;> fin_cases b <;> fin_cases i <;> fin_cases j <;>
      simp [outer, stdV, Pi.basisFun_apply, v0, v1]
  rw [houter]
  simp only [betaA2]
  rw [(Pi.basisFun K (Fin 2 × Fin 2)).constr_basis]

/-- The submodule of `Zpd.Dim7Gen.A2 A` corresponding to `Zpd.Dim7Gen.A3 = Zpd.Dim7Gen.apow A 2`. -/
noncomputable def A3inA2 (A : Alg7Gen K) : Submodule K (Zpd.Dim7Gen.A2 A) :=
  (Zpd.Dim7Gen.apow A 2).comap (Zpd.Dim7Gen.A2 A).subtype

lemma finrank_A3inA2 (A : Alg7Gen K) (hA3le : Zpd.Dim7Gen.apow A 2 ≤ Zpd.Dim7Gen.A2 A) :
    Module.finrank K (A3inA2 A) = Module.finrank K (Zpd.Dim7Gen.apow A 2) := by
  apply LinearEquiv.finrank_eq
  exact
    { toFun := fun x : A3inA2 A => ⟨(x : Zpd.Dim7Gen.A2 A).1, x.2⟩
      invFun := fun x : Zpd.Dim7Gen.apow A 2 => ⟨⟨x.1, hA3le x.2⟩, x.2⟩
      map_add' := by intro x y; apply Subtype.ext; rfl
      map_smul' := by intro c x; apply Subtype.ext; rfl
      left_inv := by intro x; apply Subtype.ext; rfl
      right_inv := by intro x; apply Subtype.ext; rfl }

/-- Bilinear expansion of a product of two finite linear combinations. -/
lemma mul_sum_smul_expand (A : Alg7Gen K) (v : Fin 2 → V7 K) (cx cy : Fin 2 → K) :
    A.mul (∑ i : Fin 2, cx i • v i) (∑ j : Fin 2, cy j • v j)
      = ∑ i : Fin 2, ∑ j : Fin 2, (cx i * cy j) • A.mul (v i) (v j) := by
  change A.mulBilin (∑ i : Fin 2, cx i • v i) (∑ j : Fin 2, cy j • v j) = _
  have hxsum : A.mulBilin (∑ i : Fin 2, cx i • v i) =
      ∑ i : Fin 2, cx i • A.mulBilin (v i) := by
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [map_smul]
  have hysum : ∀ i : Fin 2, A.mulBilin (v i) (∑ j : Fin 2, cy j • v j) =
      ∑ j : Fin 2, cy j • A.mulBilin (v i) (v j) := by
    intro i
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro j hj
    rw [map_smul]
  calc
    A.mulBilin (∑ i : Fin 2, cx i • v i) (∑ j : Fin 2, cy j • v j)
        = (∑ i : Fin 2, cx i • A.mulBilin (v i)) (∑ j : Fin 2, cy j • v j) := by
          rw [hxsum]
    _ = ∑ i : Fin 2, (cx i • A.mulBilin (v i)) (∑ j : Fin 2, cy j • v j) := by
          rw [LinearMap.sum_apply]
    _ = ∑ i : Fin 2, cx i • A.mulBilin (v i) (∑ j : Fin 2, cy j • v j) := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [LinearMap.smul_apply]
    _ = ∑ i : Fin 2, cx i • ∑ j : Fin 2, cy j • A.mulBilin (v i) (v j) := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [hysum i]
    _ = ∑ i : Fin 2, ∑ j : Fin 2, (cx i * cy j) • A.mulBilin (v i) (v j) := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [Finset.smul_sum]
          apply Finset.sum_congr rfl
          intro j hj
          rw [smul_smul]

/-- Every element of `A²` is congruent modulo `A³` to a linear combination of
the four products of basis vectors of `V`. -/
lemma mulSub_VV_le_betaA2_range_val (A : Alg7Gen K) (V : Submodule K (V7 K))
    (bV : Module.Basis (Fin 2) K V) :
    mulSub A V V ≤ Submodule.map (Zpd.Dim7Gen.A2 A).subtype
      (LinearMap.range (betaA2 A (fun i => (bV i : V7 K)))) := by
  let v : Fin 2 → V7 K := fun i => (bV i : V7 K)
  rw [mulSub_eq_span, Submodule.span_le]
  rintro z ⟨x, hx, y, hy, rfl⟩
  have hx' : x = ∑ i : Fin 2, bV.repr ⟨x, hx⟩ i • v i := by
    have h := congrArg (fun q : V => (q : V7 K)) (bV.sum_repr ⟨x, hx⟩)
    simpa only [v, Submodule.coe_sum, Submodule.coe_smul_of_tower] using h.symm
  have hy' : y = ∑ j : Fin 2, bV.repr ⟨y, hy⟩ j • v j := by
    have h := congrArg (fun q : V => (q : V7 K)) (bV.sum_repr ⟨y, hy⟩)
    simpa only [v, Submodule.coe_sum, Submodule.coe_smul_of_tower] using h.symm
  let cx : Fin 2 → K := fun i => bV.repr ⟨x, hx⟩ i
  let cy : Fin 2 → K := fun j => bV.repr ⟨y, hy⟩ j
  let Bmat : B2 K := fun p => cx p.1 * cy p.2
  have hmul : A.mul x y = ∑ i : Fin 2, ∑ j : Fin 2,
      (cx i * cy j) • A.mul (v i) (v j) := by
    rw [hx', hy']
    exact mul_sum_smul_expand A v cx cy
  have hsumA2 : (⟨A.mul x y, Zpd.Dim7Gen.mul_mem_A2 A x y⟩ : Zpd.Dim7Gen.A2 A) =
      ∑ i : Fin 2, ∑ j : Fin 2,
        (cx i * cy j) • (⟨A.mul (v i) (v j), Zpd.Dim7Gen.mul_mem_A2 A (v i) (v j)⟩ : Zpd.Dim7Gen.A2 A) := by
    apply Subtype.ext
    change A.mul x y = (∑ i : Fin 2, ∑ j : Fin 2,
      (cx i * cy j) • A.mul (v i) (v j) : V7 K)
    rw [hmul]
  have hB : betaA2 A v Bmat = (⟨A.mul x y, Zpd.Dim7Gen.mul_mem_A2 A x y⟩ : Zpd.Dim7Gen.A2 A) := by
    rw [betaA2_apply, Fintype.sum_prod_type]
    change (∑ i : Fin 2, ∑ j : Fin 2,
      (cx i * cy j) • (⟨A.mul (v i) (v j), Zpd.Dim7Gen.mul_mem_A2 A (v i) (v j)⟩ : Zpd.Dim7Gen.A2 A)) = _
    exact hsumA2.symm
  refine ⟨betaA2 A v Bmat, LinearMap.mem_range_self _ _, ?_⟩
  change (Zpd.Dim7Gen.A2 A).subtype (betaA2 A v Bmat) = A.mul x y
  rw [hB]
  rfl

/-- `B2 K` has dimension four. -/
lemma finrank_B2 : Module.finrank K (B2 K) = 4 := by
  simp only [B2, Module.finrank_fintype_fun_eq_card, Fintype.card_prod,
    Fintype.card_fin]

/-- For a nilpotent `A` in the decomposition class, the four products of a
basis of a complement `V` of `A²` have range complementary to `A³` inside
`A²`, so `B2 K → A²` is injective. -/
lemma betaA2_isCompl_range (A : Alg7Gen K) (V : Submodule K (V7 K))
    (bV : Module.Basis (Fin 2) K V)
    (hA2_le : Zpd.Dim7Gen.A2 A ≤ mulSub A V V ⊔ Zpd.Dim7Gen.apow A 2)
    (hA2dim : Module.finrank K (Zpd.Dim7Gen.A2 A) = 5)
    (hA3le : Zpd.Dim7Gen.apow A 2 ≤ Zpd.Dim7Gen.A2 A)
    (hA3dim : Module.finrank K (Zpd.Dim7Gen.apow A 2) = 1) :
    Function.Injective (betaA2 A (fun i => (bV i : V7 K))) ∧
      IsCompl (A3inA2 A) (LinearMap.range (betaA2 A (fun i => (bV i : V7 K)))) := by
  let v : Fin 2 → V7 K := fun i => (bV i : V7 K)
  let S3 := A3inA2 A
  let betaQ : B2 K →ₗ[K] (Zpd.Dim7Gen.A2 A ⧸ S3) := (Submodule.mkQ S3).comp (betaA2 A v)
  have hS3fin : Module.finrank K S3 = 1 := by
    change Module.finrank K (A3inA2 A) = 1
    exact (finrank_A3inA2 A hA3le).trans hA3dim
  have hsurjQ : Function.Surjective betaQ := by
    intro q
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective S3 q
    have hxval : (x : V7 K) ∈ mulSub A V V ⊔ Zpd.Dim7Gen.apow A 2 := hA2_le x.2
    obtain ⟨m, hm, w0, hw0, hmw⟩ := Submodule.mem_sup.mp hxval
    have hmrange := mulSub_VV_le_betaA2_range_val A V bV hm
    obtain ⟨b, hb, hbval⟩ := hmrange
    have hsubval : ((x - b : Zpd.Dim7Gen.A2 A) : V7 K) = w0 := by
      change (x : V7 K) - (Zpd.Dim7Gen.A2 A).subtype b = w0
      rw [hbval, ← hmw]
      abel
    have hxsub : x - b ∈ S3 := by
      show ((x - b : Zpd.Dim7Gen.A2 A) : V7 K) ∈ Zpd.Dim7Gen.apow A 2
      rw [hsubval]
      exact hw0
    obtain ⟨B, hB⟩ := hb
    refine ⟨B, ?_⟩
    change S3.mkQ (betaA2 A v B) = S3.mkQ x
    rw [hB]
    rw [Submodule.mkQ_apply, Submodule.mkQ_apply]
    rw [Submodule.Quotient.eq]
    rw [← neg_sub x b]
    exact S3.neg_mem hxsub
  have hdom : Module.finrank K (B2 K) = 4 := finrank_B2
  have hquot : Module.finrank K (Zpd.Dim7Gen.A2 A ⧸ S3) = 4 := by
    have h := Submodule.finrank_quotient_add_finrank S3
    rw [hS3fin, hA2dim] at h
    linarith
  have hinjQ : Function.Injective betaQ := by
    have hrank := LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (K := K) (V := B2 K) (V₂ := Zpd.Dim7Gen.A2 A ⧸ S3)
      (by rw [hdom, hquot]) (f := betaQ)
    exact hrank.mpr hsurjQ
  have hinj : Function.Injective (betaA2 A v) := by
    intro B B' h
    have hq : betaQ (B - B') = 0 := by
      dsimp [betaQ]
      rw [map_sub]
      change S3.mkQ (betaA2 A v B - betaA2 A v B') = 0
      rw [h, sub_self, map_zero]
    have hq0 : betaQ (B - B') = betaQ 0 := by
      rw [hq, map_zero]
    have hzero : B - B' = 0 := hinjQ hq0
    exact sub_eq_zero.mp hzero
  have hcompl : IsCompl S3 (LinearMap.range (betaA2 A v)) := by
    constructor
    · rw [Submodule.disjoint_def]
      intro x hxS hxB
      obtain ⟨B, rfl⟩ := hxB
      have hq0 : betaQ B = 0 := by
        change S3.mkQ (betaA2 A v B) = 0
        rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        exact hxS
      have hB0 : B = 0 := hinjQ (by rw [hq0, map_zero])
      rw [hB0]
      simp only [LinearMap.map_zero]
    · rw [codisjoint_iff]
      rw [eq_top_iff]
      intro x hx
      have hxval : (x : V7 K) ∈ mulSub A V V ⊔ Zpd.Dim7Gen.apow A 2 := hA2_le x.2
      obtain ⟨m, hm, w0, hw0, hmw⟩ := Submodule.mem_sup.mp hxval
      have hmrange := mulSub_VV_le_betaA2_range_val A V bV hm
      obtain ⟨b, hb, hbval⟩ := hmrange
      have hsubval : ((x - b : Zpd.Dim7Gen.A2 A) : V7 K) = w0 := by
        change (x : V7 K) - (Zpd.Dim7Gen.A2 A).subtype b = w0
        rw [hbval, ← hmw]
        abel
      have hxsub : x - b ∈ S3 := by
        show ((x - b : Zpd.Dim7Gen.A2 A) : V7 K) ∈ Zpd.Dim7Gen.apow A 2
        rw [hsubval]
        exact hw0
      apply Submodule.mem_sup.mpr
      refine ⟨x - b, hxsub, b, hb, ?_⟩
      exact sub_add_cancel x b
  exact ⟨hinj, hcompl⟩

/-- A triple product lies in `A³`. -/
lemma triple_mem_A3 (A : Alg7Gen K) (x y z : V7 K) :
    A.mul (A.mul x y) z ∈ Zpd.Dim7Gen.apow A 2 := by
  have h := mul_mem_mulSub A (U := Zpd.Dim7Gen.A2 A) (W := ⊤) (Zpd.Dim7Gen.mul_mem_A2 A x y)
    (Submodule.mem_top : z ∈ (⊤ : Submodule K (V7 K)))
  have h' : mulSub A (Zpd.Dim7Gen.A2 A) ⊤ = Zpd.Dim7Gen.apow A 2 := by
    simpa only [Zpd.Dim7Gen.A2] using (apow_succ_mulSub A 1).symm
  rwa [h'] at h

lemma n7Basis_0 : n7Basis (K := K) 0 = (stdV (K := K) 0, ((0 : B2 K), (0 : K))) := by
  rw [n7Basis_apply]
  simp only [n7Equiv_symm_apply, ofV7, bvec]
  apply Prod.ext
  · funext p; fin_cases p <;> simp [stdV, v0]
  · apply Prod.ext
    · funext q; rcases q with ⟨a,b⟩; fin_cases a <;> fin_cases b <;> simp
    · rfl

lemma n7Basis_1 : n7Basis (K := K) 1 = (stdV (K := K) 1, ((0 : B2 K), (0 : K))) := by
  rw [n7Basis_apply]
  simp only [n7Equiv_symm_apply, ofV7, bvec]
  apply Prod.ext
  · funext p; fin_cases p <;> simp [stdV, v1]
  · apply Prod.ext
    · funext q; rcases q with ⟨a,b⟩; fin_cases a <;> fin_cases b <;> simp
    · rfl

lemma n7Basis_2 : n7Basis (K := K) 2 = (0, (outer (stdV (K := K) 0) (stdV (K := K) 0), (0 : K))) := by
  rw [n7Basis_apply]
  simp only [n7Equiv_symm_apply, ofV7, bvec]
  apply Prod.ext
  · funext p; fin_cases p <;> simp
  · apply Prod.ext
    · funext q; rcases q with ⟨a,b⟩; fin_cases a <;> fin_cases b <;> simp [outer, stdV, v0, v1]
    · rfl

lemma n7Basis_3 : n7Basis (K := K) 3 = (0, (outer (stdV (K := K) 0) (stdV (K := K) 1), (0 : K))) := by
  rw [n7Basis_apply]
  simp only [n7Equiv_symm_apply, ofV7, bvec]
  apply Prod.ext
  · funext p; fin_cases p <;> simp
  · apply Prod.ext
    · funext q; rcases q with ⟨a,b⟩; fin_cases a <;> fin_cases b <;> simp [outer, stdV, v0, v1]
    · rfl

lemma n7Basis_4 : n7Basis (K := K) 4 = (0, (outer (stdV (K := K) 1) (stdV (K := K) 0), (0 : K))) := by
  rw [n7Basis_apply]
  simp only [n7Equiv_symm_apply, ofV7, bvec]
  apply Prod.ext
  · funext p; fin_cases p <;> simp
  · apply Prod.ext
    · funext q; rcases q with ⟨a,b⟩; fin_cases a <;> fin_cases b <;> simp [outer, stdV, v0, v1]
    · rfl

lemma n7Basis_5 : n7Basis (K := K) 5 = (0, (outer (stdV (K := K) 1) (stdV (K := K) 1), (0 : K))) := by
  rw [n7Basis_apply]
  simp only [n7Equiv_symm_apply, ofV7, bvec]
  apply Prod.ext
  · funext p; fin_cases p <;> simp
  · apply Prod.ext
    · funext q; rcases q with ⟨a,b⟩; fin_cases a <;> fin_cases b <;> simp [outer, stdV, v0, v1]
    · rfl

lemma n7Basis_6 : n7Basis (K := K) 6 = (0, ((0 : B2 K), (1 : K))) := by
  rw [n7Basis_apply]
  simp only [n7Equiv_symm_apply, ofV7, bvec]
  apply Prod.ext
  · funext p; fin_cases p <;> simp
  · apply Prod.ext
    · funext q; rcases q with ⟨a,b⟩; fin_cases a <;> fin_cases b <;> simp
    · rfl

/-- Reduce a nilpotent algebra in the decomposition class to coordinates in
which multiplication is `nilMul T`, retaining the annihilator dimensions. -/
theorem exists_isNilModel_of_nilpotent (A : Alg7Gen K) (hnil : Zpd.Dim7Gen.IsNilpotentAlg A)
    (hA2dim : Module.finrank K (Zpd.Dim7Gen.A2 A) = 5)
    (hLdim : Module.finrank K (Zpd.Dim7Gen.AnnL A) = 4)
    (hRdim : Module.finrank K (Zpd.Dim7Gen.AnnR A) = 4) :
    ∃ T : V2 K →ₗ[K] V2 K →ₗ[K] V2 K →ₗ[K] K,
      ZpdNilBridgeGen.IsNilModel A T ∧
      Module.finrank K (ZpdDim7NilPure.nilAnnL T) = 4 ∧
      Module.finrank K (ZpdDim7NilPure.nilAnnR T) = 4 := by
  have hbasic := nilpotent_structure_basic A hnil hA2dim hLdim hRdim
  obtain ⟨hLle, hRle, hA3L, hA3R, hA4, hsqL, hsqR⟩ := hbasic
  have hA3dim : Module.finrank K (Zpd.Dim7Gen.apow A 2) = 1 :=
    ZpdNilStageAGen.finrank_A3_eq_one A hnil hA2dim hLdim hRdim
  obtain ⟨V, hV⟩ := Submodule.exists_isCompl (Zpd.Dim7Gen.A2 A)
  have hA3le : Zpd.Dim7Gen.apow A 2 ≤ Zpd.Dim7Gen.A2 A := le_trans hA3L hLle
  have hVdim : Module.finrank K V = 2 := by
    have h := Submodule.finrank_add_eq_of_isCompl hV
    rw [hA2dim, Zpd.Dim7Gen.finrank_V7] at h
    linarith
  let bV : Module.Basis (Fin 2) K V := Module.finBasisOfFinrankEq K V hVdim
  let v : Fin 2 → V7 K := fun i => (bV i : V7 K)
  have hA2_le : Zpd.Dim7Gen.A2 A ≤ mulSub A V V ⊔ Zpd.Dim7Gen.apow A 2 :=
    A2_le_mulSub_VV_sup_A3 A V hV
  have hcompl_beta := betaA2_isCompl_range A V bV hA2_le hA2dim hA3le hA3dim
  let S3 : Submodule K (Zpd.Dim7Gen.A2 A) := A3inA2 A
  have hS3fin : Module.finrank K S3 = 1 := by
    change Module.finrank K (A3inA2 A) = 1
    exact (finrank_A3inA2 A hA3le).trans hA3dim
  have hA3ne : Zpd.Dim7Gen.apow A 2 ≠ ⊥ := by
    intro hbot
    have h0 : Module.finrank K (Zpd.Dim7Gen.apow A 2) = 0 := by rw [hbot, finrank_bot]
    linarith
  obtain ⟨wA3, hwA3mem, hwA3ne⟩ : ∃ w : V7 K, w ∈ Zpd.Dim7Gen.apow A 2 ∧ w ≠ 0 := by
    by_contra h
    have hall : ∀ w : V7 K, w ∈ Zpd.Dim7Gen.apow A 2 → w = 0 := by
      intro w hw
      by_contra hw0
      exact h ⟨w, hw, hw0⟩
    apply hA3ne
    apply le_antisymm _ bot_le
    intro x hx
    rw [Submodule.mem_bot]
    exact hall x hx
  let wS3 : S3 := ⟨⟨wA3, hA3le hwA3mem⟩, hwA3mem⟩
  have hwS3ne : wS3 ≠ 0 := by
    intro h0
    apply hwA3ne
    have h1 := congrArg (fun z : S3 => ((z : Zpd.Dim7Gen.A2 A) : V7 K)) h0
    simpa only [wS3, Submodule.coe_zero, Prod.fst_zero, Submodule.mk_eq_zero] using h1
  have hspan_w : Submodule.span K {wA3} = Zpd.Dim7Gen.apow A 2 := by
    apply Submodule.eq_of_le_of_finrank_eq
    · rw [Submodule.span_le]
      intro x hx
      rw [Set.mem_singleton_iff] at hx
      subst hx
      exact hwA3mem
    · rw [finrank_span_singleton hwA3ne, hA3dim]
  let fS3 : K →ₗ[K] S3 := LinearMap.toSpanSingleton K S3 wS3
  have hfS3_bijective : Function.Bijective fS3 := by
    constructor
    · intro a b h
      rw [← sub_eq_zero]
      have h0 : fS3 (a - b) = 0 := by rw [map_sub, h, sub_self]
      have hvalV : ((((a - b) • wS3 : S3) : Zpd.Dim7Gen.A2 A) : V7 K) = 0 := by
        have := congrArg (fun z : S3 => ((z : Zpd.Dim7Gen.A2 A) : V7 K)) h0
        simpa only [fS3, LinearMap.toSpanSingleton_apply, map_zero, Submodule.coe_zero,
          Prod.fst_zero] using this
      have hval : (a - b) • wS3 = 0 := by
        apply Subtype.ext
        apply Subtype.ext
        exact hvalV
      rcases smul_eq_zero.mp hval with hsub | hw0
      · exact hsub
      · exact absurd hw0 hwS3ne
    · intro y
      have hmem : ((y : Zpd.Dim7Gen.A2 A) : V7 K) ∈ Submodule.span K {wA3} := by
        rw [hspan_w]
        exact y.2
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
      refine ⟨c, ?_⟩
      apply Subtype.ext
      apply Subtype.ext
      change c • wA3 = ((y : Zpd.Dim7Gen.A2 A) : V7 K)
      exact hc
  let eS3symm : K ≃ₗ[K] S3 := LinearEquiv.ofBijective fS3 hfS3_bijective
  let eS3 : S3 ≃ₗ[K] K := eS3symm.symm
  let betaImgEquiv : B2 K ≃ₗ[K] LinearMap.range (betaA2 A v) :=
    LinearEquiv.ofInjective (betaA2 A v) hcompl_beta.1
  let eA2 : (B2 K × K) ≃ₗ[K] (Zpd.Dim7Gen.A2 A) :=
    (betaImgEquiv.prodCongr eS3symm).trans
      (Submodule.prodEquivOfIsCompl (LinearMap.range (betaA2 A v)) S3
        hcompl_beta.2.symm)
  let eVA : (V × Zpd.Dim7Gen.A2 A) ≃ₗ[K] V7 K :=
    Submodule.prodEquivOfIsCompl V (Zpd.Dim7Gen.A2 A) hV.symm
  let eN7 : N7 K ≃ₗ[K] V7 K :=
    (bV.equivFun.symm.prodCongr eA2).trans eVA
  let e : V7 K ≃ₗ[K] N7 K := eN7.symm
  have heA2_apply (B : B2 K) (s : K) :
      ((eA2 (B, s) : Zpd.Dim7Gen.A2 A) : V7 K) = (betaA2 A v B : V7 K) + (eS3symm s : V7 K) := by
    simp only [eA2, LinearEquiv.trans_apply, LinearEquiv.prodCongr_apply,
      LinearEquiv.ofInjective_apply, Prod.map_apply, Prod.mk.eta]
    rw [Submodule.coe_prodEquivOfIsCompl']
    change (betaA2 A v B : V7 K) + (((eS3symm s : Zpd.Dim7Gen.A2 A) : V7 K)) = _
    rfl
  have heN7_apply (u : V2 K) (B : B2 K) (s : K) :
      eN7 (u, (B, s)) = (bV.equivFun.symm u : V7 K) + (eA2 (B, s) : V7 K) := by
    simp only [eN7, eVA, LinearEquiv.trans_apply, LinearEquiv.prodCongr_apply,
      Prod.map_apply, Prod.mk.eta]
    rw [Submodule.coe_prodEquivOfIsCompl']
  let tval : Fin 2 → Fin 2 → Fin 2 → K := fun a b c =>
    eS3 ⟨⟨A.mul (A.mul (v a) (v b)) (v c),
        hA3le (triple_mem_A3 A (v a) (v b) (v c))⟩,
      triple_mem_A3 A (v a) (v b) (v c)⟩
  let T : V2 K →ₗ[K] V2 K →ₗ[K] V2 K →ₗ[K] K :=
    ∑ a : Fin 2, ∑ b : Fin 2, ∑ c : Fin 2,
      tval a b c • pure3 (LinearMap.proj a) (LinearMap.proj b) (LinearMap.proj c)
  have hT_std (a b c : Fin 2) :
      T (stdV a) (stdV b) (stdV c) = tval a b c := by
    simp only [T, LinearMap.sum_apply, LinearMap.smul_apply, pure3_apply,
      LinearMap.proj_apply, smul_eq_mul]
    fin_cases a <;> fin_cases b <;> fin_cases c <;>
      simp [stdV, v0, v1]
  have hbV_std (a : Fin 2) : (bV.equivFun.symm (stdV a) : V7 K) = v a := by
    have h : bV.equivFun (bV a) = stdV a := by
      ext j
      rw [Module.Basis.equivFun_self]
      fin_cases a <;> fin_cases j <;> simp [stdV, v0, v1]
    rw [← h]
    simp only [LinearEquiv.symm_apply_apply]
    rfl
  have heS3symm_apply (c : K) :
      (((eS3symm c : S3) : Zpd.Dim7Gen.A2 A) : V7 K) = c • wA3 := by
    have h1 : ((eS3symm c : S3) : Zpd.Dim7Gen.A2 A) = c • ((wS3 : S3) : Zpd.Dim7Gen.A2 A) := by
      change (eS3symm c).1 = c • wS3.1
      rfl
    rw [h1]
    rfl
  have heN7_0 : eN7 (n7Basis (K := K) 0) = v 0 := by
    rw [n7Basis_0, heN7_apply]
    have hz : eA2 ((0 : B2 K), (0 : K)) = 0 := map_zero eA2
    rw [hz]
    simp only [Submodule.coe_zero, add_zero, hbV_std]
  have heN7_1 : eN7 (n7Basis (K := K) 1) = v 1 := by
    rw [n7Basis_1, heN7_apply]
    have hz : eA2 ((0 : B2 K), (0 : K)) = 0 := map_zero eA2
    rw [hz]
    simp only [Submodule.coe_zero, add_zero, hbV_std]
  have heN7_pair (a b : Fin 2) (idx : Fin 7)
      (hidx : n7Basis (K := K) idx =
        (0, (outer (stdV a) (stdV b), (0 : K)))) :
      eN7 (n7Basis (K := K) idx) = A.mul (v a) (v b) := by
    rw [hidx, heN7_apply]
    simp only [map_zero, Submodule.coe_zero, add_zero]
    have he : eA2 (outer (stdV a) (stdV b), (0 : K)) = betaA2 A v (outer (stdV a) (stdV b)) := by
      simp only [eA2, LinearEquiv.trans_apply, LinearEquiv.prodCongr_apply,
        LinearEquiv.ofInjective_apply, Prod.map_apply, Prod.mk.eta]
      rw [Submodule.coe_prodEquivOfIsCompl']
      simp only [map_zero, Submodule.coe_zero, add_zero]
      rfl
    rw [he]
    have h := betaA2_outer A v a b
    simpa only [zero_add] using congrArg Subtype.val h
  have heN7_2 : eN7 (n7Basis (K := K) 2) = A.mul (v 0) (v 0) :=
    heN7_pair 0 0 2 n7Basis_2
  have heN7_3 : eN7 (n7Basis (K := K) 3) = A.mul (v 0) (v 1) :=
    heN7_pair 0 1 3 n7Basis_3
  have heN7_4 : eN7 (n7Basis (K := K) 4) = A.mul (v 1) (v 0) :=
    heN7_pair 1 0 4 n7Basis_4
  have heN7_5 : eN7 (n7Basis (K := K) 5) = A.mul (v 1) (v 1) :=
    heN7_pair 1 1 5 n7Basis_5
  have heN7_6 : eN7 (n7Basis (K := K) 6) = wA3 := by
    rw [n7Basis_6, heN7_apply]
    simp only [map_zero, Submodule.coe_zero, zero_add]
    have he : eA2 (0, (1 : K)) = eS3symm 1 := by
      simp only [eA2, LinearEquiv.trans_apply, LinearEquiv.prodCongr_apply,
        LinearEquiv.ofInjective_apply, Prod.map_apply, Prod.mk.eta]
      rw [Submodule.coe_prodEquivOfIsCompl']
      simp only [map_zero, Submodule.coe_zero, zero_add]
    rw [he]
    change (((eS3symm (1 : K) : S3) : Zpd.Dim7Gen.A2 A) : V7 K) = wA3
    rw [heS3symm_apply]
    exact one_smul K wA3
  have heN7_std (a : Fin 2) :
      eN7 (stdV a, ((0 : B2 K), (0 : K))) = v a := by
    fin_cases a <;> simp only [Fin.zero_eta, Fin.mk_one]
    · rw [← n7Basis_0]; exact heN7_0
    · rw [← n7Basis_1]; exact heN7_1
  have heN7_pair' (a b : Fin 2) :
      eN7 (0, (outer (stdV a) (stdV b), (0 : K))) = A.mul (v a) (v b) := by
    fin_cases a <;> fin_cases b <;> simp only [Fin.zero_eta, Fin.mk_one]
    · rw [← n7Basis_2]; exact heN7_2
    · rw [← n7Basis_3]; exact heN7_3
    · rw [← n7Basis_4]; exact heN7_4
    · rw [← n7Basis_5]; exact heN7_5
  have heN7_top (s : K) : eN7 (0, ((0 : B2 K), s)) = s • wA3 := by
    rw [heN7_apply]
    have h0 : bV.equivFun.symm (0 : V2 K) = 0 := map_zero _
    have he : eA2 ((0 : B2 K), s) = eS3symm s := by
      simp only [eA2, LinearEquiv.trans_apply, LinearEquiv.prodCongr_apply,
        LinearEquiv.ofInjective_apply, Prod.map_apply, Prod.mk.eta]
      rw [Submodule.coe_prodEquivOfIsCompl']
      simp only [map_zero, Submodule.coe_zero, zero_add]
    rw [h0, he]
    simp only [Submodule.coe_zero, zero_add]
    exact heS3symm_apply s
  have triple_left (a b c : Fin 2) :
      A.mul (A.mul (v a) (v b)) (v c) = tval a b c • wA3 := by
    have hx : eS3symm (tval a b c) =
        (⟨⟨A.mul (A.mul (v a) (v b)) (v c),
            hA3le (triple_mem_A3 A (v a) (v b) (v c))⟩,
          triple_mem_A3 A (v a) (v b) (v c)⟩ : S3) := by
      dsimp [tval, eS3]
      exact eS3symm.apply_symm_apply _
    have hval := congrArg (fun z : S3 => (((z : Zpd.Dim7Gen.A2 A) : V7 K))) hx
    rw [heS3symm_apply] at hval
    exact hval.symm
  have triple_right (a b c : Fin 2) :
      A.mul (v a) (A.mul (v b) (v c)) = tval a b c • wA3 := by
    rw [← A.mul_assoc]
    exact triple_left a b c
  have nilMul_deg1_deg1 (a b : Fin 2) :
      nilMul T (stdV a, ((0 : B2 K), (0 : K)))
        (stdV b, ((0 : B2 K), (0 : K))) =
      (0, (outer (stdV a) (stdV b), (0 : K))) := by
    simp only [nilMul, outer_zero_right, contractLeft_zero_right,
      contractRight_zero_left, contractRight_zero_right, add_zero, zero_add]
  have nilMul_deg1_deg2 (a b c : Fin 2) :
      nilMul T (stdV a, ((0 : B2 K), (0 : K)))
        (0, (outer (stdV b) (stdV c), (0 : K))) =
      (0, ((0 : B2 K), tval a b c)) := by
    simp only [nilMul, outer_zero_right, outer_zero_left, contractLeft_zero_left,
      contractRight_zero_left, contractRight_zero_right, add_zero, zero_add,
      contractLeft_outer, hT_std]
  have nilMul_deg2_deg1 (a b c : Fin 2) :
      nilMul T (0, (outer (stdV a) (stdV b), (0 : K)))
        (stdV c, ((0 : B2 K), (0 : K))) =
      (0, ((0 : B2 K), tval a b c)) := by
    simp only [nilMul, outer_zero_right, outer_zero_left, contractLeft_zero_left,
      contractRight_zero_left, contractRight_zero_right, add_zero, zero_add,
      contractRight_outer, hT_std]
  have nilMul_deg2_deg2 (a b c d : Fin 2) :
      nilMul T (0, (outer (stdV a) (stdV b), (0 : K)))
        (0, (outer (stdV c) (stdV d), (0 : K))) = 0 := by
    simp only [nilMul, outer_zero_right, outer_zero_left, contractLeft_zero_left,
      contractRight_zero_left, contractRight_zero_right, contractLeft_zero_right,
      add_zero, zero_add]
    rfl
  have nilMul_top_left (y : N7 K) :
      nilMul T (0, ((0 : B2 K), (1 : K))) y = 0 := by
    rcases y with ⟨u, B, s⟩
    simp only [nilMul, outer_zero_left, contractLeft_zero_left,
      contractRight_zero_left, add_zero]
    exact Prod.ext rfl (Prod.ext rfl rfl)
  have nilMul_top_right (x : N7 K) :
      nilMul T x (0, ((0 : B2 K), (1 : K))) = 0 := by
    rcases x with ⟨u, B, s⟩
    simp only [nilMul, outer_zero_right, contractRight_zero_right,
      contractLeft_zero_right, add_zero]
    exact Prod.ext rfl (Prod.ext rfl rfl)
  have wA3_mul_left (y : V7 K) : A.mul wA3 y = 0 :=
    (Zpd.Dim7Gen.mem_AnnL.mp (hA3L hwA3mem)) y
  have wA3_mul_right (x : V7 K) : A.mul x wA3 = 0 :=
    (Zpd.Dim7Gen.mem_AnnR.mp (hA3R hwA3mem)) x
  have prod_vv_zero (a b c d : Fin 2) :
      A.mul (A.mul (v a) (v b)) (A.mul (v c) (v d)) = 0 :=
    ZpdNilStageAGen.mul_eq_zero_of_mem_A2 hA4 (Zpd.Dim7Gen.mul_mem_A2 A (v a) (v b))
      (Zpd.Dim7Gen.mul_mem_A2 A (v c) (v d))
  let L2 : N7 K →ₗ[K] N7 K →ₗ[K] V7 K := (nilMulBilin T).compr₂ eN7.toLinearMap
  let R2 : N7 K →ₗ[K] N7 K →ₗ[K] V7 K :=
    A.mulBilin.compl₁₂ eN7.toLinearMap eN7.toLinearMap
  have hLR2 : L2 = R2 := by
    apply n7Basis.ext; intro r; apply n7Basis.ext; intro c
    change eN7 (nilMul T (n7Basis r) (n7Basis c)) =
      A.mul (eN7 (n7Basis r)) (eN7 (n7Basis c))
    fin_cases r <;> fin_cases c <;>
      simp only [Fin.zero_eta, Fin.mk_one,
        heN7_0, heN7_1, heN7_2, heN7_3, heN7_4, heN7_5, heN7_6,
        n7Basis_0, n7Basis_1, n7Basis_2, n7Basis_3, n7Basis_4,
        n7Basis_5, n7Basis_6, nilMul_deg1_deg1, nilMul_deg1_deg2,
        nilMul_deg2_deg1, nilMul_deg2_deg2, nilMul_top_left, nilMul_top_right,
        heN7_pair', heN7_top, heN7_std, triple_left, triple_right, map_zero,
        wA3_mul_left, wA3_mul_right, Fin.reduceFinMk, one_smul,
        prod_vv_zero]
  have hLRXY (x y : N7 K) :
      eN7 (nilMul T x y) = A.mul (eN7 x) (eN7 y) := by
    have h := congrArg (fun F : N7 K →ₗ[K] N7 K →ₗ[K] V7 K => F x y) hLR2
    change eN7 (nilMul T x y) = A.mul (eN7 x) (eN7 y) at h
    exact h
  have he_mul : ∀ x y : V7 K, e (A.mul x y) = nilMul T (e x) (e y) := by
    intro x y
    apply eN7.injective
    have hx : eN7 (e x) = x := by
      dsimp [e]
      exact eN7.apply_symm_apply x
    have hy : eN7 (e y) = y := by
      dsimp [e]
      exact eN7.apply_symm_apply y
    calc
      eN7 (e (A.mul x y)) = A.mul x y := by
        dsimp [e]; exact eN7.apply_symm_apply _
      _ = A.mul (eN7 (e x)) (eN7 (e y)) := by rw [hx, hy]
      _ = eN7 (nilMul T (e x) (e y)) := (hLRXY (e x) (e y)).symm
  have hNil : ZpdNilBridgeGen.IsNilModel A T := ⟨e, he_mul⟩
  let annLEquiv : Zpd.Dim7Gen.AnnL A ≃ₗ[K] ZpdDim7NilPure.nilAnnL T :=
    { toFun := fun x =>
        ⟨e x.1, by
          intro y
          calc
            nilMul T (e x.1) y = nilMul T (e x.1) (e (e.symm y)) := by
              rw [e.apply_symm_apply]
            _ = e (A.mul x.1 (e.symm y)) := (he_mul _ _).symm
            _ = e 0 := by rw [Zpd.Dim7Gen.mem_AnnL.mp x.2 (e.symm y)]
            _ = 0 := map_zero e⟩
      invFun := fun y =>
        ⟨e.symm y.1, by
          intro z
          apply e.injective
          rw [he_mul, e.apply_symm_apply, map_zero]
          exact y.2 (e z)⟩
      map_add' := fun x x' => by
        apply Subtype.ext
        exact e.map_add x.1 x'.1
      map_smul' := fun c x => by
        apply Subtype.ext
        exact e.map_smul c x.1
      left_inv := fun x => by
        apply Subtype.ext
        exact e.symm_apply_apply x.1
      right_inv := fun y => by
        apply Subtype.ext
        exact e.apply_symm_apply y.1 }
  let annREquiv : Zpd.Dim7Gen.AnnR A ≃ₗ[K] ZpdDim7NilPure.nilAnnR T :=
    { toFun := fun y =>
        ⟨e y.1, by
          intro x
          calc
            nilMul T x (e y.1) = nilMul T (e (e.symm x)) (e y.1) := by
              rw [e.apply_symm_apply]
            _ = e (A.mul (e.symm x) y.1) := (he_mul _ _).symm
            _ = e 0 := by rw [Zpd.Dim7Gen.mem_AnnR.mp y.2 (e.symm x)]
            _ = 0 := map_zero e⟩
      invFun := fun y =>
        ⟨e.symm y.1, by
          intro z
          apply e.injective
          rw [he_mul, e.apply_symm_apply, map_zero]
          exact y.2 (e z)⟩
      map_add' := fun x x' => by
        apply Subtype.ext
        exact e.map_add x.1 x'.1
      map_smul' := fun c x => by
        apply Subtype.ext
        exact e.map_smul c x.1
      left_inv := fun x => by
        apply Subtype.ext
        exact e.symm_apply_apply x.1
      right_inv := fun y => by
        apply Subtype.ext
        exact e.apply_symm_apply y.1 }
  have hnilL : Module.finrank K (ZpdDim7NilPure.nilAnnL T) = 4 := by
    rw [← LinearEquiv.finrank_eq annLEquiv, hLdim]
  have hnilR : Module.finrank K (ZpdDim7NilPure.nilAnnR T) = 4 := by
    rw [← LinearEquiv.finrank_eq annREquiv, hRdim]
  exact ⟨T, hNil, hnilL, hnilR⟩

/-- `thm:nilpotent`: every nilpotent `Alg7` in the decomposition class is
isomorphic to one of the five explicit nilpotent models. -/
theorem isIso_disjunction_of_nilpotent (A : Alg7Gen K) (hnil : Zpd.Dim7Gen.IsNilpotentAlg A)
    (hA2dim : Module.finrank K (Zpd.Dim7Gen.A2 A) = 5)
    (hLdim : Module.finrank K (Zpd.Dim7Gen.AnnL A) = 4)
    (hRdim : Module.finrank K (Zpd.Dim7Gen.AnnR A) = 4) :
    Zpd.Dim7Gen.IsIso A (Zpd.Dim7Gen.mNall (K := K)) ∨ Zpd.Dim7Gen.IsIso A (Zpd.Dim7Gen.mNmn (K := K)) ∨
      Zpd.Dim7Gen.IsIso A (Zpd.Dim7Gen.mNml (K := K)) ∨ Zpd.Dim7Gen.IsIso A (Zpd.Dim7Gen.mNnl (K := K)) ∨
      Zpd.Dim7Gen.IsIso A (Zpd.Dim7Gen.mNdist (K := K)) := by
  obtain ⟨T, hNil, hL, hR⟩ :=
    exists_isNilModel_of_nilpotent A hnil hA2dim hLdim hRdim
  obtain ⟨m, n, l, hm, hn, hl, hT⟩ :=
    ZpdDim7NilPure.pure_tensor_of_ann_dims T hL hR
  rw [hT] at hNil
  exact ZpdNilFormGen.isIso_disjunction_of_isNilModel_pure hm hn hl hNil

end ZpdNilFromAGen
