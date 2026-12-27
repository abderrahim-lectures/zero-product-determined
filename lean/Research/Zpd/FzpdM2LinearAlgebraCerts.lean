import Research.Zpd.FzpdM2StatementsFixes

/-!
# Generic finite-field linear-algebra certificate checkers

This module provides reusable, kernel-reducible certificate checkers used by
the degree-three and degree-four orbit computations:

* `Zpd.FzpdM2Certs.kernelCert` proves the exact dimension of the kernel of a
  finite matrix from explicit factorisation data `B`, `C`, `Y`.
* `Zpd.FzpdM2Certs.checkMatrixEq` is a Boolean verified matrix-equality checker
  over `ZMod q` whose soundness is proved once.
* finite-group Burnside wrappers specialised to scaled linear actions.
-/

open scoped BigOperators
open Matrix

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option maxHeartbeats 800000

namespace Zpd.FzpdM2Certs

variable {F : Type*} [Field F]

section KernelCert

/-- The linear map `v ↦ A *ᵥ v` associated to a finite matrix. -/
noncomputable def matMulVecLM (m n : ℕ) (A : Matrix (Fin m) (Fin n) F) :
    (Fin n → F) →ₗ[F] (Fin m → F) where
  toFun v := A *ᵥ v
  map_add' v w := by
    ext i
    simp [Matrix.mulVec, dotProduct, Finset.sum_add_distrib, mul_add]
  map_smul' c v := by
    ext i
    simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_left_comm]

@[simp] lemma matMulVecLM_apply (m n : ℕ) (A : Matrix (Fin m) (Fin n) F)
    (v : Fin n → F) :
    matMulVecLM m n A v = A *ᵥ v := rfl

/-- Kernel-dimension certificate data for a matrix `A`.

The matrices `B : n × d` and `C : d × n` exhibit a `d`-dimensional subspace of
the kernel (`A B = 0`) with a left inverse (`C B = 1`), while `Y : n × m`
certifies that the complementary projection `1 - B C` factors through `A`
(`1 - B C = Y A`).  Together these force `ker A = range B` and
`finrank (ker A) = d`. -/
structure KernelCert (m n d : ℕ) where
  B : Matrix (Fin n) (Fin d) F
  C : Matrix (Fin d) (Fin n) F
  Y : Matrix (Fin n) (Fin m) F

/-- The conditions checked for a `KernelCert`. -/
def KernelCert.Check (m n d : ℕ) (A : Matrix (Fin m) (Fin n) F)
    (cert : KernelCert (F := F) m n d) : Prop :=
  cert.C * cert.B = 1 ∧ A * cert.B = 0 ∧ 1 - cert.B * cert.C = cert.Y * A

/-- The linear map `w ↦ B *ᵥ w` from the certificate's parameter space into
the ambient space. -/
noncomputable def certMap {m n d : ℕ} (cert : KernelCert (F := F) m n d) :
    (Fin d → F) →ₗ[F] (Fin n → F) :=
  matMulVecLM n d cert.B

lemma certMap_apply {m n d : ℕ} (cert : KernelCert (F := F) m n d)
    (w : Fin d → F) : certMap cert w = cert.B *ᵥ w := rfl

/-- Under the certificate equations, the kernel of `A` is exactly the range of
`B`. -/
lemma kernel_eq_range_of_check {m n d : ℕ}
    {A : Matrix (Fin m) (Fin n) F} {cert : KernelCert (F := F) m n d}
    (h : cert.Check m n d A) :
    ∀ v : Fin n → F, A *ᵥ v = 0 ↔ ∃ w : Fin d → F, v = cert.B *ᵥ w := by
  rcases h with ⟨hCB, hAB, hY⟩
  intro v
  constructor
  · intro hv
    refine ⟨cert.C *ᵥ v, ?_⟩
    have hfac : (1 - cert.B * cert.C) *ᵥ v = (cert.Y * A) *ᵥ v := by
      rw [hY]
    have hleft : (1 - cert.B * cert.C) *ᵥ v =
        v - cert.B *ᵥ (cert.C *ᵥ v) := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec]
    have hright : (cert.Y * A) *ᵥ v = 0 := by
      rw [← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero]
    rw [hleft, hright] at hfac
    exact sub_eq_zero.mp hfac
  · rintro ⟨w, rfl⟩
    rw [Matrix.mulVec_mulVec, hAB, Matrix.zero_mulVec]

/-- Injectivity of `w ↦ B *ᵥ w` from the left inverse `C B = 1`. -/
lemma certMap_injective {m n d : ℕ} {cert : KernelCert (F := F) m n d}
    (hCB : cert.C * cert.B = 1) : Function.Injective (certMap cert) := by
  intro w₁ w₂ hw
  have h := congrArg (fun v => cert.C *ᵥ v) hw
  calc w₁ = (1 : Matrix (Fin d) (Fin d) F) *ᵥ w₁ := by
        rw [Matrix.one_mulVec]
    _ = (cert.C * cert.B) *ᵥ w₁ := by rw [hCB]
    _ = cert.C *ᵥ (cert.B *ᵥ w₁) := by rw [Matrix.mulVec_mulVec]
    _ = cert.C *ᵥ (cert.B *ᵥ w₂) := h
    _ = (cert.C * cert.B) *ᵥ w₂ := by rw [Matrix.mulVec_mulVec]
    _ = (1 : Matrix (Fin d) (Fin d) F) *ᵥ w₂ := by rw [hCB]
    _ = w₂ := by rw [Matrix.one_mulVec]

/-- The certified kernel dimension: if `cert` checks for `A`, then the kernel
of `A *ᵥ ·` has `finrank` exactly `d`. -/
theorem finrank_ker_matMulVec_of_check {m n d : ℕ}
    {A : Matrix (Fin m) (Fin n) F} {cert : KernelCert (F := F) m n d}
    (h : cert.Check m n d A) :
    Module.finrank F (LinearMap.ker (matMulVecLM m n A)) = d := by
  classical
  rcases h with ⟨hCB, hAB, hY⟩
  let e : (Fin d → F) ≃ₗ[F] LinearMap.ker (matMulVecLM m n A) :=
  { toFun := fun w =>
      ⟨certMap cert w, by
        change matMulVecLM m n A (certMap cert w) = 0
        rw [matMulVecLM_apply, certMap_apply, Matrix.mulVec_mulVec, hAB,
          Matrix.zero_mulVec]⟩
    map_add' := fun w₁ w₂ => by
      apply Subtype.ext
      exact (certMap cert).map_add w₁ w₂
    map_smul' := fun c w => by
      apply Subtype.ext
      exact (certMap cert).map_smul c w
    invFun := fun v =>
      cert.C *ᵥ v.1
    left_inv := fun w => by
      change cert.C *ᵥ (cert.B *ᵥ w) = w
      rw [Matrix.mulVec_mulVec, hCB, Matrix.one_mulVec]
    right_inv := fun v => by
      apply Subtype.ext
      have hv : A *ᵥ v.1 = 0 := v.2
      have hfac : (1 - cert.B * cert.C) *ᵥ v.1 = (cert.Y * A) *ᵥ v.1 := by
        rw [hY]
      have hleft : (1 - cert.B * cert.C) *ᵥ v.1 =
          v.1 - cert.B *ᵥ (cert.C *ᵥ v.1) := by
        rw [Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec]
      have hright : (cert.Y * A) *ᵥ v.1 = 0 := by
        rw [← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero]
      rw [hleft, hright] at hfac
      have hv_eq : v.1 = cert.B *ᵥ (cert.C *ᵥ v.1) := sub_eq_zero.mp hfac
      exact hv_eq.symm }
  have hrank := LinearEquiv.finrank_eq e
  rw [Module.finrank_fin_fun] at hrank
  exact hrank.symm

/-- The certified rank (dimension of the range) of `A *ᵥ ·`: if the
certificate proves kernel dimension `d`, then the range dimension is `n - d`. -/
theorem finrank_range_matMulVec_of_check {m n d : ℕ}
    {A : Matrix (Fin m) (Fin n) F} {cert : KernelCert (F := F) m n d}
    (h : cert.Check m n d A) :
    Module.finrank F (LinearMap.range (matMulVecLM m n A)) = n - d := by
  have hker := finrank_ker_matMulVec_of_check h
  have hrn := LinearMap.finrank_range_add_finrank_ker (matMulVecLM m n A)
  rw [hker, Module.finrank_fin_fun] at hrn
  exact Nat.eq_sub_of_add_eq hrn

end KernelCert

section RankLowerBound

/-- A lower-bound rank certificate: if the composite `L ∘ (A ∘ U)` is a left
inverse (`L * (A * U) = 1`), then `A` has rank at least `r`.  This is the
generic form of the rank certificates used for positive `f`-zpd instances. -/
theorem rank_ge_of_leftInverse_comp {m n r : ℕ}
    (A : Matrix (Fin m) (Fin n) F) (U : Matrix (Fin n) (Fin r) F)
    (L : Matrix (Fin r) (Fin m) F)
    (h : L * (A * U) = 1) :
    r ≤ Module.finrank F (LinearMap.range (matMulVecLM m n A)) := by
  classical
  let B : (Fin r → F) →ₗ[F] (Fin m → F) :=
    (matMulVecLM m n A).comp (matMulVecLM n r U)
  have hB_range : B.range ≤ (matMulVecLM m n A).range := by
    rintro y ⟨w, rfl⟩
    exact ⟨matMulVecLM n r U w, rfl⟩
  have hleft : ∀ w : Fin r → F, matMulVecLM r m L (B w) = w := by
    intro w
    change matMulVecLM r m L (matMulVecLM m n A (matMulVecLM n r U w)) = w
    simp only [matMulVecLM_apply]
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc, h,
      Matrix.one_mulVec]
  have hB_inj : Function.Injective B := by
    intro w₁ w₂ hw
    have hw' := congrArg (fun z => matMulVecLM r m L z) hw
    rw [hleft w₁, hleft w₂] at hw'
    exact hw'
  have hfin : Module.finrank F B.range = r := by
    rw [LinearMap.finrank_range_of_inj hB_inj, Module.finrank_fin_fun]
  calc r = Module.finrank F B.range := hfin.symm
    _ ≤ Module.finrank F (LinearMap.range (matMulVecLM m n A)) :=
      Submodule.finrank_mono hB_range

/-- An upper-bound rank certificate: a factorisation `A = X * Y` with `Y`
having `s` columns bounds the rank of `A` by `s`. -/
theorem rank_le_of_factor {m n s : ℕ}
    (A : Matrix (Fin m) (Fin n) F) (X : Matrix (Fin m) (Fin s) F)
    (Y : Matrix (Fin s) (Fin n) F) (h : A = X * Y) :
    Module.finrank F (LinearMap.range (matMulVecLM m n A)) ≤ s := by
  classical
  let Z : (Fin n → F) →ₗ[F] (Fin m → F) :=
    (matMulVecLM m s X).comp (matMulVecLM s n Y)
  have hAZ : matMulVecLM m n A = Z := by
    apply LinearMap.ext
    intro v
    ext i
    change (A *ᵥ v) i = (X *ᵥ (Y *ᵥ v)) i
    rw [h, Matrix.mulVec_mulVec]
  have hrange : (matMulVecLM m n A).range ≤ (matMulVecLM m s X).range := by
    rintro y ⟨v, rfl⟩
    refine ⟨matMulVecLM s n Y v, ?_⟩
    change (matMulVecLM m s X) (matMulVecLM s n Y v) = matMulVecLM m n A v
    rw [hAZ]
    rfl
  calc Module.finrank F (LinearMap.range (matMulVecLM m n A))
      ≤ Module.finrank F (LinearMap.range (matMulVecLM m s X)) :=
        Submodule.finrank_mono hrange
    _ ≤ Module.finrank F (Fin s → F) := LinearMap.finrank_range_le _
    _ = s := Module.finrank_fin_fun F

end RankLowerBound

section LinearCardinality

variable {V : Type*} [AddCommGroup V] [Module F V]

/-- Every finite-dimensional vector space over a finite field has cardinality
`q ^ finrank`. -/
lemma natCard_eq_pow_finrank [Fintype F] [Fintype V] :
    Nat.card V = Fintype.card F ^ Module.finrank F V := by
  rw [Nat.card_eq_fintype_card]
  exact Module.card_eq_pow_finrank

/-- The kernel of any linear endomorphism has cardinality `q ^ finrank`. -/
lemma card_ker_eq_pow_finrank [Fintype F] [Fintype V] (L : V →ₗ[F] V) :
    Nat.card (LinearMap.ker L) = Fintype.card F ^ Module.finrank F (LinearMap.ker L) := by
  classical
  rw [Nat.card_eq_fintype_card]
  exact Module.card_eq_pow_finrank

/-- The nonzero vectors in the kernel of a linear endomorphism number
`q ^ finrank - 1`. -/
lemma card_nonzero_ker_eq [Fintype F] [Fintype V] [DecidableEq V]
    (L : V →ₗ[F] V) :
    Nat.card {v : V // v ≠ 0 ∧ L v = 0} =
      Fintype.card F ^ Module.finrank F (LinearMap.ker L) - 1 := by
  classical
  let e : {v : V // v ≠ 0 ∧ L v = 0} ≃
      {v : LinearMap.ker L // v.1 ≠ 0} :=
  { toFun := fun v => ⟨⟨v.1, by exact v.2.2⟩, v.2.1⟩
    invFun := fun v => ⟨v.1.1, v.2, v.1.2⟩
    left_inv := fun v => rfl
    right_inv := fun v => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card]
  have hzero : Fintype.card {v : LinearMap.ker L // v.1 = 0} = 1 := by
    let z : LinearMap.ker L := ⟨0, by rw [LinearMap.mem_ker, map_zero]⟩
    let ez : {v : LinearMap.ker L // v.1 = 0} ≃ Fin 1 :=
    { toFun := fun _ => 0
      invFun := fun _ => ⟨z, rfl⟩
      left_inv := fun v => by
        apply Subtype.ext
        apply Subtype.ext
        exact v.2.symm
      right_inv := fun _ => by apply Subsingleton.elim }
    rw [Fintype.card_congr ez, Fintype.card_fin]
  have hcompl := Fintype.card_subtype_compl
    (fun v : LinearMap.ker L => v.1 = 0)
  rw [hzero] at hcompl
  have hk := card_ker_eq_pow_finrank L
  rw [Nat.card_eq_fintype_card] at hk
  rw [hcompl, hk]

/-- Convenient eigenvector-count form: the nonzero vectors satisfying
`c • T v = v` number `q ^ dim ker(c • T - 1) - 1`. -/
lemma card_nonzero_eigenvectors [Fintype F] [Fintype V] [DecidableEq V]
    (T : V →ₗ[F] V) (c : F) :
    Nat.card {v : V // v ≠ 0 ∧ (c • T) v = v} =
      Fintype.card F ^
        Module.finrank F (LinearMap.ker (c • T - LinearMap.id)) - 1 := by
  classical
  let L : V →ₗ[F] V := c • T - LinearMap.id
  let e : {v : V // v ≠ 0 ∧ (c • T) v = v} ≃
      {v : V // v ≠ 0 ∧ L v = 0} :=
  { toFun := fun x =>
      ⟨x.1, x.2.1, by
        change (c • T) x.1 - x.1 = 0
        rw [x.2.2, sub_self]⟩
    invFun := fun x =>
      ⟨x.1, x.2.1, by
        have hx : (c • T) x.1 - x.1 = 0 := x.2.2
        exact sub_eq_zero.mp hx⟩
    left_inv := fun x => rfl
    right_inv := fun x => rfl }
  rw [Nat.card_congr e]
  exact card_nonzero_ker_eq L

end LinearCardinality

section KernelCard

variable [Fintype F] [DecidableEq F]

/-- The kernel of a certified matrix map has cardinality `q ^ d`. -/
lemma card_ker_matMulVec_of_check {m n d : ℕ}
    {A : Matrix (Fin m) (Fin n) F} {cert : KernelCert (F := F) m n d}
    (h : cert.Check m n d A) :
    Nat.card {v : Fin n → F // matMulVecLM m n A v = 0} = Fintype.card F ^ d := by
  classical
  rcases h with ⟨hCB, hAB, hY⟩
  let e : (Fin d → F) ≃ {v : Fin n → F // matMulVecLM m n A v = 0} :=
  { toFun := fun w =>
      ⟨certMap cert w, by
        change matMulVecLM m n A (certMap cert w) = 0
        rw [matMulVecLM_apply, certMap_apply, Matrix.mulVec_mulVec, hAB,
          Matrix.zero_mulVec]⟩
    invFun := fun v => cert.C *ᵥ v.1
    left_inv := fun w => by
      change cert.C *ᵥ (cert.B *ᵥ w) = w
      rw [Matrix.mulVec_mulVec, hCB, Matrix.one_mulVec]
    right_inv := fun v => by
      apply Subtype.ext
      have hv : A *ᵥ v.1 = 0 := by
        have := congrArg (fun x => x) v.2
        exact v.2
      have hfac : (1 - cert.B * cert.C) *ᵥ v.1 = (cert.Y * A) *ᵥ v.1 := by
        rw [hY]
      have hleft : (1 - cert.B * cert.C) *ᵥ v.1 =
          v.1 - cert.B *ᵥ (cert.C *ᵥ v.1) := by
        rw [Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec]
      have hright : (cert.Y * A) *ᵥ v.1 = 0 := by
        rw [← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero]
      rw [hleft, hright] at hfac
      have hv_eq : v.1 = cert.B *ᵥ (cert.C *ᵥ v.1) := sub_eq_zero.mp hfac
      exact hv_eq.symm }
  rw [Nat.card_congr e.symm]
  rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin]

/-- The nonzero fixed vectors of a certified linear map `A *ᵥ ·` number
`q ^ d - 1`. -/
lemma card_nonzero_fixed_of_check {m n d : ℕ}
    {A : Matrix (Fin m) (Fin n) F} {cert : KernelCert (F := F) m n d}
    (h : cert.Check m n d A) :
    Nat.card {v : Fin n → F // v ≠ 0 ∧ matMulVecLM m n A v = 0} =
      Fintype.card F ^ d - 1 := by
  classical
  let e : {v : Fin n → F // v ≠ 0 ∧ matMulVecLM m n A v = 0} ≃
      {v : {v : Fin n → F // matMulVecLM m n A v = 0} // v.1 ≠ 0} :=
  { toFun := fun v => ⟨⟨v.1, v.2.2⟩, v.2.1⟩
    invFun := fun v => ⟨v.1.1, v.2, v.1.2⟩
    left_inv := fun v => rfl
    right_inv := fun v => rfl }
  rw [Nat.card_congr e]
  rw [Nat.card_eq_fintype_card]
  have hzero : Fintype.card {v : {v : Fin n → F // matMulVecLM m n A v = 0} //
      v.1 = 0} = 1 := by
    let z : {v : Fin n → F // matMulVecLM m n A v = 0} :=
      ⟨0, by change A *ᵥ (0 : Fin n → F) = 0; rw [Matrix.mulVec_zero]⟩
    let ez : {v : {v : Fin n → F // matMulVecLM m n A v = 0} // v.1 = 0} ≃ Fin 1 :=
    { toFun := fun _ => 0
      invFun := fun _ => ⟨z, rfl⟩
      left_inv := fun v => by
        apply Subtype.ext
        apply Subtype.ext
        exact v.2.symm
      right_inv := fun _ => by
        apply Subsingleton.elim }
    rw [Fintype.card_congr ez, Fintype.card_fin]
  have hcompl := Fintype.card_subtype_compl
    (fun v : {v : Fin n → F // matMulVecLM m n A v = 0} => v.1 = 0)
  rw [hzero] at hcompl
  have hk := card_ker_matMulVec_of_check h
  rw [Nat.card_eq_fintype_card] at hk
  rw [hcompl, hk]

end KernelCard

section BoolMatrixCheck

/-- Boolean equality check for matrices over `ZMod q`, computed by iterating
over `List.finRange`.  Kernel reduction of this Boolean function checks
concrete certificates by kernel reduction. -/
def matEqBool (q : ℕ) [Fact q.Prime] {m n : ℕ}
    (A B : Matrix (Fin m) (Fin n) (ZMod q)) : Bool :=
  (List.finRange m).all (fun i =>
    (List.finRange n).all (fun j =>
      if A i j = B i j then true else false))

lemma matEqBool_spec {q : ℕ} [Fact q.Prime] {m n : ℕ}
    {A B : Matrix (Fin m) (Fin n) (ZMod q)} (h : matEqBool q A B = true) :
    A = B := by
  ext i j
  have hi := (List.all_eq_true.mp h) i (List.mem_finRange i)
  have hj := (List.all_eq_true.mp hi) j (List.mem_finRange j)
  by_cases hij : A i j = B i j
  · exact hij
  · simp [hij] at hj

/-- Boolean conjunction of the three kernel-certificate matrix equations. -/
def checkKernelCertBool (q : ℕ) [Fact q.Prime] {m n d : ℕ}
    (A : Matrix (Fin m) (Fin n) (ZMod q))
    (cert : KernelCert (F := ZMod q) m n d) : Bool :=
  matEqBool q (cert.C * cert.B) (1 : Matrix (Fin d) (Fin d) (ZMod q)) &&
  matEqBool q (A * cert.B) (0 : Matrix (Fin m) (Fin d) (ZMod q)) &&
  matEqBool q (1 - cert.B * cert.C) (cert.Y * A)

/-- Soundness of the Boolean kernel-certificate checker. -/
lemma checkKernelCertBool_spec {q : ℕ} [Fact q.Prime] {m n d : ℕ}
    {A : Matrix (Fin m) (Fin n) (ZMod q)}
    {cert : KernelCert (F := ZMod q) m n d}
    (h : checkKernelCertBool q A cert = true) :
    cert.Check m n d A := by
  unfold checkKernelCertBool at h
  rw [Bool.and_eq_true, Bool.and_eq_true] at h
  exact ⟨matEqBool_spec h.1.1, matEqBool_spec h.1.2, matEqBool_spec h.2⟩

/-- Direct kernel-dimension theorem from a Boolean-checked certificate. -/
theorem finrank_ker_of_checkBool {q : ℕ} [Fact q.Prime] {m n d : ℕ}
    {A : Matrix (Fin m) (Fin n) (ZMod q)}
    {cert : KernelCert (F := ZMod q) m n d}
    (h : checkKernelCertBool q A cert = true) :
    Module.finrank (ZMod q) (LinearMap.ker (matMulVecLM m n A)) = d :=
  finrank_ker_matMulVec_of_check (checkKernelCertBool_spec h)

end BoolMatrixCheck

section BurnsideWrappers

variable {G : Type*} [Group G] [Fintype G]

/-- Cardinality of a product with the unit group of a finite field. -/
lemma card_units_prod (F : Type*) [Field F] [Fintype F] [DecidableEq F] :
    Fintype.card (Fˣ × G) = (Fintype.card F - 1) * Fintype.card G := by
  rw [Fintype.card_prod, Fintype.card_units]

/-- Burnside's lemma with the group order written as `(q - 1) * |G|`. -/
lemma card_orbits_mul_units_prod (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (X : Type*) [MulAction (Fˣ × G) X] [Fintype X] :
    Nat.card (Quotient (MulAction.orbitRel (Fˣ × G) X)) *
        ((Fintype.card F - 1) * Fintype.card G) =
      ∑ h : Fˣ × G, Nat.card (MulAction.fixedBy X h) := by
  classical
  have hq : Nat.card (Quotient (MulAction.orbitRel (Fˣ × G) X)) =
      Fintype.card (Quotient (MulAction.orbitRel (Fˣ × G) X)) := by
    rw [Nat.card_eq_fintype_card]
  have hsum : (∑ h : Fˣ × G, Nat.card (MulAction.fixedBy X h)) =
      ∑ h : Fˣ × G, Fintype.card (MulAction.fixedBy X h) := by
    apply Finset.sum_congr rfl
    intro h _
    rw [Nat.card_eq_fintype_card]
  rw [hq, hsum, ← card_units_prod (G := G) F]
  exact (MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group (Fˣ × G) X).symm

end BurnsideWrappers

section QuotientLine

/-- The projection matrix `1 - w e_{j0}^T` onto the coordinate hyperplane
`H = {v | v j0 = 0}` along the line spanned by `w`.  It is used to model
quotients by an invariant eigenline: when `w j0 = 1`, the kernel of the
projection is exactly `span {w}`. -/
def quotProj {n : ℕ} (w : Fin n → F) (j0 : Fin n) :
    Matrix (Fin n) (Fin n) F :=
  1 - Matrix.of (fun i j => w i * (if j = j0 then (1 : F) else 0))

lemma quotProj_mulVec {n : ℕ} (w : Fin n → F) (j0 : Fin n) (v : Fin n → F)
    (i : Fin n) :
    (quotProj w j0 *ᵥ v) i = v i - w i * v j0 := by
  rw [quotProj, Matrix.sub_mulVec, Matrix.one_mulVec]
  have hsum : (Matrix.of (fun i j : Fin n => w i * (if j = j0 then (1 : F) else 0)) *ᵥ v) i =
      w i * v j0 := by
    rw [Matrix.mulVec, dotProduct]
    simp only [Matrix.of_apply]
    rw [Finset.sum_eq_single j0]
    · simp
    · intro j _ hj
      simp [hj]
    · intro h
      exact absurd (Finset.mem_univ j0) h
  change v i - (Matrix.of (fun i j : Fin n => w i * (if j = j0 then (1 : F) else 0)) *ᵥ v) i = _
  rw [hsum]

lemma ker_quotProj_eq_span {n : ℕ} (w : Fin n → F) (j0 : Fin n)
    (hw : w j0 = 1) :
    LinearMap.ker (matMulVecLM n n (quotProj w j0)) = Submodule.span F {w} := by
  ext v
  rw [LinearMap.mem_ker, matMulVecLM_apply]
  constructor
  · intro hv
    rw [Submodule.mem_span_singleton]
    refine ⟨v j0, ?_⟩
    funext i
    have hi := congrFun hv i
    rw [quotProj_mulVec] at hi
    have hvi : v i = w i * v j0 := sub_eq_zero.mp hi
    calc (v j0) • w i = v j0 * w i := rfl
      _ = w i * v j0 := mul_comm _ _
      _ = v i := hvi.symm
  · intro hv
    rw [Submodule.mem_span_singleton] at hv
    rcases hv with ⟨c, rfl⟩
    funext i
    rw [Pi.zero_apply, quotProj_mulVec]
    simp [hw]
    ring

lemma span_le_comap_of_smulVec_eigen {n : ℕ}
    (S : Matrix (Fin n) (Fin n) F) (w : Fin n → F) (μ : F)
    (hS : S *ᵥ w = μ • w) :
    Submodule.span F {w} ≤
      Submodule.comap (matMulVecLM n n S) (Submodule.span F {w}) := by
  rw [Submodule.span_singleton_le_iff_mem]
  rw [Submodule.mem_comap, matMulVecLM_apply, hS]
  exact Submodule.smul_mem _ μ (Submodule.mem_span_singleton_self w)

/-- Quotient kernel-dimension certificate along an invariant eigenline.

If `S` preserves the line `W = span {w}` with `w j0 = 1`, and `cert` certifies
that `quotProj w j0 * S` has kernel dimension `d + 1`, then the induced map of
`S` on the quotient `V / W` has kernel dimension `d`.  This is the generic
matrix form of the quotient-eigenline normalization used in degree-four orbit
computations, including the nonsemisimple cases where subtracting one from the
ambient eigen-dimension would be wrong. -/
theorem finrank_ker_mapQ_line_of_check {n d : ℕ}
    (S : Matrix (Fin n) (Fin n) F) (w : Fin n → F) (j0 : Fin n)
    (hw : w j0 = 1) (μ : F) (hS : S *ᵥ w = μ • w)
    (cert : KernelCert (F := F) n n (d + 1))
    (hcert : cert.Check n n (d + 1) (quotProj w j0 * S)) :
    Module.finrank F (LinearMap.ker (Submodule.mapQ
      (Submodule.span F {w}) (Submodule.span F {w})
      (matMulVecLM n n S) (span_le_comap_of_smulVec_eigen S w μ hS))) = d := by
  classical
  let W : Submodule F (Fin n → F) := Submodule.span F {w}
  let Slin := matMulVecLM n n S
  let Qlin := matMulVecLM n n (quotProj w j0)
  let hW := span_le_comap_of_smulVec_eigen S w μ hS
  have hQker : LinearMap.ker Qlin = W := ker_quotProj_eq_span w j0 hw
  have hSint : Submodule.comap Slin W = LinearMap.ker (Qlin.comp Slin) := by
    ext v
    change Slin v ∈ W ↔ Qlin (Slin v) = 0
    rw [← LinearMap.mem_ker (f := Qlin) (y := Slin v), hQker]
  have hcomp : Qlin.comp Slin = matMulVecLM n n (quotProj w j0 * S) := by
    ext v i
    simp only [LinearMap.comp_apply, Qlin, Slin, matMulVecLM_apply]
    rw [← Matrix.mulVec_mulVec]
  have hdimSint : Module.finrank F (Submodule.comap Slin W) = d + 1 := by
    rw [hSint, hcomp]
    exact finrank_ker_matMulVec_of_check hcert
  -- Compute the image of `Sint` under the quotient map as the range of a
  -- linear map from `Sint` whose kernel is the line `W`.
  let Sint : Submodule F (Fin n → F) := Submodule.comap Slin W
  let φ : Sint →ₗ[F] ((Fin n → F) ⧸ W) := W.mkQ.comp Sint.subtype
  have hrange : φ.range = Submodule.map W.mkQ Sint := by
    change (W.mkQ.comp Sint.subtype).range = _
    rw [LinearMap.range_comp, Submodule.range_subtype]
  have hkerφ : Module.finrank F (LinearMap.ker φ) = 1 := by
    have hspan : LinearMap.ker φ = Submodule.comap Sint.subtype W := by
      ext v
      rw [LinearMap.mem_ker]
      change W.mkQ (v : Fin n → F) = 0 ↔ (v : Fin n → F) ∈ W
      rw [← Submodule.mem_bot (R := F)]
      -- membership `v ∈ ker W.mkQ`
      have hmem : W.mkQ (v : Fin n → F) = 0 ↔ (v : Fin n → F) ∈ W := by
        rw [← LinearMap.mem_ker (f := W.mkQ), Submodule.ker_mkQ]
      exact hmem
    -- A submodule of the subtype `Sint` with carrier `W` is equivalent to `W`.
    have hfin : Module.finrank F (Submodule.comap Sint.subtype W) =
        Module.finrank F W := by
      have e : Submodule.comap Sint.subtype W ≃ₗ[F] W :=
      { toFun := fun x => ⟨x.1.1, x.2⟩
        map_add' := fun x y => rfl
        map_smul' := fun c x => rfl
        invFun := fun y =>
          ⟨⟨y.1, hW y.2⟩, y.2⟩
        left_inv := fun x => rfl
        right_inv := fun y => rfl }
      exact LinearEquiv.finrank_eq e
    rw [hspan, hfin]
    exact finrank_span_singleton (by
      intro hwzero
      rw [hwzero] at hw
      exact zero_ne_one hw)
  have hrank := LinearMap.finrank_range_add_finrank_ker φ
  rw [hkerφ, show Module.finrank F Sint = d + 1 from hdimSint] at hrank
  have hfrange : Module.finrank F φ.range = d :=
    Nat.add_right_cancel hrank
  rw [Submodule.ker_mapQ, ← hrange]
  exact hfrange

end QuotientLine

section Examples

open Zpd.FzpdM2Certs in
/-- Sanity check: a concrete `2 × 2` Boolean-checked kernel certificate over
`ZMod 3` yields the kernel-dimension theorem by kernel reduction. -/
example : Module.finrank (ZMod 3)
    (LinearMap.ker (matMulVecLM 2 2
      (fun i j : Fin 2 => if i = 0 ∧ j = 0 then (1 : ZMod 3) else 0))) = 1 := by
  refine finrank_ker_of_checkBool (q := 3) (m := 2) (n := 2) (d := 1)
    (A := fun i j : Fin 2 => if i = 0 ∧ j = 0 then (1 : ZMod 3) else 0)
    (cert := { B := fun i (_ : Fin 1) => if i = 1 then 1 else 0
               C := fun (_ : Fin 1) j => if j = 1 then 1 else 0
               Y := 1 }) ?_
  rfl

end Examples

end Zpd.FzpdM2Certs


