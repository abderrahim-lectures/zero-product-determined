import Research.Zpd.FzpdM2Statements

/-!
# Symmetries of the f-ZPD property (paper Lemma `lem:symmetry`)

We work in the coefficient-vector model of `Research.Zpd.FzpdM2`
(`evalMap`, `IsFZPDGen`).

Main results:
* `isFZPDGen_permCoeffGen_iff` — variable relabelling invariance.
* `isFZPDGen_revCoeffGen_iff`  — word-reversal invariance (through transpose).
* `isFZPDGen_scalarCoeff_iff`  — nonzero scalar invariance.
* `isFZPDGen_add_identity_iff` — adding a polynomial identity.
* `evalMap_conjTuple` — `evalMap f` is equivariant under conjugation
  `x ↦ P x Q` with `P Q = Q P = 1`.
* `zeroPres_conj` — `E_f^⊥` is stable under simultaneous conjugation, the step
  used in the characteristic-two and characteristic-three proofs.
-/

open scoped BigOperators
open Matrix
open Zpd Zpd.FzpdM2

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 400000

namespace Zpd.FZPDM2.M8

variable {F : Type*} [Field F]
variable {m : ℕ}

/-! ## Reindexing words -/

/-- Variable relabelling on coefficient functions.  We use `π⁻¹` so that this
is a left action: `permCoeffGen π f σ = f (π⁻¹ * σ)`. -/
def permCoeffGen (π : Equiv.Perm (Fin m)) (f : Equiv.Perm (Fin m) → F) :
    Equiv.Perm (Fin m) → F :=
  fun σ => f (π⁻¹ * σ)

/-- Word reversal on coefficient functions: `α'_σ = α_{σ ∘ rev}`. -/
def revCoeffGen (f : Equiv.Perm (Fin m) → F) : Equiv.Perm (Fin m) → F :=
  fun σ => f (σ * (Fin.revPerm : Equiv.Perm (Fin m)))

/-- Multiplication of a coefficient function by a scalar. -/
def scalarCoeff (c : F) (f : Equiv.Perm (Fin m) → F) : Equiv.Perm (Fin m) → F :=
  fun σ => c * f σ

@[simp] lemma permCoeffGen_apply (π : Equiv.Perm (Fin m))
    (f : Equiv.Perm (Fin m) → F) (σ : Equiv.Perm (Fin m)) :
    permCoeffGen π f σ = f (π⁻¹ * σ) := rfl

@[simp] lemma revCoeffGen_apply (f : Equiv.Perm (Fin m) → F)
    (σ : Equiv.Perm (Fin m)) :
    revCoeffGen f σ = f (σ * (Fin.revPerm : Equiv.Perm (Fin m))) := rfl

@[simp] lemma scalarCoeff_apply (c : F) (f : Equiv.Perm (Fin m) → F)
    (σ : Equiv.Perm (Fin m)) :
    scalarCoeff c f σ = c * f σ := rfl

lemma permCoeffGen_mul (π σ : Equiv.Perm (Fin m)) (f : Equiv.Perm (Fin m) → F) :
    permCoeffGen (π * σ) f = permCoeffGen π (permCoeffGen σ f) := by
  funext τ
  simp only [permCoeffGen_apply, _root_.mul_inv_rev, mul_assoc]

lemma permCoeffGen_one (f : Equiv.Perm (Fin m) → F) :
    permCoeffGen (1 : Equiv.Perm (Fin m)) f = f := by
  funext τ
  simp only [permCoeffGen_apply, inv_one, one_mul]

lemma permCoeffGen_inv_cancel (π : Equiv.Perm (Fin m))
    (f : Equiv.Perm (Fin m) → F) :
    permCoeffGen π (permCoeffGen π⁻¹ f) = f := by
  rw [← permCoeffGen_mul, mul_inv_cancel, permCoeffGen_one]

lemma revPerm_sq : ((Fin.revPerm : Equiv.Perm (Fin m)) *
    (Fin.revPerm : Equiv.Perm (Fin m))) = 1 := by
  ext i
  simp only [Equiv.Perm.mul_apply, Fin.revPerm_apply, Fin.rev_rev,
    Equiv.Perm.one_apply]

lemma revCoeffGen_invol (f : Equiv.Perm (Fin m) → F) :
    revCoeffGen (revCoeffGen f) = f := by
  funext σ
  simp only [revCoeffGen_apply]
  rw [mul_assoc, revPerm_sq, mul_one]

/-! ## Evaluation under variable relabelling -/

lemma evalMap_permCoeffGen (π : Equiv.Perm (Fin m))
    (f : Equiv.Perm (Fin m) → F) (x : Fin m → M2 F) :
    evalMap (permCoeffGen π f) x = evalMap f (fun i => x (π i)) := by
  have h : evalMap (permCoeffGen π f) x =
      evalMap (fun σ => f (π⁻¹ * σ)) x := rfl
  rw [h, evalMap_apply, evalMap_apply]
  rw [← Equiv.sum_comp (Equiv.mulLeft π⁻¹)
      (fun τ => f τ • (List.ofFn fun i : Fin m => (fun j => x (π j)) (τ i)).prod)]
  refine Finset.sum_congr rfl ?_
  intro σ _
  have hmul : (Equiv.mulLeft π⁻¹) σ = π⁻¹ * σ := rfl
  rw [hmul]
  have hlist : (List.ofFn fun i : Fin m => x (σ i)) =
      (List.ofFn fun i : Fin m =>
        (fun j => x (π j)) ((π⁻¹ * σ) i)) := by
    apply congrArg List.ofFn
    funext i
    simp only [Equiv.Perm.mul_apply]
    rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply]
  rw [hlist]

/-- Variable relabelling preserves the f-ZPD property. -/
theorem isFZPDGen_permCoeffGen (π : Equiv.Perm (Fin m))
    {f : Equiv.Perm (Fin m) → F} (hf : IsFZPDGen f) :
    IsFZPDGen (permCoeffGen π f) := by
  intro φ hφ
  -- transport φ along the slot permutation π
  let φ' : WGen F m := φ.domDomCongr π.symm
  have hφ' : ∀ y : Fin m → M2 F, evalMap f y = 0 → φ' y = 0 := by
    intro y hy
    have hz : evalMap (permCoeffGen π f) (fun i => y (π.symm i)) = 0 := by
      rw [evalMap_permCoeffGen]
      have hy' : (fun i => (fun j => y (π.symm j)) (π i)) = y := by
        funext i
        simp only [Equiv.symm_apply_apply]
      rw [hy', hy]
    exact hφ (fun i => y (π.symm i)) hz
  obtain ⟨τ, hτ⟩ := hf φ' hφ'
  refine ⟨τ, fun x => ?_⟩
  have hx := hτ (fun i => x (π i))
  have hleft : φ' (fun i => x (π i)) = φ x := by
    simp only [φ', MultilinearMap.domDomCongr_apply]
    congr 1
    funext i
    simp only [Equiv.apply_symm_apply]
  have hright : evalMap f (fun i => x (π i)) = evalMap (permCoeffGen π f) x :=
    (evalMap_permCoeffGen π f x).symm
  rw [← hleft, ← hright]
  exact hx

theorem isFZPDGen_permCoeffGen_iff (π : Equiv.Perm (Fin m))
    (f : Equiv.Perm (Fin m) → F) :
    IsFZPDGen (permCoeffGen π f) ↔ IsFZPDGen f := by
  constructor
  · intro h
    have h' := isFZPDGen_permCoeffGen π⁻¹ h
    have hcancel : permCoeffGen π⁻¹ (permCoeffGen π f) = f := by
      rw [← permCoeffGen_mul, inv_mul_cancel, permCoeffGen_one]
    rw [hcancel] at h'
    exact h'
  · exact isFZPDGen_permCoeffGen π

/-! ## Evaluation under word reversal -/

lemma list_prod_map_transpose (l : List (M2 F)) :
    (l.map Matrix.transpose).prod = (l.reverse.prod).transpose := by
  induction l with
  | nil =>
      simp only [List.map_nil, List.reverse_nil, List.prod_nil, Matrix.transpose_one]
  | cons a l ih =>
      rw [List.map_cons, List.prod_cons, List.reverse_cons, List.prod_append,
        List.prod_singleton, Matrix.transpose_mul, ih]

lemma ofFn_revPerm {α : Type*} {m : ℕ} (g : Fin m → α) :
    List.ofFn (fun i => g (Fin.revPerm i)) = (List.ofFn g).reverse := by
  induction m with
  | zero => simp only [List.ofFn_zero, List.reverse_nil]
  | succ n ih =>
      rw [List.ofFn_succ, List.ofFn_succ, List.reverse_cons]
      rw [Fin.revPerm_apply]
      have hrev0 : (Fin.rev (0 : Fin (n + 1))) = Fin.last n := Fin.rev_zero n
      rw [hrev0]
      have h2 : (fun i : Fin n => g (Fin.revPerm (Fin.succ i))) =
          fun i : Fin n => (fun j : Fin n => g (Fin.castSucc j)) (Fin.revPerm i) := by
        funext i
        rw [Fin.revPerm_apply, Fin.rev_succ, Fin.revPerm_apply]
      rw [h2]
      have h3 : List.ofFn (fun i : Fin n =>
            (fun j : Fin n => g (Fin.castSucc j)) (Fin.revPerm i)) =
          (List.ofFn fun j : Fin n => g (Fin.castSucc j)).reverse :=
        ih (fun j : Fin n => g (Fin.castSucc j))
      rw [h3]
      have hsplit : (List.ofFn g).reverse =
          g (Fin.last n) :: (List.ofFn fun j : Fin n => g (Fin.castSucc j)).reverse := by
        rw [List.ofFn_succ', List.concat_eq_append, List.reverse_append,
          List.reverse_singleton, List.singleton_append]
      have hright : (List.ofFn g).reverse =
          (List.ofFn fun i : Fin n => g (Fin.succ i)).reverse ++ [g 0] := by
        rw [List.ofFn_succ, List.reverse_cons]
      rw [← hsplit, hright]


/-! ## Evaluation under word reversal -/

lemma wordMap_transpose (σ : Equiv.Perm (Fin m)) (x : Fin m → M2 F) :
    wordMap σ (fun i => (x i)ᵀ) = (wordMap (σ * (Fin.revPerm : Equiv.Perm (Fin m))) x)ᵀ := by
  rw [wordMap_apply, wordMap_apply]
  have hmap : (List.ofFn fun i : Fin m => (x (σ i))ᵀ) =
      (List.ofFn fun i : Fin m => x (σ i)).map Matrix.transpose := by
    rw [List.map_ofFn]
    rfl
  rw [hmap, list_prod_map_transpose]
  rw [← ofFn_revPerm (fun i : Fin m => x (σ i))]
  have hlist : (List.ofFn fun i : Fin m => x (σ (Fin.revPerm i))) =
      (List.ofFn fun i : Fin m => x ((σ * (Fin.revPerm : Equiv.Perm (Fin m))) i)) := by
    apply congrArg List.ofFn
    funext i
    rw [Equiv.Perm.mul_apply]
  rw [hlist]

lemma transpose_sum {ι : Type*} (s : Finset ι) (g : ι → M2 F) :
    (∑ i ∈ s, g i)ᵀ = ∑ i ∈ s, (g i)ᵀ := by
  ext i j
  rw [Matrix.transpose_apply, Matrix.sum_apply, Matrix.sum_apply]
  rfl

lemma transpose_smul_mat (c : F) (M : M2 F) : (c • M)ᵀ = c • Mᵀ := by
  ext i j
  simp only [Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul]

lemma evalMap_revCoeffGen (f : Equiv.Perm (Fin m) → F)
    (x : Fin m → M2 F) :
    evalMap (revCoeffGen f) x = (evalMap f (fun i => (x i)ᵀ))ᵀ := by
  rw [evalMap_apply, evalMap_apply, transpose_sum]
  have hterm : ∀ σ : Equiv.Perm (Fin m),
      (f σ • (List.ofFn fun i : Fin m => (x (σ i))ᵀ).prod)ᵀ =
        f σ • wordMap (σ * (Fin.revPerm : Equiv.Perm (Fin m))) x := by
    intro σ
    rw [transpose_smul_mat]
    congr 1
    rw [← wordMap_apply (F := F) (σ := σ) (x := fun i => (x i)ᵀ)]
    rw [wordMap_transpose, Matrix.transpose_transpose]
  rw [Finset.sum_congr rfl (fun σ _ => hterm σ)]
  rw [← Equiv.sum_comp (Equiv.mulRight (Fin.revPerm : Equiv.Perm (Fin m)))
      (fun τ => f τ • wordMap (τ * (Fin.revPerm : Equiv.Perm (Fin m))) x)]
  refine Finset.sum_congr rfl ?_
  intro σ _
  simp only [Equiv.coe_mulRight, revCoeffGen_apply]
  rw [← wordMap_apply (F := F) (σ := σ) (x := x)]
  congr 1
  rw [mul_assoc, revPerm_sq, mul_one]

/-- Word reversal preserves the f-ZPD property (via the transpose
anti-automorphism). -/
theorem isFZPDGen_revCoeffGen {f : Equiv.Perm (Fin m) → F}
    (hf : IsFZPDGen f) : IsFZPDGen (revCoeffGen f) := by
  intro φ hφ
  let transposeLM : M2 F →ₗ[F] M2 F :=
    { toFun := fun X => Xᵀ
      map_add' := fun X Y => Matrix.transpose_add X Y
      map_smul' := fun c X => transpose_smul_mat c X }
  let φ' : WGen F m := φ.compLinearMap (fun _ : Fin m => transposeLM)
  have hφ'_apply : ∀ y : Fin m → M2 F, φ' y = φ (fun i => (y i)ᵀ) := by
    intro y
    rw [show φ' = φ.compLinearMap (fun _ : Fin m => transposeLM) from rfl,
      MultilinearMap.compLinearMap_apply]
    rfl
  have hφ' : ∀ y : Fin m → M2 F, evalMap f y = 0 → φ' y = 0 := by
    intro y hy
    have hz : evalMap (revCoeffGen f) (fun i => (y i)ᵀ) = 0 := by
      rw [evalMap_revCoeffGen]
      have hy' : (fun i => ((y i)ᵀ)ᵀ) = y := by
        funext i
        rw [Matrix.transpose_transpose]
      rw [hy', hy, Matrix.transpose_zero]
    rw [hφ'_apply]
    exact hφ (fun i => (y i)ᵀ) hz
  obtain ⟨τ, hτ⟩ := hf φ' hφ'
  refine ⟨τ.comp transposeLM, fun x => ?_⟩
  have hx := hτ (fun i => (x i)ᵀ)
  have hleft : φ' (fun i => (x i)ᵀ) = φ x := by
    rw [hφ'_apply]
    simp only [Matrix.transpose_transpose]
  have hright : evalMap f (fun i => (x i)ᵀ) =
      (evalMap (revCoeffGen f) x)ᵀ := by
    rw [evalMap_revCoeffGen, Matrix.transpose_transpose]
  change φ' (fun i => (x i)ᵀ) = τ ((evalMap (revCoeffGen f) x)ᵀ)
  rw [← hright]
  exact hx

theorem isFZPDGen_revCoeffGen_iff (f : Equiv.Perm (Fin m) → F) :
    IsFZPDGen (revCoeffGen f) ↔ IsFZPDGen f := by
  constructor
  · intro h
    have h' := isFZPDGen_revCoeffGen h
    rw [revCoeffGen_invol] at h'
    exact h'
  · exact isFZPDGen_revCoeffGen

/-! ## Scaling and addition of identities -/

lemma evalMap_scalarCoeff (c : F) (f : Equiv.Perm (Fin m) → F)
    (x : Fin m → M2 F) :
    evalMap (scalarCoeff c f) x = c • evalMap f x := by
  rw [evalMap_apply, evalMap_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl ?_
  intro σ _
  rw [scalarCoeff_apply, smul_smul]

theorem isFZPDGen_scalarCoeff_iff (c : F) (hc : c ≠ 0)
    (f : Equiv.Perm (Fin m) → F) :
    IsFZPDGen (scalarCoeff c f) ↔ IsFZPDGen f := by
  have hzero : ∀ x : Fin m → M2 F,
      evalMap (scalarCoeff c f) x = 0 ↔ evalMap f x = 0 := by
    intro x
    rw [evalMap_scalarCoeff]
    constructor
    · intro h
      exact (smul_eq_zero.mp h).resolve_left hc
    · intro h
      rw [h, smul_zero]
  constructor
  · intro H φ hφ
    obtain ⟨τ, hτ⟩ := H φ (by
      intro x hx
      exact hφ x ((hzero x).mp hx))
    refine ⟨c • τ, fun x => ?_⟩
    rw [LinearMap.smul_apply, smul_eq_mul, ← smul_eq_mul, ← map_smul,
      ← evalMap_scalarCoeff, ← hτ x]
  · intro H φ hφ
    obtain ⟨τ, hτ⟩ := H φ (by
      intro x hx
      exact hφ x ((hzero x).mpr hx))
    refine ⟨c⁻¹ • τ, fun x => ?_⟩
    rw [LinearMap.smul_apply, smul_eq_mul, evalMap_scalarCoeff, map_smul,
      smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hc, one_mul, hτ x]

lemma evalMap_add' (f g : Equiv.Perm (Fin m) → F) (x : Fin m → M2 F) :
    evalMap (f + g) x = evalMap f x + evalMap g x := by
  rw [evalMap_apply, evalMap_apply, evalMap_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro σ _
  rw [Pi.add_apply, add_smul]

theorem isFZPDGen_add_identity_iff (f h : Equiv.Perm (Fin m) → F)
    (hh : ∀ x : Fin m → M2 F, evalMap h x = 0) :
    IsFZPDGen (f + h) ↔ IsFZPDGen f := by
  have hval : ∀ x : Fin m → M2 F, evalMap (f + h) x = evalMap f x := by
    intro x
    rw [evalMap_add', hh x, add_zero]
  constructor
  · intro H φ hφ
    obtain ⟨τ, hτ⟩ := H φ (by
      intro x hx
      rw [hval x] at hx
      exact hφ x hx)
    refine ⟨τ, fun x => ?_⟩
    rw [hτ x, hval x]
  · intro H φ hφ
    obtain ⟨τ, hτ⟩ := H φ (by
      intro x hx
      apply hφ x
      rw [hval x]
      exact hx)
    refine ⟨τ, fun x => ?_⟩
    rw [hτ x]
    rw [hval x]

/-! ## Conjugation symmetry -/

/-- The linear map `X ↦ P * X * Q`. -/
noncomputable def conjLin (P Q : M2 F) : M2 F →ₗ[F] M2 F where
  toFun X := P * X * Q
  map_add' X Y := by
    rw [Matrix.mul_add, Matrix.add_mul]
  map_smul' c X := by
    rw [Matrix.mul_smul, Matrix.smul_mul]
    rfl

@[simp] lemma conjLin_apply (P Q X : M2 F) :
    conjLin P Q X = P * X * Q := rfl

lemma smul_mul_mat (c : F) (A B : M2 F) : (c • A) * B = c • (A * B) := by
  ext i j
  simp only [Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro k _
  ring

lemma mul_smul_mat (c : F) (A B : M2 F) : A * (c • B) = c • (A * B) := by
  ext i j
  simp only [Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro k _
  ring

lemma list_prod_conj (P Q : M2 F) (hPQ : P * Q = 1) (hQP : Q * P = 1)
    (l : List (M2 F)) :
    (l.map fun X => P * X * Q).prod = P * l.prod * Q := by
  induction l with
  | nil =>
      simp only [List.map_nil, List.prod_nil]
      rw [Matrix.mul_one, hPQ]
  | cons a l ih =>
      rw [List.map_cons, List.prod_cons, ih]
      calc (P * a * Q) * (P * l.prod * Q)
          = P * (a * (Q * (P * (l.prod * Q)))) := by simp only [Matrix.mul_assoc]
        _ = P * (a * (l.prod * Q)) := by
              rw [← Matrix.mul_assoc Q P (l.prod * Q), hQP, Matrix.one_mul]
        _ = P * (a * l.prod) * Q := by simp only [Matrix.mul_assoc]

lemma wordMap_conj (P Q : M2 F) (hPQ : P * Q = 1) (hQP : Q * P = 1)
    (σ : Equiv.Perm (Fin m)) (x : Fin m → M2 F) :
    wordMap σ (fun i => P * x i * Q) = P * wordMap σ x * Q := by
  rw [wordMap_apply, wordMap_apply]
  have hmap : (List.ofFn fun i : Fin m => P * x (σ i) * Q) =
      (List.ofFn fun i : Fin m => x (σ i)).map (fun X => P * X * Q) := by
    rw [List.map_ofFn]
    rfl
  rw [hmap, list_prod_conj P Q hPQ hQP]

lemma evalMap_conjTuple (P Q : M2 F) (hPQ : P * Q = 1) (hQP : Q * P = 1)
    (f : Equiv.Perm (Fin m) → F) (x : Fin m → M2 F) :
    evalMap f (fun i => P * x i * Q) = P * evalMap f x * Q := by
  rw [evalMap_apply, evalMap_apply, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl ?_
  intro σ _
  rw [← wordMap_apply (F := F) (σ := σ) (x := fun i => P * x i * Q),
    ← wordMap_apply (F := F) (σ := σ) (x := x)]
  rw [wordMap_conj P Q hPQ hQP σ x]
  calc f σ • (P * wordMap σ x * Q)
      = (f σ • (P * wordMap σ x)) * Q := by rw [← smul_mul_mat]
    _ = (P * (f σ • wordMap σ x)) * Q := by rw [← mul_smul_mat]
    _ = P * (f σ • wordMap σ x) * Q := rfl

lemma conjLin_conjLin (P Q : M2 F) (hPQ : P * Q = 1) (hQP : Q * P = 1)
    (X : M2 F) : conjLin Q P (conjLin P Q X) = X := by
  simp only [conjLin_apply]
  calc Q * (P * X * Q) * P
      = Q * (P * (X * (Q * P))) := by simp only [Matrix.mul_assoc]
    _ = Q * (P * X) := by rw [hQP, Matrix.mul_one]
    _ = (Q * P) * X := by rw [Matrix.mul_assoc]
    _ = X := by rw [hQP, Matrix.one_mul]

lemma evalMap_conjTuple_eq_zero_iff (P Q : M2 F) (hPQ : P * Q = 1)
    (hQP : Q * P = 1) (f : Equiv.Perm (Fin m) → F) (x : Fin m → M2 F) :
    evalMap f (fun i => P * x i * Q) = 0 ↔ evalMap f x = 0 := by
  rw [evalMap_conjTuple P Q hPQ hQP]
  constructor
  · intro h
    have h' : conjLin Q P (conjLin P Q (evalMap f x)) = 0 := by
      rw [conjLin_apply P Q (evalMap f x)]
      have hc := congrArg (conjLin Q P) h
      rw [map_zero] at hc
      exact hc
    rw [conjLin_conjLin P Q hPQ hQP] at h'
    exact h'
  · intro h
    rw [h, Matrix.mul_zero, Matrix.zero_mul]

/-- Zero-preserving functionals form a space stable under simultaneous
conjugation of all slots. -/
theorem zeroPres_conj (P Q : M2 F) (hPQ : P * Q = 1) (hQP : Q * P = 1)
    {f : Equiv.Perm (Fin m) → F} {φ : WGen F m}
    (hφ : ∀ x : Fin m → M2 F, evalMap f x = 0 → φ x = 0) :
    ∀ x : Fin m → M2 F, evalMap f x = 0 → φ (fun i => P * x i * Q) = 0 := by
  intro x hx
  have hz : evalMap f (fun i => P * x i * Q) = 0 := by
    rw [evalMap_conjTuple P Q hPQ hQP, hx, Matrix.mul_zero, Matrix.zero_mul]
  exact hφ (fun i => P * x i * Q) hz

end Zpd.FZPDM2.M8
