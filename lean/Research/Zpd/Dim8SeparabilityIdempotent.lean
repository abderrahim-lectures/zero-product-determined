import Research.Zpd.Dim8AzumayaSeparable
import Research.Zpd.Dim8Hochschild

/-!
# Separability idempotents for separable algebras

Combines the Azumaya separability idempotent of a finite-dimensional central
simple algebra over its center with a separability idempotent of the center
extension to produce a separability idempotent over the base field.
-/

open scoped TensorProduct
open LinearMap

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

universe u v w

namespace Zpd
namespace SepComposite

section Reindex

variable {F A : Type*} [Field F] [Ring A] [Algebra F A]

/-- A separability idempotent indexed by an arbitrary finite type can be
reindexed to match the `Fin n` shape of `ZpdHoch.HasSeparabilityIdempotent`. -/
lemma hasSeparabilityIdempotent_of_finite_index {ι : Type*} [Fintype ι]
    (p q : ι → A)
    (hmul : ∑ i, p i * q i = 1)
    (htwist : ∀ x : A,
      (∑ i, (x * p i) ⊗ₜ[F] q i) = ∑ i, p i ⊗ₜ[F] (q i * x)) :
    ZpdHoch.HasSeparabilityIdempotent F A := by
  classical
  let e := Fintype.equivFin ι
  let p' : Fin (Fintype.card ι) → A := fun j => p (e.symm j)
  let q' : Fin (Fintype.card ι) → A := fun j => q (e.symm j)
  have hsum' : (∑ j, p' j * q' j) = ∑ i, p i * q i := by
    exact (Fintype.sum_equiv e (fun i => p i * q i) (fun j => p' j * q' j)
      (fun i => by simp only [p', q', Equiv.symm_apply_apply])).symm
  have htw' : ∀ x : A,
      (∑ j, (x * p' j) ⊗ₜ[F] q' j) = ∑ j, p' j ⊗ₜ[F] (q' j * x) := by
    intro x
    have h := htwist x
    have hL : (∑ j, (x * p' j) ⊗ₜ[F] q' j) =
        ∑ i, (x * p i) ⊗ₜ[F] q i := by
      exact (Fintype.sum_equiv e (fun i => (x * p i) ⊗ₜ[F] q i)
        (fun j => (x * p' j) ⊗ₜ[F] q' j)
        (fun i => by simp only [p', q', Equiv.symm_apply_apply])).symm
    have hR : (∑ j, p' j ⊗ₜ[F] (q' j * x)) =
        ∑ i, p i ⊗ₜ[F] (q i * x) := by
      exact (Fintype.sum_equiv e (fun i => p i ⊗ₜ[F] (q i * x))
        (fun j => p' j ⊗ₜ[F] (q' j * x))
        (fun i => by simp only [p', q', Equiv.symm_apply_apply])).symm
    rw [hL, hR]
    exact h
  exact ⟨Fintype.card ι, p', q', by rw [hsum', hmul], htw'⟩

end Reindex

end SepComposite
end Zpd

namespace Zpd
namespace SepComposite

section Composite

variable {F Z A : Type*} [Field F] [Field Z] [Algebra F Z]
  [FiniteDimensional F Z] [Algebra.IsSeparable F Z]
  [Ring A] [Algebra F A] [Algebra Z A] [IsScalarTower F Z A]

/-- The transfer map `θ_Z : A ⊗_Z A → A ⊗_F A` built from a trace-dual
basis of `Z/F`: on pure tensors, `u ⊗_Z v ↦ ∑ k (b_k u) ⊗_F (b'_k v)`. -/
noncomputable def thetaZ {κ : Type*} [Fintype κ] [DecidableEq κ]
    (b : Module.Basis κ F Z) :
    (A ⊗[Z] A) →ₗ[Z] (A ⊗[F] A) := by
  classical
  -- The Z-bilinear pairing on `A × A`.
  let f : A →ₗ[Z] A →ₗ[Z] (A ⊗[F] A) :=
  { toFun := fun u =>
    { toFun := fun v =>
        ∑ k : κ, (algebraMap Z A (b k) * u) ⊗ₜ[F]
          (algebraMap Z A (b.traceDual k) * v)
      map_add' := by
        intro v₁ v₂
        simp only [mul_add, TensorProduct.tmul_add, Finset.sum_add_distrib]
      map_smul' := by
        intro z v
        rw [RingHom.id_apply]
        rw [Algebra.smul_def z v]
        change (∑ k : κ, (algebraMap Z A (b k) * u) ⊗ₜ[F]
            (algebraMap Z A (b.traceDual k) * (algebraMap Z A z * v))) =
          z • (∑ k : κ,
            (algebraMap Z A (b k) * u) ⊗ₜ[F]
              (algebraMap Z A (b.traceDual k) * v))
        let Lu : Z →ₗ[F] A :=
          { toFun := fun z₁ => algebraMap Z A z₁ * u
            map_add' := by
              intro z₁ z₂
              rw [map_add, add_mul]
            map_smul' := by
              intro c z₁
              rw [Algebra.smul_def c z₁, RingHom.id_apply, Algebra.smul_def c,
                map_mul, IsScalarTower.algebraMap_apply F Z A, mul_assoc] }
        let Lv : Z →ₗ[F] A :=
          { toFun := fun z₂ => algebraMap Z A z₂ * v
            map_add' := by
              intro z₁ z₂
              rw [map_add, add_mul]
            map_smul' := by
              intro c z₁
              rw [Algebra.smul_def c z₁, RingHom.id_apply, Algebra.smul_def c,
                map_mul, IsScalarTower.algebraMap_apply F Z A, mul_assoc] }
        let ψ : Z ⊗[F] Z →ₗ[F] A ⊗[F] A :=
          TensorProduct.map (R := F) (R₂ := F) (σ₁₂ := RingHom.id F) Lu Lv
        have h := Zpd.SplitSimpleAux.traceDual_twist_sum (F := F) (K := Z) b z
        have hψ := congrArg (fun w => ψ w) h
        simp only [map_sum, ψ, TensorProduct.map_tmul, Lu, Lv,
          LinearMap.coe_mk, AddHom.coe_mk] at hψ
        calc
          (∑ k : κ, (algebraMap Z A (b k) * u) ⊗ₜ[F]
              (algebraMap Z A (b.traceDual k) * (algebraMap Z A z * v)))
              = ∑ k : κ, (algebraMap Z A (b k) * u) ⊗ₜ[F]
                  (algebraMap Z A (b.traceDual k * z) * v) := by
                refine Finset.sum_congr rfl (fun k _ => ?_)
                rw [← mul_assoc, ← map_mul]
          _ = ∑ k : κ, (algebraMap Z A (z * b k) * u) ⊗ₜ[F]
                  (algebraMap Z A (b.traceDual k) * v) := hψ.symm
          _ = z • (∑ k : κ,
                (algebraMap Z A (b k) * u) ⊗ₜ[F]
                  (algebraMap Z A (b.traceDual k) * v)) := by
                rw [Finset.smul_sum]
                refine Finset.sum_congr rfl (fun k _ => ?_)
                rw [TensorProduct.smul_tmul', Algebra.smul_def, ← mul_assoc,
                  ← map_mul]
      }
    map_add' := by
      intro u₁ u₂
      ext v
      change (∑ k : κ, (algebraMap Z A (b k) * (u₁ + u₂)) ⊗ₜ[F]
          (algebraMap Z A (b.traceDual k) * v)) =
        (∑ k : κ, (algebraMap Z A (b k) * u₁) ⊗ₜ[F]
          (algebraMap Z A (b.traceDual k) * v)) +
        (∑ k : κ, (algebraMap Z A (b k) * u₂) ⊗ₜ[F]
          (algebraMap Z A (b.traceDual k) * v))
      simp only [mul_add, TensorProduct.add_tmul, Finset.sum_add_distrib]
    map_smul' := by
      intro z u
      ext v
      simp only [LinearMap.smul_apply, RingHom.id_apply]
      rw [Algebra.smul_def z u]
      change (∑ k : κ, (algebraMap Z A (b k) * (algebraMap Z A z * u)) ⊗ₜ[F]
          (algebraMap Z A (b.traceDual k) * v)) =
        z • (∑ k : κ,
          (algebraMap Z A (b k) * u) ⊗ₜ[F]
            (algebraMap Z A (b.traceDual k) * v))
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [TensorProduct.smul_tmul', Algebra.smul_def, ← mul_assoc, ← map_mul]
      rw [mul_comm (b k) z, map_mul, mul_assoc] }
  exact TensorProduct.lift (R := Z) (R₂ := Z) (σ₁₂ := RingHom.id Z) f

@[simp]
lemma thetaZ_tmul {κ : Type*} [Fintype κ] [DecidableEq κ]
    (b : Module.Basis κ F Z) (u v : A) :
    thetaZ (Z := Z) (A := A) b (u ⊗ₜ[Z] v) =
      ∑ k : κ, (algebraMap Z A (b k) * u) ⊗ₜ[F]
        (algebraMap Z A (b.traceDual k) * v) := by
  simp only [thetaZ, TensorProduct.lift.tmul, LinearMap.coe_mk, AddHom.coe_mk]

end Composite

end SepComposite
end Zpd

namespace Zpd
namespace SepComposite

section Composite

variable {F Z A : Type*} [Field F] [Field Z] [Algebra F Z]
  [FiniteDimensional F Z] [Algebra.IsSeparable F Z]
  [Ring A] [Algebra F A] [Algebra Z A] [IsScalarTower F Z A]

/-- **Composite separability idempotent.**  If `A` is a finite-dimensional
central simple `Z`-algebra and `Z/F` is a finite separable field extension,
then `A` has a separability idempotent over `F`. -/
theorem hasSeparabilityIdempotent_of_centralSimple
    [Algebra.IsCentral Z A] [IsSimpleRing A] [FiniteDimensional Z A] :
    ZpdHoch.HasSeparabilityIdempotent F A := by
  classical
  let κ := Fin (Module.finrank F Z)
  let b : Module.Basis κ F Z := Module.finBasis F Z
  have hZ_mul : (∑ k : κ, b k * b.traceDual k) = 1 :=
    Zpd.SplitSimpleAux.sum_mul_traceDual_eq_one (F := F) (K := Z) b
  obtain ⟨ι, hι, p, q, hA_mul, hA_twist⟩ :=
    Zpd.AzumayaSep.exists_separabilityIdempotent_of_centralSimple Z A
  letI : Fintype ι := hι
  let P : κ × ι → A :=
    fun ki => algebraMap Z A (b ki.1) * p ki.2
  let Q : κ × ι → A :=
    fun ki => algebraMap Z A (b.traceDual ki.1) * q ki.2
  have hmul : (∑ ki : κ × ι, P ki * Q ki) = 1 := by
    rw [Fintype.sum_prod_type]
    calc
      (∑ k : κ, ∑ i : ι, P (k, i) * Q (k, i))
          = ∑ k : κ, ∑ i : ι,
              algebraMap Z A (b k * b.traceDual k) * (p i * q i) := by
            refine Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun i _ => ?_))
            dsimp only [P, Q]
            calc
              (algebraMap Z A (b k) * p i) *
                  (algebraMap Z A (b.traceDual k) * q i)
                  = algebraMap Z A (b k) *
                      (p i * algebraMap Z A (b.traceDual k)) * q i := by
                    noncomm_ring
              _ = algebraMap Z A (b k) *
                      (algebraMap Z A (b.traceDual k) * p i) * q i := by
                    rw [Algebra.commutes (b.traceDual k) (p i)]
              _ = (algebraMap Z A (b k) * algebraMap Z A (b.traceDual k)) *
                      (p i * q i) := by
                    noncomm_ring
              _ = algebraMap Z A (b k * b.traceDual k) * (p i * q i) := by
                    rw [map_mul]
      _ = ∑ k : κ, algebraMap Z A (b k * b.traceDual k) := by
            refine Finset.sum_congr rfl (fun k _ => ?_)
            rw [← Finset.mul_sum, hA_mul, mul_one]
      _ = algebraMap Z A (∑ k : κ, b k * b.traceDual k) := by
            rw [map_sum]
      _ = 1 := by
            rw [hZ_mul, map_one]
  have htwist : ∀ x : A,
      (∑ ki : κ × ι, (x * P ki) ⊗ₜ[F] Q ki) =
        ∑ ki : κ × ι, P ki ⊗ₜ[F] (Q ki * x) := by
    intro x
    have h := congrArg (fun w => thetaZ (Z := Z) (A := A) b w) (hA_twist x)
    simp only [map_sum, thetaZ_tmul] at h
    calc
      (∑ ki : κ × ι, (x * P ki) ⊗ₜ[F] Q ki)
          = ∑ k : κ, ∑ i : ι,
              (x * (algebraMap Z A (b k) * p i)) ⊗ₜ[F]
                (algebraMap Z A (b.traceDual k) * q i) := by
            rw [Fintype.sum_prod_type]
      _ = ∑ k : κ, ∑ i : ι,
              (algebraMap Z A (b k) * (x * p i)) ⊗ₜ[F]
                (algebraMap Z A (b.traceDual k) * q i) := by
            refine Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun i _ => ?_))
            congr 1
            rw [← mul_assoc, ← Algebra.commutes (b k) x, mul_assoc]
      _ = ∑ i : ι, ∑ k : κ,
              (algebraMap Z A (b k) * (x * p i)) ⊗ₜ[F]
                (algebraMap Z A (b.traceDual k) * q i) := by
            rw [Finset.sum_comm]
      _ = ∑ i : ι, ∑ k : κ,
              (algebraMap Z A (b k) * p i) ⊗ₜ[F]
                (algebraMap Z A (b.traceDual k) * (q i * x)) := h
      _ = ∑ i : ι, ∑ k : κ,
              (algebraMap Z A (b k) * p i) ⊗ₜ[F]
                ((algebraMap Z A (b.traceDual k) * q i) * x) := by
            refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun k _ => ?_))
            rw [mul_assoc]
      _ = ∑ k : κ, ∑ i : ι,
              (algebraMap Z A (b k) * p i) ⊗ₜ[F]
                ((algebraMap Z A (b.traceDual k) * q i) * x) := by
            rw [Finset.sum_comm]
      _ = ∑ ki : κ × ι, P ki ⊗ₜ[F] (Q ki * x) := by
            rw [Fintype.sum_prod_type]
  exact hasSeparabilityIdempotent_of_finite_index P Q hmul htwist

end Composite

end SepComposite
end Zpd

namespace Zpd
namespace SepComposite

section DivisionCenter

/-- The canonical algebra structure on a division algebra `D` over its center
`Subalgebra.center F D`. -/
noncomputable instance centerAlgebraDiv (F D : Type*) [Field F] [DivisionRing D]
    [Algebra F D] : Algebra (Subalgebra.center F D) D where
  algebraMap :=
    { toFun := fun z => (z : D)
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  commutes' := fun z x => (Subalgebra.mem_center_iff.mp z.2 x).symm
  smul_def' := fun _ _ => rfl

/-- A division algebra is central over its `F`-center. -/
instance centerIsCentralDiv (F D : Type*) [Field F] [DivisionRing D] [Algebra F D] :
    Algebra.IsCentral (Subalgebra.center F D) D := by
  refine ⟨fun x hx => ?_⟩
  rw [Algebra.mem_bot]
  refine ⟨⟨x, ?_⟩, rfl⟩
  rw [Subalgebra.mem_center_iff]
  intro b
  exact Subalgebra.mem_center_iff.mp hx b

/-- A matrix algebra over a finite-dimensional division `F`-algebra whose
center is separable over `F` has a separability idempotent over `F`. -/
theorem hasSeparabilityIdempotent_of_division_matrix {F D : Type*} [Field F]
    [DivisionRing D] [Algebra F D] [FiniteDimensional F D]
    (n : ℕ) [NeZero n]
    (hsep : Algebra.IsSeparable F (Subalgebra.center F D)) :
    ZpdHoch.HasSeparabilityIdempotent F (Matrix (Fin n) (Fin n) D) := by
  haveI : IsScalarTower F (Subalgebra.center F D) D := by
    apply IsScalarTower.of_algebraMap_eq
    intro r
    rfl
  haveI : IsScalarTower F (Subalgebra.center F D) (Matrix (Fin n) (Fin n) D) := by
    apply IsScalarTower.of_algebraMap_eq
    intro r
    ext i j
    rfl
  haveI : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩⟩
  haveI : Algebra.IsCentral (Subalgebra.center F D) (Matrix (Fin n) (Fin n) D) :=
    Algebra.IsCentral.matrix (Subalgebra.center F D) D (Fin n)
  haveI : IsSimpleRing (Matrix (Fin n) (Fin n) D) :=
    IsSimpleRing.matrix (Fin n) D
  haveI : FiniteDimensional (Subalgebra.center F D) (Matrix (Fin n) (Fin n) D) :=
    Module.Finite.of_restrictScalars_finite F (Subalgebra.center F D)
      (Matrix (Fin n) (Fin n) D)
  exact @hasSeparabilityIdempotent_of_centralSimple F (Subalgebra.center F D)
    (Matrix (Fin n) (Fin n) D) _ _ _ _ hsep _ _ _ _ _ _ _

end DivisionCenter

end SepComposite
end Zpd


namespace Zpd
namespace SepComposite

section Transport

variable {F A B : Type*} [Field F] [Ring A] [Algebra F A]
  [Ring B] [Algebra F B]

/-- A separability idempotent transports along an `F`-algebra equivalence. -/
theorem hasSeparabilityIdempotent_of_algEquiv (e : A ≃ₐ[F] B)
    (h : ZpdHoch.HasSeparabilityIdempotent F A) :
    ZpdHoch.HasSeparabilityIdempotent F B := by
  classical
  obtain ⟨n, p, q, hmul, htwist⟩ := h
  refine ⟨n, fun i => e (p i), fun i => e (q i), ?_, ?_⟩
  · calc
      (∑ i, e (p i) * e (q i))
          = ∑ i, e (p i * q i) := by
            refine Finset.sum_congr rfl (fun i _ => ?_)
            rw [map_mul]
      _ = e (∑ i, p i * q i) := by rw [map_sum]
      _ = 1 := by rw [hmul, map_one]
  · intro x
    let y : A := e.symm x
    have hx : e y = x := e.apply_symm_apply x
    have h := congrArg (TensorProduct.map e.toLinearMap e.toLinearMap) (htwist y)
    simp only [map_sum, TensorProduct.map_tmul] at h
    calc
      (∑ i, (x * e (p i)) ⊗ₜ[F] e (q i))
          = ∑ i, (e y * e (p i)) ⊗ₜ[F] e (q i) := by rw [hx]
      _ = ∑ i, e (y * p i) ⊗ₜ[F] e (q i) := by
            refine Finset.sum_congr rfl (fun i _ => ?_)
            rw [map_mul]
      _ = ∑ i, e (p i) ⊗ₜ[F] e (q i * y) := h
      _ = ∑ i, e (p i) ⊗ₜ[F] (e (q i) * x) := by
            refine Finset.sum_congr rfl (fun i _ => ?_)
            rw [map_mul, hx]

end Transport

end SepComposite
end Zpd

namespace Zpd
namespace SepComposite

section Product

variable {F : Type*} [Field F] {ι : Type*} [Fintype ι]
  {A : ι → Type*} [∀ i, Ring (A i)] [∀ i, Algebra F (A i)]

/-- A finite product of algebras with separability idempotents over `F` has a
separability idempotent over `F`. -/
theorem hasSeparabilityIdempotent_pi
    (h : ∀ i, ZpdHoch.HasSeparabilityIdempotent F (A i)) :
    ZpdHoch.HasSeparabilityIdempotent F (Π i, A i) := by
  classical
  choose n p q hpq using h
  have hmul : ∀ i, (∑ j : Fin (n i), p i j * q i j) = 1 :=
    fun i => (hpq i).1
  have htwist : ∀ i (x : A i),
      (∑ j : Fin (n i), (x * p i j) ⊗ₜ[F] q i j) =
        ∑ j : Fin (n i), p i j ⊗ₜ[F] (q i j * x) :=
    fun i x => (hpq i).2 x
  let B := Π i, A i
  let P : (Σ i, Fin (n i)) → B :=
    fun s => Pi.single s.1 (p s.1 s.2)
  let Q : (Σ i, Fin (n i)) → B :=
    fun s => Pi.single s.1 (q s.1 s.2)
  have hmul_prod : (∑ s : Σ i, Fin (n i), P s * Q s) = 1 := by
    rw [Fintype.sum_sigma]
    calc
      (∑ i : ι, ∑ j : Fin (n i), P ⟨i, j⟩ * Q ⟨i, j⟩)
          = ∑ i : ι, Pi.single i (1 : A i) := by
            refine Finset.sum_congr rfl (fun i _ => ?_)
            have hterm : ∀ j : Fin (n i), P ⟨i, j⟩ * Q ⟨i, j⟩ =
                Pi.single i (p i j * q i j) := by
              intro j
              ext a
              by_cases ha : a = i
              · subst a
                change (Pi.single i (p i j) : B) i * (Pi.single i (q i j) : B) i =
                  Pi.single i (p i j * q i j) i
                rw [Pi.single_eq_same, Pi.single_eq_same, Pi.single_eq_same]
              · change (Pi.single i (p i j) : B) a * (Pi.single i (q i j) : B) a =
                  Pi.single i (p i j * q i j) a
                rw [Pi.single_eq_of_ne ha, Pi.single_eq_of_ne ha,
                  Pi.single_eq_of_ne ha, zero_mul]
            simp_rw [hterm]
            ext a
            by_cases ha : a = i
            · subst a
              rw [Finset.sum_apply]
              simp only [Pi.single_eq_same]
              exact hmul i
            · rw [Finset.sum_apply]
              trans 0
              · apply Finset.sum_eq_zero
                intro j _
                exact Pi.single_eq_of_ne ha (p i j * q i j)
              · exact (Pi.single_eq_of_ne ha (1 : A i)).symm
      _ = 1 := by
            ext a
            rw [Finset.sum_apply]
            rw [Finset.sum_eq_single a]
            · simp only [Pi.single_eq_same, Pi.one_apply]
            · intro b _ hba
              rw [Pi.single_eq_of_ne (Ne.symm hba)]
            · intro ha
              exact absurd (Finset.mem_univ a) ha
  let Φ : B ⊗[F] B ≃ₗ[F] (∀ i : ι, ∀ j : ι, A i ⊗[F] A j) :=
    (TensorProduct.piLeft (R := F) (N := B) (M := A)).trans
      (LinearEquiv.piCongrRight (fun i =>
        TensorProduct.piRight (R := F) (S := F) (N := A i) (M := A)))
  have hpiLeft (u v : B) (i : ι) :
      (TensorProduct.piLeft (R := F) (N := B) (M := A)) (u ⊗ₜ[F] v) i =
        u i ⊗ₜ[F] v := by
    simp only [TensorProduct.piLeft, LinearEquiv.trans_apply,
      LinearEquiv.piCongrRight_apply, TensorProduct.comm_tmul,
      TensorProduct.piRight_apply, TensorProduct.piRightHom_tmul]
  have hΦ_tmul (u v : B) (i j : ι) :
      Φ (u ⊗ₜ[F] v) i j = u i ⊗ₜ[F] v j := by
    dsimp only [Φ]
    rw [LinearEquiv.trans_apply, LinearEquiv.piCongrRight_apply]
    change (TensorProduct.piRight (R := F) (S := F) (N := A i) (M := A))
      ((TensorProduct.piLeft (R := F) (N := B) (M := A)) (u ⊗ₜ[F] v) i) j = _
    rw [hpiLeft u v i]
    change (TensorProduct.piRightHom F F (A i) A)
      ((u i) ⊗ₜ[F] v) j = _
    rw [TensorProduct.piRightHom_tmul]
  have hL_diag (x : B) (i : ι) :
      Φ (∑ s : Σ i, Fin (n i), (x * P s) ⊗ₜ[F] Q s) i i =
        ∑ k : Fin (n i), (x i * p i k) ⊗ₜ[F] q i k := by
    rw [map_sum]
    simp only [Finset.sum_apply]
    rw [Fintype.sum_sigma]
    rw [Finset.sum_eq_single i]
    · refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [hΦ_tmul]
      change (x i * (Pi.single i (p i k) : B) i) ⊗ₜ[F]
        ((Pi.single i (q i k) : B) i) = (x i * p i k) ⊗ₜ[F] q i k
      rw [Pi.single_eq_same, Pi.single_eq_same]
    · intro a _ hai
      apply Finset.sum_eq_zero
      intro k _
      rw [hΦ_tmul]
      have hzero : (Pi.single a (p a k) : B) i = 0 :=
        Pi.single_eq_of_ne (Ne.symm hai) (p a k)
      change (x i * (Pi.single a (p a k) : B) i) ⊗ₜ[F]
        ((Pi.single a (q a k) : B) i) = 0
      rw [hzero, mul_zero, TensorProduct.zero_tmul]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  have hL_off (x : B) {i j : ι} (hij : i ≠ j) :
      Φ (∑ s : Σ i, Fin (n i), (x * P s) ⊗ₜ[F] Q s) i j = 0 := by
    rw [map_sum]
    simp only [Finset.sum_apply]
    apply Finset.sum_eq_zero
    intro s _
    rw [hΦ_tmul]
    by_cases hsi : s.1 = i
    · have hsj : s.1 ≠ j := fun h => hij (hsi.symm.trans h)
      have hQzero : (Pi.single s.1 (q s.1 s.2) : B) j = 0 :=
        @Pi.single_eq_of_ne ι A _ _ s.1 j (Ne.symm hsj) (q s.1 s.2)
      change (x i * (Pi.single s.1 (p s.1 s.2) : B) i) ⊗ₜ[F]
        ((Pi.single s.1 (q s.1 s.2) : B) j) = 0
      rw [hQzero, TensorProduct.tmul_zero]
    · have hPzero : (Pi.single s.1 (p s.1 s.2) : B) i = 0 :=
        @Pi.single_eq_of_ne ι A _ _ s.1 i (Ne.symm hsi) (p s.1 s.2)
      change (x i * (Pi.single s.1 (p s.1 s.2) : B) i) ⊗ₜ[F]
        ((Pi.single s.1 (q s.1 s.2) : B) j) = 0
      rw [hPzero, mul_zero, TensorProduct.zero_tmul]
  have hR_diag (x : B) (i : ι) :
      Φ (∑ s : Σ i, Fin (n i), P s ⊗ₜ[F] (Q s * x)) i i =
        ∑ k : Fin (n i), p i k ⊗ₜ[F] (q i k * x i) := by
    rw [map_sum]
    simp only [Finset.sum_apply]
    rw [Fintype.sum_sigma]
    rw [Finset.sum_eq_single i]
    · refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [hΦ_tmul]
      change ((Pi.single i (p i k) : B) i) ⊗ₜ[F]
        (((Pi.single i (q i k) : B) * x) i) =
          p i k ⊗ₜ[F] (q i k * x i)
      change ((Pi.single i (p i k) : B) i) ⊗ₜ[F]
        ((Pi.single i (q i k) : B) i * x i) =
          p i k ⊗ₜ[F] (q i k * x i)
      rw [Pi.single_eq_same, Pi.single_eq_same]
    · intro a _ hai
      apply Finset.sum_eq_zero
      intro k _
      rw [hΦ_tmul]
      have hzero : (Pi.single a (p a k) : B) i = 0 :=
        Pi.single_eq_of_ne (Ne.symm hai) (p a k)
      change ((Pi.single a (p a k) : B) i) ⊗ₜ[F]
        (((Pi.single a (q a k) : B) * x) i) = 0
      rw [hzero, TensorProduct.zero_tmul]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  have hR_off (x : B) {i j : ι} (hij : i ≠ j) :
      Φ (∑ s : Σ i, Fin (n i), P s ⊗ₜ[F] (Q s * x)) i j = 0 := by
    rw [map_sum]
    simp only [Finset.sum_apply]
    apply Finset.sum_eq_zero
    intro s _
    rw [hΦ_tmul]
    by_cases hsi : s.1 = i
    · have hsj : s.1 ≠ j := fun h => hij (hsi.symm.trans h)
      have hQzero : (Pi.single s.1 (q s.1 s.2) : B) j = 0 :=
        @Pi.single_eq_of_ne ι A _ _ s.1 j (Ne.symm hsj) (q s.1 s.2)
      change ((Pi.single s.1 (p s.1 s.2) : B) i) ⊗ₜ[F]
        (((Pi.single s.1 (q s.1 s.2) : B) * x) j) = 0
      change ((Pi.single s.1 (p s.1 s.2) : B) i) ⊗ₜ[F]
        ((Pi.single s.1 (q s.1 s.2) : B) j * x j) = 0
      rw [hQzero, zero_mul, TensorProduct.tmul_zero]
    · have hPzero : (Pi.single s.1 (p s.1 s.2) : B) i = 0 :=
        @Pi.single_eq_of_ne ι A _ _ s.1 i (Ne.symm hsi) (p s.1 s.2)
      change ((Pi.single s.1 (p s.1 s.2) : B) i) ⊗ₜ[F]
        (((Pi.single s.1 (q s.1 s.2) : B) * x) j) = 0
      rw [hPzero, TensorProduct.zero_tmul]
  have htwist_prod : ∀ x : B,
      (∑ s : Σ i, Fin (n i), (x * P s) ⊗ₜ[F] Q s) =
        ∑ s : Σ i, Fin (n i), P s ⊗ₜ[F] (Q s * x) := by
    intro x
    apply Φ.injective
    funext i j
    by_cases hij : i = j
    · subst j
      rw [hL_diag x i, hR_diag x i]
      exact htwist i (x i)
    · rw [hL_off x hij, hR_off x hij]
  exact hasSeparabilityIdempotent_of_finite_index P Q hmul_prod htwist_prod

end Product

end SepComposite
end Zpd

namespace Zpd
namespace SepComposite

section SeparableAlgebra

variable {F A : Type*} [Field F] [Ring A] [Algebra F A]

/-- Every finite-dimensional separable `F`-algebra in the paper's sense (a
finite product of matrix algebras over division algebras with separable
centers) has a separability idempotent over `F`. -/
theorem hasSeparabilityIdempotent_of_isSeparableAlgebra
    (hsep : ZpdPaper.IsSeparableAlgebra F A) :
    ZpdHoch.HasSeparabilityIdempotent F A := by
  classical
  obtain ⟨ι, hι, n, D, hDR, hDalg, hDfin, hcenter, hn, ⟨e⟩⟩ := hsep
  letI : Fintype ι := hι
  letI : ∀ i, DivisionRing (D i) := hDR
  letI : ∀ i, Algebra F (D i) := hDalg
  letI : ∀ i, Module.Finite F (D i) := hDfin
  letI : ∀ i, NeZero (n i) := hn
  have hfac : ∀ i, ZpdHoch.HasSeparabilityIdempotent F
      (Matrix (Fin (n i)) (Fin (n i)) (D i)) := by
    intro i
    haveI : FiniteDimensional F (D i) := hDfin i
    exact hasSeparabilityIdempotent_of_division_matrix (D := D i) (n i) (hcenter i)
  have hpi : ZpdHoch.HasSeparabilityIdempotent F
      (∀ i, Matrix (Fin (n i)) (Fin (n i)) (D i)) :=
    hasSeparabilityIdempotent_pi hfac
  exact hasSeparabilityIdempotent_of_algEquiv e.symm hpi

end SeparableAlgebra

end SepComposite
end Zpd
