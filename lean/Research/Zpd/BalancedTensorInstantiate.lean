import Research.Zpd.BalancedTensorGpk
import Research.Zpd.BalancedTensorTpqr
import Research.Zpd.BalancedTensorCounterexamples
import Research.Zpd.BalancedTensorTsrc


open scoped TensorProduct

namespace Zpd.BalancedTensorRing

/-- The concrete group `G_{p,k}` of P48 Lemma 1.1 is an `IsTpqrBuilding`
building group with distinguished element `x = GpkX p k`. -/
theorem Gpk_isTpqrBuilding (p k : ℕ) (hp : p.Prime) (hk : 1 ≤ k) :
    IsTpqrBuilding (Gpk p k) p k (GpkX p k) where
  prime := hp
  hk := hk
  hxord := by
    refine (addOrderOf_eq_iff (pow_pos hp.pos k)).mpr ⟨?_, ?_⟩
    · exact (GpkX_exact_order p k hp).1
    · intro m hm hm0
      exact (GpkX_exact_order p k hp).2 m hm0 hm
  hK := Gpk_ulm_eq p k hp
  hprim := Gpk_isPPrimary p k
  hred := Gpk_isReduced p k hp

theorem lem_Tpqr_properties_Gpk (p k r : ℕ) (hp : p.Prime) (hk : 1 ≤ k) (hr : 1 ≤ r) :
    PPrimary p (Tpqr (Gpk p k) p k r (GpkX p k) (Gpk_isTpqrBuilding p k hp hk).nsmul_eq_zero) ∧
    (∃ x y : Tpqr (Gpk p k) p k r (GpkX p k)
      (Gpk_isTpqrBuilding p k hp hk).nsmul_eq_zero, x * y ≠ y * x) ∧
    (∀ x y z : Tpqr (Gpk p k) p k r (GpkX p k)
      (Gpk_isTpqrBuilding p k hp hk).nsmul_eq_zero,
      (x * y) * z = 0 ∧ x * (y * z) = 0) ∧
    (∀ x : Tpqr (Gpk p k) p k r (GpkX p k)
      (Gpk_isTpqrBuilding p k hp hk).nsmul_eq_zero, x * x = x → x = 0) ∧
    ¬ ∃ e : Tpqr (Gpk p k) p k r (GpkX p k)
      (Gpk_isTpqrBuilding p k hp hk).nsmul_eq_zero,
      ∀ x : Tpqr (Gpk p k) p k r (GpkX p k)
        (Gpk_isTpqrBuilding p k hp hk).nsmul_eq_zero, e * x = x ∧ x * e = x :=
  lem_Tpqr_properties (Gpk_isTpqrBuilding p k hp hk) hr

theorem thm_Tpqr_balanced_Gpk (p k r : ℕ) (hp : p.Prime) (hk : 1 ≤ k) :
    BalancedTensorIdentity (Tpqr (Gpk p k) p k r (GpkX p k)
      (Gpk_isTpqrBuilding p k hp hk).nsmul_eq_zero) :=
  thm_Tpqr_balanced (Gpk_isTpqrBuilding p k hp hk)

theorem cor_Tpqr_nonisomorphic_Gpk (p k k' r r' : ℕ) (hp : p.Prime)
    (hk : 1 ≤ k) (hk' : 1 ≤ k') (hr : 1 ≤ r) (hr' : 1 ≤ r')
    (e : Tpqr (Gpk p k) p k r (GpkX p k)
        (Gpk_isTpqrBuilding p k hp hk).nsmul_eq_zero ≃+*
      Tpqr (Gpk p k') p k' r' (GpkX p k')
        (Gpk_isTpqrBuilding p k' hp hk').nsmul_eq_zero) :
    k = k' ∧ r = r' :=
  cor_Tpqr_nonisomorphic (Gpk_isTpqrBuilding p k hp hk)
    (Gpk_isTpqrBuilding p k' hp hk') hr hr' e

/-- `p` kills the distinguished element `x` of `G_{p,1}`. -/
lemma GpkX_one_smul_zero (p : ℕ) (hp : p.Prime) :
    p • GpkX p 1 = 0 := by
  simpa only [pow_one] using (GpkX_exact_order p 1 hp).1

/-- The reduced torsion counterexample `R_p = G_{p,1} ⊕ F_p²`. -/
abbrev RPDGpk (p : ℕ) (hp : p.Prime) : Type :=
  RPD p (Gpk p 1) (GpkX p 1) (GpkX_one_smul_zero p hp)

/-- Concrete P43/P45 reduced-torsion counterexample `R_p = G_{p,1} ⊕ F_p²`. -/
theorem RPD_counterexample_Gpk (p : ℕ) (hp : p.Prime) :
    BalancedTensorIdentity (RPDGpk p hp) ∧
      IsTorsionRing (RPDGpk p hp) ∧
      ¬ Subsingleton ((RPDGpk p hp) ⊗[ℤ] commutatorIdeal (RPDGpk p hp)) ∧
      (∀ a : RPDGpk p hp, ∀ i : commutatorIdeal (RPDGpk p hp),
        a ⊗ₜ[ℤ] (i : RPDGpk p hp) = 0 ∧
          (i : RPDGpk p hp) ⊗ₜ[ℤ] a = 0) ∧
      (∃ a b : RPDGpk p hp, a * b ≠ b * a) := by
  have hx : p • GpkX p 1 = 0 := GpkX_one_smul_zero p hp
  have hxne : GpkX p 1 ≠ 0 := GpkX_one_ne_zero p hp
  have hK : GpkX p 1 ∈ ulmSubgroup (Gpk p 1) := by
    rw [Gpk_ulm_eq p 1 hp]
    exact AddSubgroup.mem_zmultiples_iff.mpr ⟨1, one_zsmul _⟩
  exact RPD_abstract_tensor_counterexample p hp (GpkX p 1) hx hxne
    (Gpk_isPPrimary p 1) hK


/-- Concrete `prop:Up-coupled` including reducedness, `p`-primary torsion,
and `U_p² = K(U_p)`, for `U_p` built from the concrete group `G_{p,1}`. -/
theorem prop_Up_coupled_Gpk_full (p : ℕ) (hp : p.Prime) :
    letI : NonUnitalRing (Up (Gpk p 1) p) :=
      UpRing p hp (GpkX p 1) (GpkX_one_smul_zero p hp)
    BalancedTensorIdentity (Up (Gpk p 1) p) ∧
    IsTorsionRing (Up (Gpk p 1) p) ∧
    PPrimary p (Up (Gpk p 1) p) ∧
    IsReducedAbelianGroup (Up (Gpk p 1) p) ∧
    prodAddSubgroup (Up (Gpk p 1) p) = ulmSubgroup (Up (Gpk p 1) p) ∧
    Nonempty (ulmSubgroup (Up (Gpk p 1) p) ≃+ (Fin 2 → ZMod p)) ∧
    Nonempty (prodAddSubgroup (Up (Gpk p 1) p) ≃+ (Fin 2 → ZMod p)) ∧
    Nonempty (commutatorSubmodule (Up (Gpk p 1) p) ≃+ ZMod p) ∧
    (∀ x y z : Up (Gpk p 1) p, (x * y) * z = 0) ∧
    (∀ e : Up (Gpk p 1) p, e * e = e → e = 0) ∧
    (∃ x y : Up (Gpk p 1) p, x * y ≠ y * x) :=
  prop_Up_coupled_full p hp (Gpk p 1) (GpkX p 1)
    (GpkX_one_smul_zero p hp) (GpkX_one_ne_zero p hp)
    (Gpk_isPPrimary p 1) (Gpk_ulm_eq p 1 hp)

end Zpd.BalancedTensorRing
