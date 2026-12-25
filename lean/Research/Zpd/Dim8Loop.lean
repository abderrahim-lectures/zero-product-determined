import Research.Zpd.Dim8Local

namespace Zpd
namespace PaperDim8

open scoped TensorProduct

/-- Lemma `lem:loop`: for a finite-dimensional unital zpd `F`-algebra `A` with
`A = S₀ ⊕ J`, `J = rad A`, and a block identity `e` of the split semisimple
subalgebra `S₀` (`e S₀ e = F e`, cross terms zero), one has `e (J/J²) e = 0`,
i.e. `e z e ∈ J²` for all `z ∈ J`. -/
theorem lem_loop {F A : Type*} [Field F] [Ring A] [Algebra F A] [FiniteDimensional F A]
    (hzpd : IsZPDAlgebra (K := F) (A := A))
    (S0 : Subalgebra F A)
    (hlift : ZpdPaper.IsSemisimpleLift F A S0 (Ring.jacobson A))
    (e : A)
    (he_mem : e ∈ S0)
    (he_idem : IsIdempotentElem e)
    (he_corner : ∀ s ∈ S0, ∃ c : F, e * s * e = c • e)
    (he_left : ∀ s ∈ S0, e * s * (1 - e) = 0)
    (he_right : ∀ s ∈ S0, (1 - e) * s * e = 0) :
    ∀ z ∈ Ring.jacobson A, e * z * e ∈ (Ring.jacobson A) ^ 2 := by
  classical
  intro z hzJ
  by_cases he0 : e = 0
  · rw [he0]
    simp only [zero_mul]
    exact Submodule.zero_mem _
  set J : Ideal A := Ring.jacobson A
  set Jsub : Submodule F A := (J : Submodule A A).restrictScalars F
  set J2 : Ideal A := J ^ 2
  set J2sub : Submodule F A := (J2 : Submodule A A).restrictScalars F
  have hcompl : IsCompl S0.toSubmodule Jsub := IsCompl.of_eq hlift.2 hlift.1
  let proj : A →ₗ[F] A := S0.toSubmodule.projection Jsub hcompl
  have hproj_mem : ∀ a : A, proj a ∈ S0 := fun a =>
    Submodule.projection_apply_mem hcompl a
  have hj_mem : ∀ a : A, a - proj a ∈ J := by
    intro a
    change a - proj a ∈ (J : Submodule A A)
    exact Submodule.sub_projection_mem hcompl a
  have hproj_one : proj 1 = 1 :=
    Submodule.projection_apply_of_mem_left hcompl (S0.one_mem)
  have hproj_mul : ∀ a b : A, proj (a * b) = proj a * proj b := by
    intro a b
    have h1 : a * b - proj a * proj b ∈ J := by
      have hA : (a - proj a) * b ∈ J := J.mul_mem_right b (hj_mem a)
      have hB : proj a * (b - proj b) ∈ J := J.mul_mem_left (proj a) (hj_mem b)
      have hsum : (a - proj a) * b + proj a * (b - proj b) ∈ J := J.add_mem hA hB
      convert hsum using 1
      noncomm_ring
    have h2 : a * b - proj (a * b) ∈ J := hj_mem (a * b)
    have hdiffJ : proj (a * b) - proj a * proj b ∈ J := by
      have hsub := J.sub_mem h1 h2
      convert hsub using 1
      abel
    have hdiffS : proj (a * b) - proj a * proj b ∈ S0 :=
      S0.sub_mem (hproj_mem (a * b)) (S0.mul_mem (hproj_mem a) (hproj_mem b))
    have hmem_inf : proj (a * b) - proj a * proj b ∈ S0.toSubmodule ⊓ Jsub :=
      ⟨hdiffS, hdiffJ⟩
    have hmem_bot : proj (a * b) - proj a * proj b ∈ (⊥ : Submodule F A) := by
      rw [← hlift.2]
      exact hmem_inf
    have hzero : proj (a * b) - proj a * proj b = 0 :=
      (Submodule.mem_bot F).mp hmem_bot
    exact sub_eq_zero.mp hzero
  -- the scalar coefficient c(a) of `e a e` in `F e`
  let f : A →ₗ[F] A :=
    (LinearMap.mulRight F e).comp ((LinearMap.mulLeft F e).comp proj)
  have hf_apply : ∀ a : A, f a = e * proj a * e := by
    intro a
    rfl
  have hrange_f : LinearMap.range f ≤ Submodule.span F ({e} : Set A) := by
    rintro y ⟨a, rfl⟩
    obtain ⟨c, hc⟩ := he_corner (proj a) (hproj_mem a)
    have hfa : f a = c • e := by
      rw [hf_apply, hc]
    rw [hfa]
    exact Submodule.smul_mem _ c (Submodule.subset_span (Set.mem_singleton e))
  let f' : A →ₗ[F] Submodule.span F ({e} : Set A) :=
    f.codRestrict (Submodule.span F ({e} : Set A)) (fun a => hrange_f ⟨a, rfl⟩)
  let cLin : A →ₗ[F] F :=
    (LinearEquiv.coord F A e he0).toLinearMap.comp f'
  have hcLin_proj : ∀ a : A, cLin a • e = e * proj a * e := by
    intro a
    have hcoord := LinearEquiv.coord_apply_smul F A e he0 (f' a)
    exact hcoord.trans (hf_apply a)
  have hcomm_mem : ∀ s ∈ S0, e * s = s * e := by
    intro s hs
    have hl := he_left s hs
    have hr := he_right s hs
    rw [mul_sub, mul_one] at hl
    rw [sub_mul, one_mul] at hr
    have h1 : e * s = e * s * e := sub_eq_zero.mp hl
    have h2 : s * e = e * s * e := by
      have hr' : s * e - e * s * e = 0 := by
        convert hr using 1
        noncomm_ring
      exact sub_eq_zero.mp hr'
    exact h1.trans h2.symm
  have hc_one : cLin 1 = 1 := by
    apply smul_left_injective F he0
    change cLin 1 • e = (1 : F) • e
    rw [hcLin_proj 1, hproj_one]
    simp only [mul_one, one_smul]
    exact he_idem.eq
  have hc_mul : ∀ a b : A, cLin (a * b) = cLin a * cLin b := by
    intro a b
    apply smul_left_injective F he0
    have hkey : e * (proj a * proj b) * e = (e * proj a * e) * (e * proj b * e) := by
      have hp := he_left (proj a) (hproj_mem a)
      have hq := he_left (proj b) (hproj_mem b)
      have hq_comm := hcomm_mem (proj b) (hproj_mem b)
      have hqeq : e * proj b = e * proj b * e := by
        rw [mul_sub, mul_one] at hq
        exact sub_eq_zero.mp hq
      calc
        e * (proj a * proj b) * e = e * proj a * (proj b * e) := by noncomm_ring
        _ = e * proj a * (e * proj b) := by rw [hq_comm]
        _ = e * proj a * (e * proj b * e) := by rw [← hqeq]
        _ = ((e * proj a) * e) * (e * proj b * e) := by
          have hR : ((e * proj a) * e) * (e * proj b * e)
              = e * proj a * (e * proj b * e) := by
            have h' : ((e * proj a) * e) * (e * proj b * e)
                = (e * proj a) * ((e * e) * proj b * e) := by noncomm_ring
            rw [h', he_idem.eq]
          exact hR.symm
    calc
      cLin (a * b) • e = e * proj (a * b) * e := hcLin_proj (a * b)
      _ = e * (proj a * proj b) * e := by rw [hproj_mul a b]
      _ = (e * proj a * e) * (e * proj b * e) := hkey
      _ = (cLin a • e) * (cLin b • e) := by rw [hcLin_proj a, hcLin_proj b]
      _ = (cLin a * cLin b) • e := by
        rw [smul_mul_smul_comm, he_idem.eq]
  -- the radical part δ(a)
  let g : A →ₗ[F] A := (LinearMap.mulRight F e).comp ((LinearMap.mulLeft F e).comp LinearMap.id)
  let δ : A →ₗ[F] A := g - cLin.smulRight e
  have hδ_apply : ∀ a : A, δ a = e * a * e - cLin a • e := by
    intro a
    rfl
  have hδ_eq : ∀ a : A, δ a = e * (a - proj a) * e := by
    intro a
    rw [hδ_apply, hcLin_proj a]
    noncomm_ring
  have hδ_mem : ∀ a : A, δ a ∈ J := by
    intro a
    rw [hδ_eq]
    have h1 : a - proj a ∈ J := hj_mem a
    have h2 : (a - proj a) * e ∈ J := J.mul_mem_right e h1
    have h3 : e * ((a - proj a) * e) ∈ J := J.mul_mem_left e h2
    convert h3 using 1
    noncomm_ring
  have hδ_one : δ 1 = 0 := by
    rw [hδ_eq, hproj_one, sub_self]
    simp only [mul_zero, zero_mul]
  have hδ_fund : ∀ a b : A,
      δ (a * b) = cLin b • δ a + cLin a • δ b
        + e * (a - proj a) * (b - proj b) * e := by
    intro a b
    have hsmul_corner : ∀ (c : F) (x : A), c • (e * x * e) = (c • e) * x * e := by
      intro c x
      rw [Algebra.smul_def, Algebra.smul_def]
      noncomm_ring
    have hsmul_corner' : ∀ (c : F) (x : A), e * x * (c • e) = c • (e * x * e) := by
      intro c x
      rw [Algebra.smul_def, Algebra.smul_def]
      calc
        e * x * (algebraMap F A c * e) = e * (x * algebraMap F A c) * e := by noncomm_ring
        _ = e * (algebraMap F A c * x) * e := by rw [← Algebra.commutes c x]
        _ = (e * algebraMap F A c) * x * e := by noncomm_ring
        _ = (algebraMap F A c * e) * x * e := by rw [← Algebra.commutes c e]
        _ = algebraMap F A c * (e * x * e) := by noncomm_ring
    have hqa : ∀ s ∈ S0, s * e = e * s * e := by
      intro s hs
      have hr := he_right s hs
      rw [sub_mul, one_mul] at hr
      have hr' : s * e - e * s * e = 0 := by
        convert hr using 1
        noncomm_ring
      exact sub_eq_zero.mp hr'
    have hfirst : e * (proj a * (b - proj b)) * e = cLin a • δ b := by
      have hl := he_left (proj a) (hproj_mem a)
      have hP_left : e * proj a = e * proj a * e := by
        rw [mul_sub, mul_one] at hl
        exact sub_eq_zero.mp hl
      calc
        e * (proj a * (b - proj b)) * e
            = (e * proj a) * (b - proj b) * e := by noncomm_ring
        _ = (e * proj a * e) * (b - proj b) * e := by rw [← hP_left]
        _ = cLin a • (e * (b - proj b) * e) := by
          rw [← hcLin_proj a]
          exact (hsmul_corner (cLin a) (b - proj b)).symm
        _ = cLin a • δ b := by rw [hδ_eq b]
    have hsecond : e * ((a - proj a) * proj b) * e = cLin b • δ a := by
      have hq := hqa (proj b) (hproj_mem b)
      calc
        e * ((a - proj a) * proj b) * e
            = e * (a - proj a) * (proj b * e) := by noncomm_ring
        _ = e * (a - proj a) * (e * proj b * e) := by rw [hq]
        _ = e * (a - proj a) * (cLin b • e) := by rw [← hcLin_proj b]
        _ = cLin b • (e * (a - proj a) * e) := hsmul_corner' (cLin b) (a - proj a)
        _ = cLin b • δ a := by rw [hδ_eq a]
    calc
      δ (a * b) = e * (a * b - proj (a * b)) * e := hδ_eq (a * b)
      _ = e * (a * b - proj a * proj b) * e := by rw [hproj_mul a b]
      _ = e * (proj a * (b - proj b)) * e
            + e * ((a - proj a) * proj b) * e
            + e * ((a - proj a) * (b - proj b)) * e := by
          have hsplit : a * b - proj a * proj b =
              proj a * (b - proj b) + (a - proj a) * proj b
                + (a - proj a) * (b - proj b) := by noncomm_ring
          rw [hsplit]
          noncomm_ring
      _ = cLin a • δ b + cLin b • δ a
            + e * (a - proj a) * (b - proj b) * e := by
          rw [hfirst, hsecond]
          noncomm_ring
      _ = cLin b • δ a + cLin a • δ b
            + e * (a - proj a) * (b - proj b) * e := by
          rw [add_comm (cLin a • δ b) (cLin b • δ a)]
  have hT_mem : ∀ a b : A, e * (a - proj a) * (b - proj b) * e ∈ J2 := by
    intro a b
    have hja : a - proj a ∈ J := hj_mem a
    have hjb : b - proj b ∈ J := hj_mem b
    have hprod : (a - proj a) * (b - proj b) ∈ J * J :=
      Ideal.mul_mem_mul hja hjb
    have hprod2 : (a - proj a) * (b - proj b) ∈ J2 := by
      have hpow : J ^ 2 = J * J := by
        rw [show (2 : ℕ) = 1 + 1 from rfl, Ideal.IsTwoSided.pow_add, Submodule.pow_one]
      rw [show J2 = J * J from hpow]
      exact hprod
    have hright : ((a - proj a) * (b - proj b)) * e ∈ J2 :=
      J2.mul_mem_right e hprod2
    have hleft : e * (((a - proj a) * (b - proj b)) * e) ∈ J2 :=
      J2.mul_mem_left e hright
    convert hleft using 1
    noncomm_ring
  -- contradiction if e z e is not in J²
  by_contra hz2
  have hnotmem : e * z * e ∉ J2sub := by
    intro h
    exact hz2 h
  obtain ⟨L, hLx, hLmap⟩ := Submodule.exists_dual_map_eq_bot_of_notMem
    (p := J2sub) (x := e * z * e) hnotmem inferInstance
  have hLJ2 : ∀ y ∈ J2, L y = 0 := by
    intro y hy
    have hy' : y ∈ J2sub := hy
    have hmem : L y ∈ J2sub.map L := Submodule.mem_map.mpr ⟨y, hy', rfl⟩
    rw [hLmap] at hmem
    exact (Submodule.mem_bot F).mp hmem
  have hproj_z : proj z = 0 := by
    apply (Submodule.projection_apply_eq_zero_iff hcompl).mpr
    exact hzJ
  have hcz : cLin z = 0 := by
    apply smul_left_injective F he0
    change cLin z • e = (0 : F) • e
    rw [hcLin_proj z, hproj_z]
    simp only [mul_zero, zero_mul, zero_smul]
  have hδz : δ z = e * z * e := by
    rw [hδ_eq z, hproj_z, sub_zero]
  let Lδ : A →ₗ[F] F := L.comp δ
  let φLin : A →ₗ[F] DualNumber F := cLin.prod Lδ
  have hφ_one : φLin 1 = 1 := by
    apply TrivSqZeroExt.ext
    · change cLin 1 = 1
      exact hc_one
    · change L (δ 1) = 0
      rw [hδ_one, map_zero]
  have hφ_mul : ∀ a b : A, φLin (a * b) = φLin a * φLin b := by
    intro a b
    apply TrivSqZeroExt.ext
    · change cLin (a * b) = cLin a * cLin b
      exact hc_mul a b
    · rw [DualNumber.snd_mul]
      change L (δ (a * b)) = cLin a * L (δ b) + L (δ a) * cLin b
      have hT0 : L (e * (a - proj a) * (b - proj b) * e) = 0 :=
        hLJ2 _ (hT_mem a b)
      calc
        L (δ (a * b))
            = L (cLin b • δ a + cLin a • δ b
                  + e * (a - proj a) * (b - proj b) * e) := by rw [hδ_fund a b]
        _ = L (cLin b • δ a + cLin a • δ b)
              + L (e * (a - proj a) * (b - proj b) * e) := by rw [map_add]
        _ = L (cLin b • δ a) + L (cLin a • δ b) + 0 := by
          rw [map_add, hT0]
        _ = cLin b * L (δ a) + cLin a * L (δ b) := by
          rw [map_smul, map_smul, add_zero]
          rfl
        _ = cLin a * L (δ b) + L (δ a) * cLin b := by
          rw [mul_comm (cLin b) (L (δ a)), add_comm]
  let φ : A →ₐ[F] DualNumber F := AlgHom.ofLinearMap φLin hφ_one hφ_mul
  have hφ_apply : ∀ a : A, φ a = (cLin a, L (δ a)) := by
    intro a
    rfl
  have hφ_alg : ∀ r : F, φ (algebraMap F A r) = (r, 0) := by
    intro r
    have h := φ.commutes r
    rw [TrivSqZeroExt.algebraMap_eq_inl] at h
    exact h
  let lam : F := L (e * z * e)
  have hlam : lam ≠ 0 := hLx
  have hφ_z : φ z = (0, lam) := by
    change (cLin z, L (δ z)) = (0, lam)
    rw [hcz, hδz]
  have hsurj : Function.Surjective φ := by
    intro y
    let r : F := y.fst
    let s : F := y.snd
    let t : F := s * lam⁻¹
    refine ⟨algebraMap F A r + t • z, ?_⟩
    have hts : t * lam = s := by
      change (s * lam⁻¹) * lam = s
      rw [mul_assoc, inv_mul_cancel₀ hlam, mul_one]
    have hval : φ (algebraMap F A r + t • z) = (r, t * lam) := by
      rw [map_add, map_smul, hφ_alg r, hφ_z]
      apply TrivSqZeroExt.ext
      · change r + t * 0 = r
        rw [mul_zero, add_zero]
      · change 0 + t * lam = t * lam
        rw [zero_add]
    have hy : y = (r, s) := by
      apply TrivSqZeroExt.ext
      · rfl
      · rfl
    rw [hval, hts]
    exact hy.symm
  have hDual : IsZPDAlgebra (K := F) (A := DualNumber F) :=
    ZpdPaper.thm_quotient_zpd (F := F) (A := A) (B := DualNumber F) φ hsurj hzpd
  exact (dualNumber_not_isZPDAlgebra F) hDual

end PaperDim8
end Zpd
