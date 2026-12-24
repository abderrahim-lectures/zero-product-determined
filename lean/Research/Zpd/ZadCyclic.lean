import Research.Zpd.ZadQuotient

open Research.Zpd

/-!
# The cyclic module criterion

This module proves Theorem `thm:cyclic-criterion` of
`papers/zpd-zad-modules.tex`: for a unital `K`-algebra `A` and a left ideal
`I`, the cyclic module `A/I` is zero action determined if and only if
`m_A^{-1}(I)` is spanned by the tensors `a ⊗ b` with `ab ∈ I`.
-/

open scoped TensorProduct
open LinearMap

set_option linter.unusedSectionVars false

namespace Zpd
namespace Zad

section Cyclic

variable {K A : Type*} [Field K] [Ring A] [Algebra K A]

/-- The preimage `m_A^{-1}(I) = {t | m_A t ∈ I}` of a left ideal `I`. -/
noncomputable def mulPreimage (K A : Type*) [Field K] [Ring A] [Algebra K A]
    (I : Submodule A A) : Submodule K (A ⊗[K] A) :=
  Submodule.comap (mulMap (K := K) (A := A)) (I.restrictScalars K)

/-- The span of `{a ⊗ b | a b ∈ I}`. -/
noncomputable def idealTensorSpan (K A : Type*) [Field K] [Ring A] [Algebra K A]
    (I : Submodule A A) : Submodule K (A ⊗[K] A) :=
  Submodule.span K {t : A ⊗[K] A | ∃ a b : A, a * b ∈ I ∧ t = a ⊗ₜ[K] b}

/-- The action of `A` on its cyclic module `A/I` on pure tensors:
`a • (b + I) = ab + I`. -/
lemma moduleAct_quotient_mk (I : Submodule A A) (a b : A) :
    moduleAct K A (A ⧸ I) a (Submodule.Quotient.mk b) =
      Submodule.Quotient.mk (a * b) := by
  rw [moduleAct_apply]
  rfl

/-- Theorem `thm:cyclic-criterion`: `A/I` is zero action determined iff
`m_A^{-1}(I)` is spanned by the pure tensors `a ⊗ b` with `ab ∈ I`. -/
theorem cyclic_criterion (I : Submodule A A) :
    IsZADModule K A (A ⧸ I) ↔ mulPreimage K A I = idealTensorSpan K A I := by
  change IsZAD (moduleAct K A (A ⧸ I)) ↔ mulPreimage K A I = idealTensorSpan K A I
  let p : Submodule K A := I.restrictScalars K
  let q : A →ₗ[K] A ⧸ I := p.mkQ
  let act : A →ₗ[K] (A ⧸ I) →ₗ[K] (A ⧸ I) := moduleAct K A (A ⧸ I)
  let D : Submodule K (A ⊗[K] A) :=
    LinearMap.range (TensorProduct.map LinearMap.id p.subtype)
  let r : A ⊗[K] A →ₗ[K] (A ⊗[K] A) ⧸ D := Submodule.mkQ D
  let e : A ⊗[K] (A ⧸ I) ≃ₗ[K] (A ⊗[K] A) ⧸ D :=
    TensorProduct.tensorQuotientEquiv (R := K) (M := A) (N := A) p
  have he_tmul : ∀ a b : A,
      e (a ⊗ₜ[K] (Submodule.Quotient.mk b)) = r (a ⊗ₜ[K] b) := by
    intro a b
    change TensorProduct.tensorQuotientEquiv (R := K) (M := A) (N := A) p
      (a ⊗ₜ[K] Submodule.Quotient.mk b) =
        Submodule.Quotient.mk (a ⊗ₜ[K] b)
    exact TensorProduct.tensorQuotientEquiv_apply_mk_tmul p a b
  -- The tensor action followed by `e` is the algebra multiplication.
  have hcomp : ∀ s : A ⊗[K] A,
      actTensor act (e.symm (r s)) = q (mulMap (K := K) (A := A) s) := by
    intro s
    induction s using TensorProduct.inductionOn with
    | tmul a b =>
        have h1 : e.symm (r (a ⊗ₜ[K] b)) =
            a ⊗ₜ[K] (Submodule.Quotient.mk b) := by
          have hr : r (a ⊗ₜ[K] b) = e (a ⊗ₜ[K] Submodule.Quotient.mk b) := by
            rw [he_tmul]
          rw [hr, e.symm_apply_apply]
        rw [h1, actTensor_tmul, moduleAct_quotient_mk, mulMap_tmul]
        rfl
    | add x y hx hy =>
        have hr : r (x + y) = r x + r y := map_add r x y
        have hes : e.symm (r x + r y) = e.symm (r x) + e.symm (r y) :=
          map_add e.symm (r x) (r y)
        rw [hr, hes, map_add, map_add, map_add, hx, hy]
  -- Kernel characterization along representatives.
  have hKchar : ∀ s : A ⊗[K] A,
      e.symm (r s) ∈ zadK act ↔ mulMap (K := K) (A := A) s ∈ I := by
    intro s
    rw [zadK, LinearMap.mem_ker, hcomp s]
    constructor
    · intro h
      have hm : mulMap (K := K) (A := A) s ∈ p :=
        (Submodule.Quotient.mk_eq_zero (p := p) (x := mulMap (K := K) (A := A) s)).mp h
      exact hm
    · intro h
      exact (Submodule.Quotient.mk_eq_zero (p := p) (x := mulMap (K := K) (A := A) s)).mpr h
  -- `D` is contained in the ideal tensor span.
  have hD_le : D ≤ idealTensorSpan K A I := by
    change LinearMap.range (TensorProduct.map LinearMap.id p.subtype) ≤ idealTensorSpan K A I
    rw [TensorProduct.range_map_eq_span_tmul, Submodule.span_le]
    rintro _ ⟨a, i, rfl⟩
    apply Submodule.subset_span
    refine ⟨a, (i : A), ?_, rfl⟩
    have hi : (i : A) ∈ I := i.property
    simpa only [smul_eq_mul] using I.smul_mem a hi
  -- Image of `Z(A,A/I)` under `e` equals the image of the ideal span under `r`.
  have heZ : (zadZ act).map e.toLinearMap = (idealTensorSpan K A I).map r := by
    apply le_antisymm
    · rw [zadZ, Submodule.map_span, Submodule.span_le]
      rintro _ ⟨t, ⟨a, v, hav, rfl⟩, rfl⟩
      obtain ⟨b, rfl⟩ := Submodule.mkQ_surjective p v
      have hab : a * b ∈ I := by
        have h0 : moduleAct K A (A ⧸ I) a (Submodule.Quotient.mk b) = 0 := hav
        rw [moduleAct_quotient_mk] at h0
        exact (Submodule.Quotient.mk_eq_zero (p := I) (x := a * b)).mp h0
      refine Submodule.mem_map.mpr ⟨a ⊗ₜ[K] b, ?_, ?_⟩
      · exact Submodule.subset_span ⟨a, b, hab, rfl⟩
      · exact he_tmul a b
    · rw [idealTensorSpan, Submodule.map_span, Submodule.span_le]
      rintro _ ⟨t, ⟨a, b, hab, rfl⟩, rfl⟩
      refine Submodule.mem_map.mpr ⟨a ⊗ₜ[K] Submodule.Quotient.mk b, ?_, ?_⟩
      · apply tmul_mem_zadZ
        rw [moduleAct_quotient_mk]
        exact (Submodule.Quotient.mk_eq_zero (p := I) (x := a * b)).mpr hab
      · exact he_tmul a b
  -- Representative criterion for the ideal tensor span.
  have hZchar : ∀ s : A ⊗[K] A,
      e.symm (r s) ∈ zadZ act ↔ s ∈ idealTensorSpan K A I := by
    intro s
    have hmeme : e (e.symm (r s)) ∈ (zadZ act).map e.toLinearMap ↔
        e.symm (r s) ∈ zadZ act := by
      constructor
      · intro h
        rw [Submodule.mem_map] at h
        rcases h with ⟨x, hx, hxe⟩
        have hxeq : x = e.symm (r s) := e.injective hxe
        rwa [← hxeq]
      · intro h
        exact Submodule.mem_map.mpr ⟨e.symm (r s), h, rfl⟩
    have hleft : e (e.symm (r s)) = r s := e.apply_symm_apply _
    rw [← hmeme, hleft, heZ]
    rw [Submodule.mem_map]
    constructor
    · rintro ⟨z, hz, hzr⟩
      have hsub : z - s ∈ D := by
        have h0 : (Submodule.Quotient.mk z : (A ⊗[K] A) ⧸ D) =
            Submodule.Quotient.mk s := by
          exact hzr
        exact (Submodule.Quotient.eq D).mp h0
      have hsubZ := hD_le hsub
      have := Submodule.sub_mem (idealTensorSpan K A I) hz hsubZ
      simpa only [sub_sub_cancel] using this
    · intro hs
      exact ⟨s, hs, rfl⟩
  -- Conclude the equivalence.
  constructor
  · intro hZ
    rw [isZAD_iff_ker_eq] at hZ
    change LinearMap.ker (actTensor act) = zadZ act at hZ
    apply le_antisymm
    · intro s hs
      -- `s ∈ m_A^{-1}(I)`, so `e.symm (r s)` lies in the kernel.
      have hmul : mulMap (K := K) (A := A) s ∈ I := hs
      have hk : e.symm (r s) ∈ LinearMap.ker (actTensor act) := (hKchar s).mpr hmul
      have hz : e.symm (r s) ∈ zadZ act := by rw [← hZ]; exact hk
      exact (hZchar s).mp hz
    · intro s hs
      -- Every generator `a ⊗ b` with `ab ∈ I` lies in `m_A^{-1}(I)`.
      have hmul : mulMap (K := K) (A := A) s ∈ I := by
        rw [idealTensorSpan] at hs
        induction hs using Submodule.span_induction with
        | mem x hx =>
            rcases hx with ⟨a, b, hab, rfl⟩
            simpa only [mulMap_tmul] using hab
        | zero => exact I.zero_mem
        | add x y _ _ hx hy =>
            rw [map_add]
            exact I.add_mem hx hy
        | smul c x _ hx =>
            rw [map_smul]
            have hsm := (I.restrictScalars K).smul_mem c hx
            simpa only [Submodule.restrictScalars_mem] using hsm
      exact hmul
  · intro hpre
    rw [isZAD_iff_ker_eq]
    apply le_antisymm ?_ (zadZ_le_zadK act)
    intro t ht
    -- write `t = e.symm (r s)`
    obtain ⟨s, hs⟩ := Submodule.mkQ_surjective D (e t)
    have ht' : t = e.symm (r s) := by
      apply e.injective
      rw [e.apply_symm_apply]
      exact hs.symm
    rw [ht'] at ht ⊢
    have htK : e.symm (r s) ∈ zadK act := ht
    rw [hKchar] at htK
    have hsI : s ∈ mulPreimage K A I := htK
    have hsZ : s ∈ idealTensorSpan K A I := by rwa [hpre] at hsI
    exact (hZchar s).mpr hsZ

end Cyclic

end Zad
end Zpd
