import Research.Zpd.MinimalNonunitalF
import Research.Zpd.MinimalNonunitalItem10
import Research.Zpd.MinimalNonunitalAffineRank
import Research.Zpd.MinimalNonunitalGenRank
import Research.Zpd.PaperMinimalNonunital
import Research.Zpd.MinimalNonunitalNilpotentCriterion

/-!
# Final assembly of `thm:general-bounds` and `thm:dmin-eight`

This module formalizes the assembly step (direction 6 of swarm `smy1ih2pg`).
It isolates the still-missing no-idempotent lemma as an explicit hypothesis
`NoIdempotentMinCounterexample` and derives the lower bound `7 ≤ d_min(K)`,
the dimension-7 structure statement, and the wrappers for `thm:general-bounds`
and `thm:dmin-eight` from the canonical results.
-/

open scoped TensorProduct
open Research.Zpd ZpdPapers

set_option linter.unusedSectionVars false

namespace Zpd.MinimalF.Assembly

/-! ## `A^2` as the range of the multiplication map -/

section RangeMulMap

variable {K A : Type*} [Field K] [NonUnitalRing A] [Module K A]
  [IsScalarTower K A A] [SMulCommClass K A A]

/-- The square `A^2 = powSubmodule 2` coincides with the range of the
multiplication map `A ⊗ A → A`. -/
lemma range_mulMap_eq_powSubmodule_two :
    LinearMap.range (mulMap (K := K) (A := A)) =
      powSubmodule (K := K) (A := A) 2 := by
  classical
  rw [powSubmodule_two_eq_span_mul]
  apply le_antisymm
  · rintro z ⟨t, rfl⟩
    have hspan : t ∈ Submodule.span K
        {u : A ⊗[K] A | ∃ x y : A, x ⊗ₜ[K] y = u} := by
      rw [TensorProduct.span_tmul_eq_top]
      exact Submodule.mem_top
    have hmaps : mulMap (K := K) (A := A) t ∈
        Submodule.map (mulMap (K := K) (A := A))
          (Submodule.span K {u : A ⊗[K] A | ∃ x y : A, x ⊗ₜ[K] y = u}) :=
      Submodule.mem_map.mpr ⟨t, hspan, rfl⟩
    rw [Submodule.map_span] at hmaps
    exact Submodule.span_le.mpr (by
      rintro z ⟨u, ⟨x, y, rfl⟩, rfl⟩
      exact Submodule.subset_span ⟨x, y, rfl⟩) hmaps
  · apply Submodule.span_le.mpr
    rintro z ⟨x, y, rfl⟩
    refine ⟨x ⊗ₜ[K] y, ?_⟩
    simp only [mulMap_tmul]

end RangeMulMap

/-! ## Strict decrease of `A^2` for a nilpotent counterexample -/

section NilpotentStrict

variable {K A : Type*} [Field K] [NonUnitalRing A] [Module K A]
  [IsScalarTower K A A] [SMulCommClass K A A]

lemma isZPDAlgebra_of_subsingleton [Subsingleton A] :
    IsZPDAlgebra (K := K) (A := A) := by
  intro φ hφ
  refine ⟨0, fun x y => ?_⟩
  have hxy : x * y = 0 := Subsingleton.elim _ _
  have h0 : φ x y = 0 := hφ x y hxy
  rw [h0]
  rfl

lemma not_subsingleton_of_not_isZPD
    (hnot : ¬ IsZPDAlgebra (K := K) (A := A)) : ¬ Subsingleton A := by
  intro hsub
  exact hnot (isZPDAlgebra_of_subsingleton (K := K) (A := A))

lemma not_subsingleton_of_not_isZPD_matrix
    (hnot : ¬ IsZPDAlgebra (K := K) (A := Matrix (Fin 2) (Fin 2) A)) :
    ¬ Subsingleton A := by
  intro hsub
  haveI : Subsingleton (Matrix (Fin 2) (Fin 2) A) := inferInstance
  exact hnot (isZPDAlgebra_of_subsingleton (K := K) (A := Matrix (Fin 2) (Fin 2) A))

/-- If `A` is nilpotent and not subsingleton, then `powSubmodule 2 ≠ ⊤`. -/
lemma powSubmodule_two_ne_top_of_nilpotent
    (hnil : IsNilpotentAlg (K := K) (A := A))
    (hnontriv : ¬ Subsingleton A) :
    powSubmodule (K := K) (A := A) 2 ≠ ⊤ := by
  classical
  intro h2top
  obtain ⟨m, hm1, hm0⟩ := hnil
  have hall : ∀ k : ℕ, 1 ≤ k → powSubmodule (K := K) (A := A) k = ⊤ := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => exact powSubmodule_one (K := K) (A := A)
    | succ k hk ih =>
        rw [powSubmodule_succ_eq_span_mul (K := K) (A := A) hk]
        have hset : {z : A | ∃ x ∈ powSubmodule (K := K) (A := A) k,
            ∃ y ∈ powSubmodule (K := K) (A := A) 1, x * y = z} =
            {z : A | ∃ x y : A, x * y = z} := by
          ext z
          constructor
          · rintro ⟨x, hx, y, hy, rfl⟩
            exact ⟨x, y, rfl⟩
          · rintro ⟨x, y, rfl⟩
            exact ⟨x, by rw [ih]; exact Submodule.mem_top,
              y, by rw [powSubmodule_one]; exact Submodule.mem_top, rfl⟩
        rw [hset, ← powSubmodule_two_eq_span_mul]
        exact h2top
  have htopbot : (⊤ : Submodule K A) = ⊥ := by
    rw [← hall m hm1, hm0]
  have hsub : Subsingleton A := by
    constructor
    intro x y
    have hx : x ∈ (⊤ : Submodule K A) := Submodule.mem_top
    rw [htopbot] at hx
    have hy : y ∈ (⊤ : Submodule K A) := Submodule.mem_top
    rw [htopbot] at hy
    have hx0 : x = 0 := (Submodule.mem_bot K).mp hx
    have hy0 : y = 0 := (Submodule.mem_bot K).mp hy
    rw [hx0, hy0]
  exact hnontriv hsub

end NilpotentStrict

/-! ## The no-idempotent hypothesis and general-bounds assembly -/

section Assembly

universe u

/-- The missing `lem:no-idempotent` in the exact form consumed by the
assembly: a minimal-dimension counterexample of dimension at most `7`
(or, equivalently, any counterexample of minimal dimension `d_min`)
has no nonzero idempotent. -/
def NoIdempotentMinCounterexample (K : Type u) [Field K] : Prop :=
  ∀ C : CounterAlg K,
    Module.finrank K C.carrier = dMin K →
    C.IsCounterexample →
    ∀ e : C.carrier, e * e = e → e = 0

/-- The same hypothesis in unbundled form. -/
def NoIdempotentMinCounterexample' (K : Type u) [Field K] : Prop :=
  ∀ (A : Type u) [NonUnitalRing A] [Module K A]
    [IsScalarTower K A A] [SMulCommClass K A A] [FiniteDimensional K A],
    Module.finrank K A = dMin K →
    ¬ IsZPDAlgebra (K := K) (A := Matrix (Fin 2) (Fin 2) A) →
    ∀ e : A, e * e = e → e = 0

lemma no_idempotent'_of_no_idempotent {K : Type u} [Field K]
    (hno : NoIdempotentMinCounterexample K) :
    NoIdempotentMinCounterexample' K := by
  intro A _ _ _ _ _ hdim hnot e he
  let C : CounterAlg K :=
    { carrier := A
      ring := inferInstance
      module := inferInstance
      tower := inferInstance
      comm := inferInstance
      finite := inferInstance }
  exact hno C hdim hnot e he

/-- `lem:nilpotent-corners`-free part of the assembly: from the
no-idempotent lemma and the nilpotent criterion
(`isNilpotentAlg_of_no_idempotent`, proved in the companion module), we get
the lower bound `7 ≤ d_min(K)`. -/
theorem seven_le_dMin_of_no_idempotent {K : Type u} [Field K]
    (hno : NoIdempotentMinCounterexample K)
    (hnilcrit : ∀ (A : Type u) [NonUnitalRing A] [Module K A]
      [IsScalarTower K A A] [SMulCommClass K A A] [FiniteDimensional K A],
      (∀ e : A, e * e = e → e = 0) → IsNilpotentAlg (K := K) (A := A)) :
    7 ≤ dMin K := by
  classical
  by_contra hlt7
  have hdmin_le : dMin K ≤ 6 := by
    have hlt : dMin K < 7 := Nat.lt_of_not_ge hlt7
    simpa only [Nat.succ_eq_add_one] using Nat.lt_succ_iff.mp hlt
  obtain ⟨C, hdim, hnot⟩ := dMin_spec K
  let A := C.carrier
  have hnot' : ¬ IsZPDAlgebra (K := K) (A := Matrix (Fin 2) (Fin 2) A) := hnot
  have hdata := Zpd.PaperMinimalNonunital.counterexample_dim_le_seven_data
    (K := K) (A := A) hnot' (by rw [hdim]; exact le_trans hdmin_le (by norm_num))
  have hsq_ge : 5 ≤ Module.finrank K (powSubmodule (K := K) (A := A) 2) := by
    have h := hdata.2
    rw [range_mulMap_eq_powSubmodule_two (K := K) (A := A)] at h
    exact h
  have hidem : ∀ e : A, e * e = e → e = 0 := hno C hdim hnot
  have hnil : IsNilpotentAlg (K := K) (A := A) := hnilcrit A hidem
  have hne_top : powSubmodule (K := K) (A := A) 2 ≠ ⊤ :=
    powSubmodule_two_ne_top_of_nilpotent (K := K) (A := A) hnil
      (not_subsingleton_of_not_isZPD_matrix (K := K) (A := A) hnot')
  have hsq_lt : Module.finrank K (powSubmodule (K := K) (A := A) 2) <
      Module.finrank K A := Submodule.finrank_lt hne_top
  have hA_le6 : Module.finrank K A ≤ 6 := by
    rw [hdim]; exact hdmin_le
  have hsq_le6 : Module.finrank K (powSubmodule (K := K) (A := A) 2) ≤ 6 :=
    le_trans (le_of_lt hsq_lt) hA_le6
  have hsq_ne6 : Module.finrank K (powSubmodule (K := K) (A := A) 2) ≠ 6 := by
    intro hsq6
    have hlt := hsq_lt
    rw [hsq6] at hlt
    exact absurd (le_trans (Nat.succ_le_of_lt hlt) hA_le6)
      (by norm_num : ¬ (7 : ℕ) ≤ 6)
  have hsq_eq5 : Module.finrank K (powSubmodule (K := K) (A := A) 2) = 5 := by
    have hsq_le5 : Module.finrank K (powSubmodule (K := K) (A := A) 2) ≤ 5 := by
      by_contra hle
      exact hsq_ne6 (le_antisymm hsq_le6 (Nat.succ_le_of_lt (Nat.lt_of_not_ge hle)))
    exact le_antisymm hsq_le5 hsq_ge
  have hA_eq6 : Module.finrank K A = 6 := by
    have hge6 : 6 ≤ Module.finrank K A := by
      have hlt := hsq_lt
      rw [hsq_eq5] at hlt
      exact Nat.succ_le_of_lt hlt
    exact le_antisymm hA_le6 hge6
  have hcodim : Module.finrank K A = 6 := hA_eq6
  have hR := Zpd.MinimalF.Rn_two_eq_ker_of_nilpotent_codim_one
    (K := K) (A := A) hnil 5 (by rw [hcodim]) (by rw [hsq_eq5])
  have hzpd : IsZPDAlgebra (K := K) (A := Matrix (Fin 2) (Fin 2) A) :=
    (ZpdPapers.matrix_isZPD_iff (K := K) (A := A) 2 (le_refl 2)).mpr hR
  exact hnot' hzpd

/-- The dimension-seven structure statement, conditional on the
no-idempotent lemma and the nilpotent criterion. -/
theorem dim7_structure_of_no_idempotent {K : Type u} [Field K]
    (hno : NoIdempotentMinCounterexample K)
    (hnilcrit : ∀ (A : Type u) [NonUnitalRing A] [Module K A]
      [IsScalarTower K A A] [SMulCommClass K A A] [FiniteDimensional K A],
      (∀ e : A, e * e = e → e = 0) → IsNilpotentAlg (K := K) (A := A))
    (hseven : ∀ d : ℕ, HasCounterexampleDim K d → 7 ≤ d) :
    ∀ C : CounterAlg K, Module.finrank K C.carrier = 7 →
      C.IsCounterexample →
        IsNilpotentAlg (K := K) (A := C.carrier) ∧
          Module.finrank K (powSubmodule (K := K) (A := C.carrier) 2) = 5 := by
  classical
  intro C hdim7 hnot
  have hdmin_le7 : dMin K ≤ 7 := by
    have hce : HasCounterexampleDim K 7 := ⟨C, hdim7, hnot⟩
    exact dMin_le hce
  have hdmin_ge7 : 7 ≤ dMin K := hseven (dMin K) (dMin_spec K)
  have hdmin_eq7 : dMin K = 7 := le_antisymm hdmin_le7 hdmin_ge7
  have hdimmin : Module.finrank K C.carrier = dMin K := by
    rw [hdim7, hdmin_eq7]
  let A := C.carrier
  have hnot' : ¬ IsZPDAlgebra (K := K) (A := Matrix (Fin 2) (Fin 2) A) := hnot
  have hidem : ∀ e : A, e * e = e → e = 0 := hno C hdimmin hnot
  have hnil : IsNilpotentAlg (K := K) (A := A) := hnilcrit A hidem
  have hdata := Zpd.PaperMinimalNonunital.counterexample_dim_le_seven_data
    (K := K) (A := A) hnot' (by rw [hdim7])
  have hsq_ge : 5 ≤ Module.finrank K (powSubmodule (K := K) (A := A) 2) := by
    have h := hdata.2
    rw [range_mulMap_eq_powSubmodule_two (K := K) (A := A)] at h
    exact h
  have hne_top : powSubmodule (K := K) (A := A) 2 ≠ ⊤ :=
    powSubmodule_two_ne_top_of_nilpotent (K := K) (A := A) hnil
      (not_subsingleton_of_not_isZPD_matrix (K := K) (A := A) hnot')
  have hsq_lt : Module.finrank K (powSubmodule (K := K) (A := A) 2) <
      Module.finrank K A := Submodule.finrank_lt hne_top
  have hsq_le6 : Module.finrank K (powSubmodule (K := K) (A := A) 2) ≤ 6 := by
    rw [hdim7] at hsq_lt
    simpa only [Nat.succ_eq_add_one] using Nat.lt_succ_iff.mp hsq_lt
  have hsq_ne6 : Module.finrank K (powSubmodule (K := K) (A := A) 2) ≠ 6 := by
    intro hsq6
    have hR := Zpd.MinimalF.Rn_two_eq_ker_of_nilpotent_codim_one
      (K := K) (A := A) hnil 6 (by rw [hdim7]) (by rw [hsq6])
    have hzpd : IsZPDAlgebra (K := K) (A := Matrix (Fin 2) (Fin 2) A) :=
      (ZpdPapers.matrix_isZPD_iff (K := K) (A := A) 2 (le_refl 2)).mpr hR
    exact hnot' hzpd
  have hsq_eq5 : Module.finrank K (powSubmodule (K := K) (A := A) 2) = 5 := by
    have hsq_le5 : Module.finrank K (powSubmodule (K := K) (A := A) 2) ≤ 5 := by
      by_contra hle
      exact hsq_ne6 (le_antisymm hsq_le6 (Nat.succ_le_of_lt (Nat.lt_of_not_ge hle)))
    exact le_antisymm hsq_le5 hsq_ge
  exact ⟨hnil, hsq_eq5⟩

/-- `thm:general-bounds`, conditional on the no-idempotent lemma and the
nilpotent criterion. -/
theorem thm_general_bounds_of_no_idempotent {K : Type u} [Field K]
    (hno : NoIdempotentMinCounterexample K)
    (hnilcrit : ∀ (A : Type u) [NonUnitalRing A] [Module K A]
      [IsScalarTower K A A] [SMulCommClass K A A] [FiniteDimensional K A],
      (∀ e : A, e * e = e → e = 0) → IsNilpotentAlg (K := K) (A := A)) :
    7 ≤ dMin K ∧ dMin K ≤ 8 ∧
      (∀ C : CounterAlg K, Module.finrank K C.carrier = 7 →
        C.IsCounterexample →
          IsNilpotentAlg (K := K) (A := C.carrier) ∧
            Module.finrank K (powSubmodule (K := K) (A := C.carrier) 2) = 5) := by
  have hseven_min : 7 ≤ dMin K := seven_le_dMin_of_no_idempotent hno hnilcrit
  have hseven : ∀ d : ℕ, HasCounterexampleDim K d → 7 ≤ d := by
    intro d hd
    exact le_trans hseven_min (dMin_le hd)
  have hstruct := dim7_structure_of_no_idempotent hno hnilcrit hseven
  exact ⟨hseven_min, dMin_le_eight K, hstruct⟩

/-- Wrapper for the structural statement of `thm:general-bounds`. -/
theorem thm_general_bounds_statement_of_no_idempotent {K : Type u} [Field K]
    (hno : NoIdempotentMinCounterexample K)
    (hnilcrit : ∀ (A : Type u) [NonUnitalRing A] [Module K A]
      [IsScalarTower K A A] [SMulCommClass K A A] [FiniteDimensional K A],
      (∀ e : A, e * e = e → e = 0) → IsNilpotentAlg (K := K) (A := A)) :
    Zpd.MinimalF.thm_general_bounds_statement K ∧
      (∀ C : CounterAlg K, Module.finrank K C.carrier = 7 →
        C.IsCounterexample →
          IsNilpotentAlg (K := K) (A := C.carrier) ∧
            Module.finrank K (powSubmodule (K := K) (A := C.carrier) 2) = 5) := by
  have h := thm_general_bounds_of_no_idempotent hno hnilcrit
  exact ⟨⟨h.1, h.2.1⟩, h.2.2⟩

/-- `thm:dmin-eight` from the no-idempotent lemma and the nilpotent
criterion, using the unconditional two-generator theorem. -/
theorem thm_dmin_eight_of_no_idempotent {K : Type u} [Field K]
    (hno : NoIdempotentMinCounterexample K)
    (hnilcrit : ∀ (A : Type u) [NonUnitalRing A] [Module K A]
      [IsScalarTower K A A] [SMulCommClass K A A] [FiniteDimensional K A],
      (∀ e : A, e * e = e → e = 0) → IsNilpotentAlg (K := K) (A := A)) :
    dMin K = 8 := by
  have hmain := thm_general_bounds_of_no_idempotent hno hnilcrit
  have hseven_min : 7 ≤ dMin K := hmain.1
  have hseven : ∀ d : ℕ, HasCounterexampleDim K d → 7 ≤ d := by
    intro d hd
    exact le_trans hseven_min (dMin_le hd)
  have hstruct := hmain.2.2
  have htwogen : ∀ C : CounterAlg K, gen (K := K) (A := C.carrier) ≤ 2 →
      ¬ C.IsCounterexample := by
    intro C hgen hce
    have hBy : ∃ d : ℕ, d ≤ 2 ∧
        ZpdPapers.IsGenBy (K := K) (A := C.carrier) d :=
      ⟨gen (K := K) (A := C.carrier), hgen,
        ZpdPapers.isGenBy_gen (K := K) (A := C.carrier)⟩
    exact hce (ZpdPapers.two_gen_matrix_two_isZPD (K := K) (A := C.carrier) hBy)
  have hd : dMin K = 8 :=
    Zpd.MinimalF.dMin_eq_eight_of_general_bounds_structure K hseven hstruct htwogen
  exact hd

/-- `thm:general-bounds` with the nilpotent criterion supplied by
`NilpotentCriterion.lean`; the sole remaining hypothesis is the
no-idempotent lemma for minimal counterexamples. -/
theorem thm_general_bounds_complete {K : Type u} [Field K]
    (hno : NoIdempotentMinCounterexample K) :
    7 ≤ dMin K ∧ dMin K ≤ 8 ∧
      (∀ C : CounterAlg K, Module.finrank K C.carrier = 7 →
        C.IsCounterexample →
          IsNilpotentAlg (K := K) (A := C.carrier) ∧
            Module.finrank K (powSubmodule (K := K) (A := C.carrier) 2) = 5) :=
  thm_general_bounds_of_no_idempotent hno
    (fun A _ _ _ _ _ h => isNilpotentAlg_of_no_idempotent (K := K) (A := A) h)

/-- `thm:general-bounds` as a proposition together with the dimension-7
structure statement. -/
theorem thm_general_bounds_statement_complete {K : Type u} [Field K]
    (hno : NoIdempotentMinCounterexample K) :
    Zpd.MinimalF.thm_general_bounds_statement K ∧
      (∀ C : CounterAlg K, Module.finrank K C.carrier = 7 →
        C.IsCounterexample →
          IsNilpotentAlg (K := K) (A := C.carrier) ∧
            Module.finrank K (powSubmodule (K := K) (A := C.carrier) 2) = 5) :=
  thm_general_bounds_statement_of_no_idempotent hno
    (fun A _ _ _ _ _ h => isNilpotentAlg_of_no_idempotent (K := K) (A := A) h)

/-- `thm:dmin-eight` conditional only on the no-idempotent lemma for minimal
counterexamples (the nilpotent criterion is discharged here). -/
theorem thm_dmin_eight_complete {K : Type u} [Field K]
    (hno : NoIdempotentMinCounterexample K) :
    dMin K = 8 :=
  thm_dmin_eight_of_no_idempotent hno
    (fun A _ _ _ _ _ h => isNilpotentAlg_of_no_idempotent (K := K) (A := A) h)

/-- `thm:dmin-eight` conditional on the unbundled no-idempotent hypothesis. -/
theorem thm_dmin_eight_complete' {K : Type u} [Field K]
    (hno : NoIdempotentMinCounterexample' K) :
    dMin K = 8 :=
  thm_dmin_eight_complete (fun C hdim hce => hno C.carrier hdim hce)

end Assembly

end Zpd.MinimalF.Assembly
