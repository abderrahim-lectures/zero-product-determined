import Research.Zpd.PaperNullstellensatzM2TranspositionSync
import Research.Zpd.PaperNullstellensatzM2MultilinearZeroLocus

/-!
# Minimal-pair lenses and independent endpoint pencils

These are general lemmas for repairing the minimal-distance argument in the
source Nullstellensatz proof.  They do not assert the existence of a separating
matrix evaluation.  The first lemma isolates the exact support exclusion used
in that argument; the second replaces a choice of a scalar root by
proportionality of two multilinear forms.
-/

open scoped BigOperators
open Classical

namespace Zpd.PaperM2.TranspositionSync

open Zpd.PaperM2.MultilinearZeroLocus

universe u v w

variable {F : Type u} [Field F]

/-- From any two supported words with different pointwise scalars, select a
pair whose distance is least among all such unequal-scalar supported pairs.
Only well-ordering of `ℕ` is used; no metric or finiteness assumption on `ι`
is needed. -/
theorem exists_minimal_scalar_pair
    {ι : Type v} (α lam : ι → F) (dist : ι → ι → ℕ)
    (hex : ∃ σ τ : ι, α σ ≠ 0 ∧ α τ ≠ 0 ∧ lam σ ≠ lam τ) :
    ∃ (ℓ : ℕ) (σ τ : ι), α σ ≠ 0 ∧ α τ ≠ 0 ∧ lam σ ≠ lam τ ∧ dist σ τ = ℓ ∧
      ∀ π₁ π₂ : ι, α π₁ ≠ 0 → α π₂ ≠ 0 → lam π₁ ≠ lam π₂ →
        ℓ ≤ dist π₁ π₂ := by
  classical
  let P : ℕ → Prop := fun n => ∃ σ τ : ι,
    α σ ≠ 0 ∧ α τ ≠ 0 ∧ lam σ ≠ lam τ ∧ dist σ τ = n
  have hP : ∃ n, P n := by
    obtain ⟨σ, τ, hσ, hτ, hst⟩ := hex
    exact ⟨dist σ τ, σ, τ, hσ, hτ, hst, rfl⟩
  obtain ⟨σ, τ, hσ, hτ, hst, hdist⟩ := Nat.find_spec hP
  refine ⟨Nat.find hP, σ, τ, hσ, hτ, hst, hdist, ?_⟩
  intro π₁ π₂ hπ₁ hπ₂ hne
  by_contra hnot
  have hlt : dist π₁ π₂ < Nat.find hP := Nat.lt_of_not_ge hnot
  have hPdist : P (dist π₁ π₂) := ⟨π₁, π₂, hπ₁, hπ₂, hne, rfl⟩
  exact Nat.find_min hP hlt hPdist

/-- A supported word strictly closer than `ℓ` to both members of a minimal
unequal-scalar pair cannot exist.  Here `dist` is arbitrary: the proof needs
only the stated minimality, not metric axioms.  This is the strict-lens
observation in the source proof, separated from any particular gadget. -/
theorem eq_zero_of_minimal_scalar_pair_of_dist_lt_of_dist_lt
    {ι : Type v} (α lam : ι → F) (dist : ι → ι → ℕ)
    {ℓ : ℕ} {σ τ η : ι}
    (hmin : ∀ π₁ π₂ : ι, α π₁ ≠ 0 → α π₂ ≠ 0 → lam π₁ ≠ lam π₂ →
      ℓ ≤ dist π₁ π₂)
    (hσ : α σ ≠ 0) (hτ : α τ ≠ 0) (hst : lam σ ≠ lam τ)
    (hησ : dist η σ < ℓ) (hητ : dist η τ < ℓ) : α η = 0 := by
  by_contra hη
  have hησscalar : lam η = lam σ := by
    by_contra hne
    exact (Nat.not_le_of_lt hησ) (hmin η σ hη hσ hne)
  have hητscalar : lam η = lam τ := by
    by_contra hne
    exact (Nat.not_le_of_lt hητ) (hmin η τ hη hτ hne)
  exact hst (hησscalar.symm.trans hητscalar)

/-- An independent two-endpoint multilinear pencil synchronizes the two
pointwise scalars.  No root of a polynomial over `F` is selected.  The
independence hypothesis says that the endpoint forms have no nontrivial
linear relation; it is essential when the two endpoint contributions are
proportional as forms. -/
theorem scalar_eq_of_independent_twoEndpointPencil
    {n : ℕ} {M : Fin n → Type w}
    [∀ i, AddCommGroup (M i)] [∀ i, Module F (M i)]
    (A B : (∀ i, M i) →ₘₗ[F] F)
    (a₀ a₁ b₀ b₁ lam₀ lam₁ : F)
    (ha₀ : a₀ ≠ 0) (ha₁ : a₁ ≠ 0)
    (hb₀ : b₀ = lam₀ * a₀) (hb₁ : b₁ = lam₁ * a₁)
    (hindep : ∀ c₀ c₁ : F, c₀ • A + c₁ • B = 0 → c₀ = 0 ∧ c₁ = 0)
    (hZ : ∀ x, a₀ * A x + a₁ * B x = 0 → b₀ * A x + b₁ * B x = 0) :
    lam₀ = lam₁ := by
  let a : (∀ i, M i) →ₘₗ[F] F := a₀ • A + a₁ • B
  let b : (∀ i, M i) →ₘₗ[F] F := b₀ • A + b₁ • B
  have hZ' : ∀ x, a x = 0 → b x = 0 := by
    intro x hx
    change b₀ * A x + b₁ * B x = 0
    apply hZ x
    change a₀ * A x + a₁ * B x = 0 at hx
    exact hx
  obtain ⟨c, hc⟩ := multilinearMap_exists_smul_of_zeroLocus a b hZ'
  have hcoeff : (b₀ - c * a₀) • A + (b₁ - c * a₁) • B = 0 := by
    ext x
    have hx := congrArg (fun k : (∀ i, M i) →ₘₗ[F] F => k x) hc
    change b₀ * A x + b₁ * B x = c * (a₀ * A x + a₁ * B x) at hx
    change (b₀ - c * a₀) * A x + (b₁ - c * a₁) * B x = 0
    linear_combination hx
  obtain ⟨hzero₀, hzero₁⟩ := hindep (b₀ - c * a₀) (b₁ - c * a₁) hcoeff
  have hc₀ : c = lam₀ := by
    apply mul_right_cancel₀ ha₀
    calc
      c * a₀ = b₀ := (sub_eq_zero.mp hzero₀).symm
      _ = lam₀ * a₀ := hb₀
  have hc₁ : c = lam₁ := by
    apply mul_right_cancel₀ ha₁
    calc
      c * a₁ = b₁ := (sub_eq_zero.mp hzero₁).symm
      _ = lam₁ * a₁ := hb₁
  exact hc₀.symm.trans hc₁

/-- The same synchronization applies when `A` and `B` aggregate all
contributions of two scalar colors.  This is the form needed when additional
nonzero evaluation words lie outside the strict lens but have one of the two
endpoint scalars. -/
theorem scalar_eq_of_independent_twoColorPencil
    {n : ℕ} {M : Fin n → Type w}
    [∀ i, AddCommGroup (M i)] [∀ i, Module F (M i)]
    (A B : (∀ i, M i) →ₘₗ[F] F) (lam₀ lam₁ : F)
    (hindep : ∀ c₀ c₁ : F, c₀ • A + c₁ • B = 0 → c₀ = 0 ∧ c₁ = 0)
    (hZ : ∀ x, A x + B x = 0 → lam₀ * A x + lam₁ * B x = 0) :
    lam₀ = lam₁ := by
  apply scalar_eq_of_independent_twoEndpointPencil
    A B 1 1 lam₀ lam₁ lam₀ lam₁ one_ne_zero one_ne_zero
    (by rw [mul_one]) (by rw [mul_one]) hindep
  intro x hx
  apply hZ x
  simpa only [one_mul] using hx

/-- A weighted independent pencil rules out a minimal unequal-scalar pair.

For each word `η`, `E η` is a scalar coordinate form of its matrix evaluation.
The hypothesis `hExtra` says that every additional word with a nonzero form
lies in the strict lens around `σ` and `τ`.  Minimality therefore kills its
`α`-coefficient, and `hβ` kills the corresponding `β`-coefficient.  The two
weighted sums in `hZ` consequently reduce to the endpoint forms.  Independence
of those forms synchronizes the scalars, contradicting `hst`.

This is an exact interface for a repaired evaluation: it does not claim that
the printed or previously repaired gadgets satisfy `hExtra` or `hindep`. -/
theorem false_of_minimal_scalar_pair_of_independent_weighted_pencil
    {ι : Type v} [Fintype ι] {n : ℕ} {M : Fin n → Type w}
    [∀ i, AddCommGroup (M i)] [∀ i, Module F (M i)]
    (α β lam : ι → F) (E : ι → ((∀ i, M i) →ₘₗ[F] F))
    (dist : ι → ι → ℕ) {ℓ : ℕ} {σ τ : ι}
    (hσ : α σ ≠ 0) (hτ : α τ ≠ 0) (hst : lam σ ≠ lam τ)
    (hmin : ∀ π₁ π₂ : ι, α π₁ ≠ 0 → α π₂ ≠ 0 → lam π₁ ≠ lam π₂ →
      ℓ ≤ dist π₁ π₂)
    (hβ : ∀ η, β η = lam η * α η)
    (hExtra : ∀ η : ι, η ≠ σ → η ≠ τ → (∃ x, E η x ≠ 0) →
      dist η σ < ℓ ∧ dist η τ < ℓ)
    (hindep : ∀ c₀ c₁ : F, c₀ • E σ + c₁ • E τ = 0 → c₀ = 0 ∧ c₁ = 0)
    (hZ : ∀ x, (∑ η, α η • E η) x = 0 → (∑ η, β η • E η) x = 0) : False := by
  have hστ : σ ≠ τ := by
    intro h
    apply hst
    rw [h]
  have hterm : ∀ η : ι, η ≠ σ → η ≠ τ →
      α η • E η = 0 ∧ β η • E η = 0 := by
    intro η hησ hητ
    by_cases hE : ∃ x, E η x ≠ 0
    · have hlens := hExtra η hησ hητ hE
      have hαη : α η = 0 :=
        eq_zero_of_minimal_scalar_pair_of_dist_lt_of_dist_lt
          α lam dist hmin hσ hτ hst hlens.1 hlens.2
      have hβη : β η = 0 := by rw [hβ η, hαη, mul_zero]
      exact ⟨by rw [hαη, zero_smul], by rw [hβη, zero_smul]⟩
    · push Not at hE
      have hE0 : E η = 0 := by
        ext x
        exact hE x
      exact ⟨by rw [hE0, smul_zero], by rw [hE0, smul_zero]⟩
  have hsum_endpoints (γ : ι → F)
      (hγ : ∀ η : ι, η ≠ σ → η ≠ τ → γ η • E η = 0) :
      (∑ η, γ η • E η) = γ σ • E σ + γ τ • E τ := by
    have hsub : ({σ, τ} : Finset ι) ⊆ Finset.univ := Finset.subset_univ _
    have hsum := Finset.sum_subset hsub (fun η _hηuniv hηpair => by
      have hησ : η ≠ σ := by
        intro h
        subst η
        exact hηpair (Finset.mem_insert_self σ {τ})
      have hητ : η ≠ τ := by
        intro h
        subst η
        exact hηpair (Finset.mem_insert_of_mem (Finset.mem_singleton_self τ))
      exact hγ η hησ hητ)
    rw [Finset.sum_pair hστ] at hsum
    exact hsum.symm
  have hsumα := hsum_endpoints α (fun η hησ hητ => (hterm η hησ hητ).1)
  have hsumβ := hsum_endpoints β (fun η hησ hητ => (hterm η hησ hητ).2)
  have hscalar : lam σ = lam τ := by
    apply scalar_eq_of_independent_twoEndpointPencil
      (E σ) (E τ) (α σ) (α τ) (β σ) (β τ) (lam σ) (lam τ)
      hσ hτ (hβ σ) (hβ τ) hindep
    intro x hx
    have hxsum : (∑ η, α η • E η) x = 0 := by
      rw [hsumα]
      exact hx
    have hy := hZ x hxsum
    rw [hsumβ] at hy
    exact hy
  exact hst hscalar

/-- A two-color weighted pencil rules out a minimal unequal-scalar pair.

`A` and `B` are the aggregate evaluation forms of the scalar classes of `σ`
and `τ`.  Any word with a nonzero evaluation form must either belong to one of
these classes or lie in the strict minimal-pair lens.  The latter alternative
has zero coefficients by the lens lemma.  Thus the full weighted forms split
as `A + B` and `lam σ • A + lam τ • B`, and independence gives a contradiction.

Unlike the preceding single-endpoint theorem, this version permits additional
nonzero words outside the strict lens when their scalars already agree with an
endpoint.  A third scalar color outside the lens remains an exact obstruction. -/
theorem false_of_minimal_scalar_pair_of_independent_twoColor_weighted_pencil
    {ι : Type v} [Fintype ι] {n : ℕ} {M : Fin n → Type w}
    [∀ i, AddCommGroup (M i)] [∀ i, Module F (M i)]
    (α β lam : ι → F) (E : ι → ((∀ i, M i) →ₘₗ[F] F))
    (dist : ι → ι → ℕ) {ℓ : ℕ} {σ τ : ι}
    (A B : (∀ i, M i) →ₘₗ[F] F)
    (hσ : α σ ≠ 0) (hτ : α τ ≠ 0) (hst : lam σ ≠ lam τ)
    (hmin : ∀ π₁ π₂ : ι, α π₁ ≠ 0 → α π₂ ≠ 0 → lam π₁ ≠ lam π₂ →
      ℓ ≤ dist π₁ π₂)
    (hβ : ∀ η, β η = lam η * α η)
    (hA : A = ∑ η ∈ Finset.univ.filter (fun η => lam η = lam σ), α η • E η)
    (hB : B = ∑ η ∈ Finset.univ.filter (fun η => lam η = lam τ), α η • E η)
    (hColor : ∀ η : ι, (∃ x, E η x ≠ 0) →
      lam η = lam σ ∨ lam η = lam τ ∨ (dist η σ < ℓ ∧ dist η τ < ℓ))
    (hindep : ∀ c₀ c₁ : F, c₀ • A + c₁ • B = 0 → c₀ = 0 ∧ c₁ = 0)
    (hZ : ∀ x, (∑ η, α η • E η) x = 0 → (∑ η, β η • E η) x = 0) : False := by
  let C₀ := Finset.univ.filter (fun η => lam η = lam σ)
  let C₁ := Finset.univ.filter (fun η => lam η = lam τ)
  change A = ∑ η ∈ C₀, α η • E η at hA
  change B = ∑ η ∈ C₁, α η • E η at hB
  have hdisj : Disjoint C₀ C₁ := by
    rw [Finset.disjoint_left]
    intro η hη₀ hη₁
    have h₀ := (Finset.mem_filter.mp hη₀).2
    have h₁ := (Finset.mem_filter.mp hη₁).2
    exact hst (h₀.symm.trans h₁)
  have hzero : ∀ η : ι, η ∉ C₀ → η ∉ C₁ →
      α η • E η = 0 ∧ β η • E η = 0 := by
    intro η hη₀ hη₁
    have hnot₀ : lam η ≠ lam σ := by
      intro h
      apply hη₀
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ η, h⟩
    have hnot₁ : lam η ≠ lam τ := by
      intro h
      apply hη₁
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ η, h⟩
    by_cases hE : ∃ x, E η x ≠ 0
    · rcases hColor η hE with h₀ | h₁ | hlens
      · exact (hnot₀ h₀).elim
      · exact (hnot₁ h₁).elim
      · have hαη : α η = 0 :=
          eq_zero_of_minimal_scalar_pair_of_dist_lt_of_dist_lt
            α lam dist hmin hσ hτ hst hlens.1 hlens.2
        have hβη : β η = 0 := by rw [hβ η, hαη, mul_zero]
        exact ⟨by rw [hαη, zero_smul], by rw [hβη, zero_smul]⟩
    · push Not at hE
      have hE0 : E η = 0 := by
        ext x
        exact hE x
      exact ⟨by rw [hE0, smul_zero], by rw [hE0, smul_zero]⟩
  have hsum_color (γ : ι → F)
      (hγ : ∀ η : ι, η ∉ C₀ → η ∉ C₁ → γ η • E η = 0) :
      (∑ η, γ η • E η) = ∑ η ∈ C₀ ∪ C₁, γ η • E η := by
    have hsum := Finset.sum_subset (s₁ := C₀ ∪ C₁) (s₂ := Finset.univ)
      (Finset.subset_univ _) (fun η _hηuniv hη => by
        have hη₀ : η ∉ C₀ := fun h => hη (Finset.mem_union_left C₁ h)
        have hη₁ : η ∉ C₁ := fun h => hη (Finset.mem_union_right C₀ h)
        exact hγ η hη₀ hη₁)
    exact hsum.symm
  have hsumα : (∑ η, α η • E η) = A + B := by
    calc
      (∑ η, α η • E η) = ∑ η ∈ C₀ ∪ C₁, α η • E η :=
        hsum_color α (fun η hη₀ hη₁ => (hzero η hη₀ hη₁).1)
      _ = (∑ η ∈ C₀, α η • E η) + (∑ η ∈ C₁, α η • E η) :=
        Finset.sum_union hdisj
      _ = A + B := by rw [hA, hB]
  have hβsum₀ : (∑ η ∈ C₀, β η • E η) = lam σ • A := by
    rw [hA, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro η hη
    have hlam := (Finset.mem_filter.mp hη).2
    rw [hβ η, hlam, mul_smul]
  have hβsum₁ : (∑ η ∈ C₁, β η • E η) = lam τ • B := by
    rw [hB, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro η hη
    have hlam := (Finset.mem_filter.mp hη).2
    rw [hβ η, hlam, mul_smul]
  have hsumβ : (∑ η, β η • E η) = lam σ • A + lam τ • B := by
    calc
      (∑ η, β η • E η) = ∑ η ∈ C₀ ∪ C₁, β η • E η :=
        hsum_color β (fun η hη₀ hη₁ => (hzero η hη₀ hη₁).2)
      _ = (∑ η ∈ C₀, β η • E η) + (∑ η ∈ C₁, β η • E η) :=
        Finset.sum_union hdisj
      _ = lam σ • A + lam τ • B := by rw [hβsum₀, hβsum₁]
  have hZgroup : ∀ x, A x + B x = 0 → lam σ * A x + lam τ * B x = 0 := by
    intro x hx
    have hxsum : (∑ η, α η • E η) x = 0 := by
      rw [hsumα]
      exact hx
    have hy := hZ x hxsum
    rw [hsumβ] at hy
    exact hy
  exact hst (scalar_eq_of_independent_twoColorPencil A B (lam σ) (lam τ) hindep hZgroup)

end Zpd.PaperM2.TranspositionSync
