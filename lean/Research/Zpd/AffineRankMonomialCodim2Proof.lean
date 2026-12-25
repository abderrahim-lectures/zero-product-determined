import Research.Zpd.AffineRankMonomialUpper

/-!
# The codimension-two criterion `lem:codim2`

This file formalizes `lem:codim2` of `papers/zpd-affine-rank-monomial.tex`:
over a field `K`, the existence of an affine subspace of `V_K` of dimension at
least `42` avoiding rank at most two is equivalent to the existence of a
nonzero functional `σ` on `K_S` killing `K^{(1)}` with `dim D_1(σ) ≤ 42`.

The backward direction (constructing the avoiding affine flat from `σ`) is
proved over an arbitrary field.  The forward direction is proved here for
fields with two elements (in particular `F₂`), where the avoiding condition
forces the complementary functional to be constant on the completion slice.
-/

open Matrix
open scoped BigOperators Matrix

set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace ZpdAffineRank
namespace Monomial

variable {K : Type*} [Field K]

/-! ## Elementary rank lemmas for `7 × 7` matrices -/

lemma rank_pos_of_entry_ne_zero_gen7 {i j : Fin 7} {M : Mat7 K}
    (h : M i j ≠ 0) : 1 ≤ M.rank := by
  let r : Fin 1 → Fin 7 := fun _ => i
  let c : Fin 1 → Fin 7 := fun _ => j
  have hdet : (M.submatrix r c).det ≠ 0 := by
    simp only [Matrix.det_fin_one]
    change M i j ≠ 0
    exact h
  have hrank : (M.submatrix r c).rank = 1 := by
    rw [Matrix.rank_of_det_ne_zero hdet, Fintype.card_fin]
  have hle := Matrix.rank_submatrix_le_of_finite_height M r c
  rw [hrank] at hle
  exact hle

lemma rank_add_le_mat7 (A B : Mat7 K) : (A + B).rank ≤ A.rank + B.rank := by
  rw [← Matrix.finrank_range_mulVecLin (A + B),
    ← Matrix.finrank_range_mulVecLin A, ← Matrix.finrank_range_mulVecLin B]
  have hsub : (LinearMap.range (A + B).mulVecLin) ≤
      LinearMap.range A.mulVecLin ⊔ LinearMap.range B.mulVecLin := by
    rintro y ⟨x, rfl⟩
    have hx : (A + B).mulVecLin x = A.mulVecLin x + B.mulVecLin x := by
      change (A + B).mulVec x = A.mulVec x + B.mulVec x
      exact Matrix.add_mulVec A B x
    rw [hx]
    exact Submodule.add_mem_sup ⟨x, rfl⟩ ⟨x, rfl⟩
  calc Module.finrank K (LinearMap.range (A + B).mulVecLin)
      ≤ Module.finrank K ↥(LinearMap.range A.mulVecLin ⊔
          LinearMap.range B.mulVecLin) := Submodule.finrank_mono hsub
    _ ≤ Module.finrank K (LinearMap.range A.mulVecLin) +
          Module.finrank K (LinearMap.range B.mulVecLin) :=
        Submodule.finrank_add_le_finrank_add_finrank _ _

lemma rank_smul_le_mat7 (a : K) (A : Mat7 K) : (a • A).rank ≤ A.rank := by
  by_cases ha : a = 0
  · rw [ha, zero_smul, Matrix.rank_zero]
    exact Nat.zero_le _
  · have h := Matrix.rank_smul_of_mem_nonZeroDivisors A
      (mem_nonZeroDivisors_of_ne_zero ha)
    exact le_of_eq h

/-! ## The top-left block map `Vmon K → KSpace K` -/

/-- Restriction of the top-left block map to `Vmon K`, with values in `KSpace K`. -/
noncomputable def topLeftKS (K : Type*) [Field K] : Vmon K →ₗ[K] KSpace K where
  toFun z := ⟨topLeftLin K z.1, (mem_Vmon_iff z.1).mp z.2⟩
  map_add' A B := by
    apply Subtype.ext
    change topLeftLin K (A.1 + B.1) = topLeftLin K A.1 + topLeftLin K B.1
    exact map_add (topLeftLin K) A.1 B.1
  map_smul' a A := by
    apply Subtype.ext
    change topLeftLin K (a • A.1) = a • topLeftLin K A.1
    exact map_smul (topLeftLin K) a A.1

@[simp] lemma topLeftKS_apply (z : Vmon K) :
    (topLeftKS K z).1 = topLeftLin K z.1 := rfl

lemma topLeftKS_embKSLin (C : KSpace K) :
    topLeftKS K (embKSLin K C) = C := by
  apply Subtype.ext
  change topLeftLin K (emb5 K C.1) = C.1
  exact topLeft_emb5 C.1

/-- The linear functional `σ` transported to `Vmon K` along the top-left block. -/
noncomputable def liftSigma (σ : Module.Dual K (KSpace K)) : Vmon K →ₗ[K] K :=
  σ.comp (topLeftKS K)

lemma liftSigma_apply (σ : Module.Dual K (KSpace K)) (z : Vmon K) :
    liftSigma σ z = σ (topLeftKS K z) := rfl

lemma liftSigma_embKSLin (σ : Module.Dual K (KSpace K)) (C : KSpace K) :
    liftSigma σ (embKSLin K C) = σ C := by
  rw [liftSigma_apply, topLeftKS_embKSLin]

lemma liftSigma_ne_zero {σ : Module.Dual K (KSpace K)} (hσ : σ ≠ 0) :
    liftSigma σ ≠ 0 := by
  intro hzero
  apply hσ
  ext C
  have h := LinearMap.congr_fun hzero (embKSLin K C)
  simpa only [liftSigma_embKSLin, LinearMap.zero_apply] using h

lemma liftSigma_kills_D1 (σ : Module.Dual K (KSpace K)) :
    D1 σ ≤ LinearMap.ker (liftSigma σ) := by
  apply Submodule.span_le.mpr
  rintro v ⟨z, hz, z', hz', rfl⟩
  rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, liftSigma_apply, liftSigma_apply]
  have hz1 : σ (topLeftKS K z) = 1 := hz.2
  have hz'1 : σ (topLeftKS K z') = 1 := hz'.2
  rw [hz1, hz'1, sub_self]

lemma liftSigma_eq_one_of_mem_Zsigma {σ : Module.Dual K (KSpace K)}
    {z : Vmon K} (hz : z ∈ Zsigma σ) : liftSigma σ z = 1 := hz.2

/-! ## Pairs of independent functionals -/

/-- Two functionals form an independent pair if no nonzero linear combination
is zero. -/
def IndepPair {M : Type*} [AddCommGroup M] [Module K M]
    (f g : M →ₗ[K] K) : Prop :=
  ∀ a b : K, a • f + b • g = 0 → a = 0 ∧ b = 0

/-- The pair map `M → K^2` associated to two functionals. -/
noncomputable def pairLin {M : Type*} [AddCommGroup M] [Module K M]
    (f g : M →ₗ[K] K) : M →ₗ[K] (Fin 2 → K) :=
  LinearMap.pi (fun i : Fin 2 => if i = 0 then f else g)

@[simp] lemma pairLin_apply_zero {M : Type*} [AddCommGroup M] [Module K M]
    (f g : M →ₗ[K] K) (z : M) : pairLin f g z 0 = f z := by
  simp only [pairLin, LinearMap.pi_apply, ite_true]

@[simp] lemma pairLin_apply_one {M : Type*} [AddCommGroup M] [Module K M]
    (f g : M →ₗ[K] K) (z : M) : pairLin f g z 1 = g z := by
  simp only [pairLin, LinearMap.pi_apply]
  have h : (1 : Fin 2) ≠ 0 := by norm_num
  rw [if_neg h]

lemma indepPair_iff_linearIndependent {M : Type*} [AddCommGroup M] [Module K M]
    (f g : M →ₗ[K] K) :
    IndepPair f g ↔ LinearIndependent K ![f, g] := by
  rw [LinearIndependent.pair_iff]
  constructor
  · intro h a b hab
    exact h a b hab
  · intro h a b hab
    exact h a b hab

lemma pairLin_eq_smul_single {M : Type*} [AddCommGroup M] [Module K M]
    (f g : M →ₗ[K] K) (z : M) :
    pairLin f g z =
      f z • (Pi.single (0 : Fin 2) (1 : K)) +
        g z • (Pi.single (1 : Fin 2) (1 : K)) := by
  funext i
  fin_cases i
  · simp only [Fin.zero_eta, pairLin_apply_zero, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, Pi.single_eq_same, Pi.single_eq_of_ne (by norm_num : (0 : Fin 2) ≠ 1),
      mul_one, mul_zero, add_zero, zero_add]
  · simp only [Fin.mk_one, pairLin_apply_one, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, Pi.single_eq_same, Pi.single_eq_of_ne (by norm_num : (1 : Fin 2) ≠ 0),
      mul_one, mul_zero, add_zero, zero_add]

lemma pairLin_surjective_of_indep {M : Type*} [AddCommGroup M] [Module K M]
    (f g : M →ₗ[K] K) (hind : IndepPair f g) :
    Function.Surjective (pairLin f g) := by
  rw [← LinearMap.dualMap_injective_iff]
  intro α β hαβ
  have hzero : (pairLin f g).dualMap (α - β) = 0 := by
    rw [map_sub, hαβ, sub_self]
  have key : ∀ γ : Module.Dual K (Fin 2 → K),
      (pairLin f g).dualMap γ = 0 → γ = 0 := by
    intro γ hγ
    have hfun : (γ (Pi.single (0 : Fin 2) (1 : K))) • f +
        (γ (Pi.single (1 : Fin 2) (1 : K))) • g = 0 := by
      apply LinearMap.ext
      intro z
      have hz : γ (pairLin f g z) = 0 := LinearMap.congr_fun hγ z
      rw [pairLin_eq_smul_single, map_add, map_smul, map_smul] at hz
      simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
        LinearMap.zero_apply]
      rw [mul_comm (γ (Pi.single (0 : Fin 2) (1 : K))) (f z),
        mul_comm (γ (Pi.single (1 : Fin 2) (1 : K))) (g z)]
      exact hz
    have hγ0 : γ (Pi.single (0 : Fin 2) (1 : K)) = 0 :=
      (hind _ _ hfun).1
    have hγ1 : γ (Pi.single (1 : Fin 2) (1 : K)) = 0 :=
      (hind _ _ hfun).2
    apply LinearMap.ext
    intro y
    have hy : y = y 0 • (Pi.single (0 : Fin 2) (1 : K)) +
        y 1 • (Pi.single (1 : Fin 2) (1 : K)) := by
      funext i
      fin_cases i
      · simp only [Fin.zero_eta, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          Pi.single_eq_same, Pi.single_eq_of_ne (by norm_num : (0 : Fin 2) ≠ 1),
          mul_one, mul_zero, add_zero, zero_add]
      · simp only [Fin.mk_one, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          Pi.single_eq_same, Pi.single_eq_of_ne (by norm_num : (1 : Fin 2) ≠ 0),
          mul_one, mul_zero, add_zero, zero_add]
    rw [hy, map_add, map_smul, map_smul, hγ0, hγ1]
    simp only [LinearMap.zero_apply, smul_zero, add_zero]
  exact sub_eq_zero.mp (key (α - β) hzero)

/-! ## A linear functional independent of a given functional on a quotient of
dimension at least two -/

/-- If `D ≤ ker σ` and `finrank D ≤ 42` in a `44`-dimensional space, then there
is a functional `lam` independent of `σ` and vanishing on `D`. -/
lemma exists_indep_functional_killing_submodule
    {M : Type*} [AddCommGroup M] [Module K M] [Module.Finite K M]
    (hM : Module.finrank K M = 44)
    (σ : M →ₗ[K] K) (hσ : σ ≠ 0)
    (D : Submodule K M) (hDle : D ≤ LinearMap.ker σ)
    (hD : Module.finrank K D ≤ 42) :
    ∃ lam : M →ₗ[K] K, IndepPair σ lam ∧ D ≤ LinearMap.ker lam := by
  classical
  let Q := M ⧸ D
  have hquot : Module.finrank K Q + Module.finrank K D = 44 := by
    rw [Submodule.finrank_quotient_add_finrank, hM]
  have hDlt : Module.finrank K D ≤ 44 := le_trans hD (by norm_num)
  have hQeq : Module.finrank K Q = 44 - Module.finrank K D := by
    calc Module.finrank K Q
        = (Module.finrank K Q + Module.finrank K D) - Module.finrank K D :=
          (Nat.add_sub_cancel _ _).symm
      _ = 44 - Module.finrank K D := by rw [hquot]
  have hQge : 2 ≤ Module.finrank K Q := by
    rw [hQeq]
    apply Nat.le_sub_of_add_le
    have h := Nat.add_le_add_left hD 2
    norm_num at h ⊢
    exact h
  let σQ : Q →ₗ[K] K := D.liftQ σ hDle
  have hσQ_comp : σQ.comp (Submodule.mkQ D) = σ := by
    apply LinearMap.ext
    intro x
    rfl
  have hσQ : σQ ≠ 0 := by
    intro hzero
    apply hσ
    rw [← hσQ_comp, hzero]
    apply LinearMap.ext
    intro x
    rfl
  have hex : ∃ y : Q, σQ y ≠ 0 := by
    by_contra hcon
    apply hσQ
    apply LinearMap.ext
    intro q
    by_contra hq
    exact hcon ⟨q, hq⟩
  obtain ⟨q0, hq0⟩ := hex
  have hσQ_surj : Function.Surjective σQ := by
    intro x
    let c : K := x * (σQ q0)⁻¹
    refine ⟨c • q0, ?_⟩
    rw [map_smul]
    change c * σQ q0 = x
    dsimp only [c]
    rw [mul_assoc, inv_mul_cancel₀ hq0, mul_one]
  have hkerdim : Module.finrank K (LinearMap.ker σQ) = Module.finrank K Q - 1 := by
    have h := finrank_ker_of_surjective (K := K) σQ hσQ_surj
    rw [Module.finrank_self] at h
    exact h
  have hkerpos : 0 < Module.finrank K (LinearMap.ker σQ) := by
    rw [hkerdim]
    apply Nat.sub_pos_of_lt
    exact lt_of_lt_of_le (by norm_num : (1 : ℕ) < 2) hQge
  have hkernt : Nontrivial (LinearMap.ker σQ) := Module.finrank_pos_iff.mp hkerpos
  obtain ⟨y, hyne⟩ : ∃ y : LinearMap.ker σQ, y ≠ 0 := by
    obtain ⟨y0, y1, hy01⟩ := exists_pair_ne (LinearMap.ker σQ)
    by_cases h0 : y0 = 0
    · refine ⟨y1, ?_⟩
      intro h1
      exact hy01 (by rw [h0, h1])
    · exact ⟨y0, h0⟩
  have hy : σQ (y : Q) = 0 := y.2
  have hyne' : (y : Q) ≠ 0 := fun h => hyne (Subtype.ext h)
  obtain ⟨lamQ, hlamQy⟩ := Module.Projective.exists_dual_ne_zero K (x := (y : Q)) hyne' 
  have hindQ : IndepPair σQ lamQ := by
    intro a b hab
    have h1 := LinearMap.congr_fun hab (y : Q)
    simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      LinearMap.zero_apply, hy, mul_zero, zero_add] at h1
    have hb : b = 0 := (mul_eq_zero.mp h1).resolve_right hlamQy
    subst hb
    have h2 := LinearMap.congr_fun hab q0
    simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      LinearMap.zero_apply, zero_smul, add_zero] at h2
    exact ⟨(mul_eq_zero.mp h2).resolve_right hq0, rfl⟩
  let lam : M →ₗ[K] K := lamQ.comp (Submodule.mkQ D)
  refine ⟨lam, ?_, ?_⟩
  · intro a b hab
    have hQ : a • σQ + b • lamQ = 0 := by
      apply LinearMap.ext
      intro q
      obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective D q
      have h := LinearMap.congr_fun hab x
      change a • σ x + b • lam x = 0 at h
      have hσx : σ x = σQ (Submodule.mkQ D x) := by
        rw [← hσQ_comp]
        rfl
      have hlams : lam x = lamQ (Submodule.mkQ D x) := rfl
      rw [hσx, hlams] at h
      simpa only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
        LinearMap.zero_apply] using h
    exact hindQ a b hQ
  · intro x hx
    rw [LinearMap.mem_ker]
    change lamQ (Submodule.mkQ D x) = 0
    have hxD : Submodule.mkQ D x = 0 := (Submodule.Quotient.mk_eq_zero D).mpr hx
    rw [hxD, map_zero]


/-! ## The backward direction of `lem:codim2` -/

lemma rank_topLeftKS_le (z : Vmon K) :
    (topLeftKS K z).1.rank ≤ z.1.rank := by
  change (z.1.submatrix fin5to7 fin5to7).rank ≤ z.1.rank
  exact Matrix.rank_submatrix_le_of_finite_height z.1 fin5to7 fin5to7

lemma mem_Zsigma_iff (σ : Module.Dual K (KSpace K)) (z : Vmon K) :
    z ∈ Zsigma σ ↔ z.1.rank ≤ 2 ∧ liftSigma σ z = 1 := by
  constructor
  · intro hz
    exact ⟨hz.1, hz.2⟩
  · intro hz
    exact ⟨hz.1, hz.2⟩

/-- `D_1(σ)` is zero when the slice `Z_σ` is empty. -/
lemma D1_eq_bot_of_Zsigma_empty {σ : Module.Dual K (KSpace K)}
    (hZ : ¬ (Zsigma σ).Nonempty) : D1 σ = ⊥ := by
  rw [D1]
  have hset : {v : Vmon K | ∃ z ∈ Zsigma σ, ∃ z' ∈ Zsigma σ, v = z - z'} = ∅ := by
    ext v
    simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨z, hz, _⟩
    exact hZ ⟨z, hz⟩
  rw [hset, Submodule.span_empty]

/-- The backward implication: a good functional produces a `42`-dimensional
avoiding affine flat in `V_K`. -/
theorem lem_codim2_backward (K : Type*) [Field K] :
    ExistsGoodSigma K → HasAvoidingDim42 K := by
  intro hgood
  classical
  rcases hgood with ⟨σ, hσne, hkill, hDle42⟩
  let σV : Vmon K →ₗ[K] K := liftSigma σ
  have hσVne : σV ≠ 0 := liftSigma_ne_zero hσne
  have hDle : D1 σ ≤ LinearMap.ker σV := liftSigma_kills_D1 σ
  obtain ⟨lamV, hind, hlamD⟩ :=
    exists_indep_functional_killing_submodule
      (K := K) (M := Vmon K) (finrank_Vmon (K := K)) σV hσVne (D1 σ) hDle hDle42
  let φ : Vmon K →ₗ[K] (Fin 2 → K) := pairLin σV lamV
  have hφsurj : Function.Surjective φ := pairLin_surjective_of_indep σV lamV hind
  have hdir : ∀ p : Vmon K,
      Module.finrank K (affineFibre (Vmon K) φ p).direction = 42 := by
    intro p
    rw [finrank_affineFibre_direction_of_surjective (V := Vmon K) φ p hφsurj]
    rw [finrank_Vmon]
  by_cases hZne : (Zsigma σ).Nonempty
  · -- nonempty slice: use the value of `lamV` on a point of the slice
    obtain ⟨z0, hz0⟩ := hZne
    let c : K := lamV z0
    let tgt : Fin 2 → K := fun i => if i = 0 then (1 : K) else c + 1
    obtain ⟨p, hp⟩ := hφsurj tgt
    let S : AffineSubspace K (Mat7 K) := affineFibre (Vmon K) φ p
    refine ⟨S, ?_, ?_, ?_, ?_⟩
    · intro x hx
      obtain ⟨hxV, _⟩ := (mem_affineFibre_iff (V := Vmon K) (φ := φ) (p := p)).mp hx
      exact hxV
    · refine ⟨p.1, ?_⟩
      change p.1 ∈ affineFibre (Vmon K) φ p
      rw [mem_affineFibre_iff]
      refine ⟨p.2, ?_⟩
      rfl
    · change 42 ≤ Module.finrank K (affineFibre (Vmon K) φ p).direction
      rw [hdir p]
    · intro x hxS
      by_contra hnot
      have hxrank : x.rank ≤ 2 := by
        have hlt : x.rank < 3 := Nat.lt_of_not_ge hnot
        exact Nat.lt_succ_iff.mp hlt
      obtain ⟨hxV, hφeq⟩ :=
        (mem_affineFibre_iff (V := Vmon K) (φ := φ) (p := p)).mp hxS
      let z : Vmon K := ⟨x, hxV⟩
      have hφz : φ z = φ p := hφeq
      have hσz : σ (topLeftKS K z) = 1 := by
        have h0 := congrFun hφz 0
        change σV z = φ p 0 at h0
        rw [hp] at h0
        change σV z = tgt 0 at h0
        have ht0 : tgt 0 = 1 := by
          dsimp only [tgt]
          rw [if_pos rfl]
        rw [ht0] at h0
        exact h0
      have hzZ : z ∈ Zsigma σ := ⟨hxrank, hσz⟩
      have hlamz : lamV z = c + 1 := by
        have h1 := congrFun hφz 1
        change lamV z = φ p 1 at h1
        rw [hp] at h1
        change lamV z = tgt 1 at h1
        have ht1 : tgt 1 = c + 1 := by
          dsimp only [tgt]
          rw [if_neg (by norm_num : (1 : Fin 2) ≠ 0)]
        rw [ht1] at h1
        exact h1
      have hmemD : z - z0 ∈ D1 σ :=
        Submodule.subset_span ⟨z, hzZ, z0, hz0, rfl⟩
      have hlam0 : lamV (z - z0) = 0 :=
        LinearMap.mem_ker.mp (hlamD hmemD)
      have hlamcalc : lamV (z - z0) = (c + 1) - c := by
        rw [map_sub, hlamz]
      rw [hlamcalc] at hlam0
      have hone : (c + 1) - c = (1 : K) := by ring
      rw [hone] at hlam0
      exact one_ne_zero hlam0
  · -- empty slice: the functional equation `σV = 1` already excludes rank ≤ 2
    let tgt : Fin 2 → K := fun i => if i = 0 then (1 : K) else 0
    obtain ⟨p, hp⟩ := hφsurj tgt
    let S : AffineSubspace K (Mat7 K) := affineFibre (Vmon K) φ p
    refine ⟨S, ?_, ?_, ?_, ?_⟩
    · intro x hx
      obtain ⟨hxV, _⟩ := (mem_affineFibre_iff (V := Vmon K) (φ := φ) (p := p)).mp hx
      exact hxV
    · refine ⟨p.1, ?_⟩
      change p.1 ∈ affineFibre (Vmon K) φ p
      rw [mem_affineFibre_iff]
      refine ⟨p.2, ?_⟩
      rfl
    · change 42 ≤ Module.finrank K (affineFibre (Vmon K) φ p).direction
      rw [hdir p]
    · intro x hxS
      by_contra hnot
      have hxrank : x.rank ≤ 2 := by
        have hlt : x.rank < 3 := Nat.lt_of_not_ge hnot
        exact Nat.lt_succ_iff.mp hlt
      obtain ⟨hxV, hφeq⟩ :=
        (mem_affineFibre_iff (V := Vmon K) (φ := φ) (p := p)).mp hxS
      let z : Vmon K := ⟨x, hxV⟩
      have hφz : φ z = φ p := hφeq
      have hσz : σ (topLeftKS K z) = 1 := by
        have h0 := congrFun hφz 0
        change σV z = φ p 0 at h0
        rw [hp] at h0
        change σV z = tgt 0 at h0
        have ht0 : tgt 0 = 1 := by
          dsimp only [tgt]
          rw [if_pos rfl]
        rw [ht0] at h0
        exact h0
      exact hZne ⟨z, hxrank, hσz⟩


/-! ## Auxiliary lemmas for the forward direction over a two-element field -/

lemma exists_smul_eq_of_not_linearIndependent_pair
    {M : Type*} [AddCommGroup M] [Module K M] {x y : M}
    (hy : y ≠ 0) (h : ¬ LinearIndependent K ![x, y]) :
    ∃ c : K, x = c • y := by
  have h' : ¬ LinearIndependent K ![y, x] := fun hli =>
    h ((LinearIndependent.pair_symm_iff).mpr hli)
  rw [LinearIndependent.pair_iff' hy] at h'
  rw [not_forall] at h'
  obtain ⟨c, hc⟩ := h'
  refine ⟨c, ?_⟩
  have hcy : c • y = x := by
    by_contra hne
    exact hc hne
  exact hcy.symm

lemma finrank_span_le_one_of_pair_dep
    {M : Type*} [AddCommGroup M] [Module K M] [Module.Finite K M]
    {s : Set M} (hdep : ∀ x ∈ s, ∀ y ∈ s, ¬ LinearIndependent K ![x, y]) :
    Module.finrank K (Submodule.span K s) ≤ 1 := by
  classical
  by_cases hne : ∃ x ∈ s, x ≠ 0
  · obtain ⟨w, hwmem, hwne⟩ := hne
    rw [finrank_le_one_iff]
    let W := Submodule.span K s
    let wW : W := ⟨w, Submodule.subset_span hwmem⟩
    refine ⟨wW, ?_⟩
    intro z
    have hzprop : ∃ c : K, c • w = (z : M) := by
      refine Submodule.span_induction (p := fun x _ => ∃ c : K, c • w = x) ?_ ?_ ?_ ?_ z.2
      · intro x hx
        by_cases hxw : x = w
        · exact ⟨1, by rw [one_smul, hxw]⟩
        · have hnot : ¬ LinearIndependent K ![x, w] := fun hli =>
            hdep w hwmem x hx ((LinearIndependent.pair_symm_iff).mp hli)
          obtain ⟨c, hc⟩ := exists_smul_eq_of_not_linearIndependent_pair hwne hnot
          exact ⟨c, hc.symm⟩
      · exact ⟨0, zero_smul K w⟩
      · intro x y _ _ hx hy
        rcases hx with ⟨a, ha⟩
        rcases hy with ⟨b, hb⟩
        exact ⟨a + b, by rw [add_smul, ha, hb]⟩
      · intro a x _ hx
        rcases hx with ⟨b, hb⟩
        exact ⟨a * b, by rw [mul_smul, hb]⟩
    obtain ⟨c, hc⟩ := hzprop
    exact ⟨c, Subtype.ext hc⟩
  · have hs0 : ∀ x ∈ s, x = 0 := by
      intro x hx
      by_contra hxne
      exact hne ⟨x, hx, hxne⟩
    have hbot : Submodule.span K s = ⊥ := (Submodule.span_eq_bot).mpr hs0
    rw [hbot, finrank_bot K M]
    norm_num

lemma finrank_map_VOne_le_one (π : Vmon K →ₗ[K] (Fin 2 → K))
    (hdep : ∀ u v : Vmon K, u.1.rank ≤ 1 → v.1.rank ≤ 1 →
      ¬ LinearIndependent K ![π u, π v]) :
    Module.finrank K (Submodule.map π (VOne K)) ≤ 1 := by
  have hspan : Submodule.map π (VOne K) =
      Submodule.span K (π '' {z : Vmon K | z.1.rank ≤ 1}) := by
    rw [VOne, Submodule.map_span]
  rw [hspan]
  apply finrank_span_le_one_of_pair_dep
  rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
  exact hdep u v hu hv

/-- In a two-dimensional space, a nonzero functional has a complementary
independent functional. -/
lemma exists_indep_functional_of_finrank_two
    {M : Type*} [AddCommGroup M] [Module K M] [Module.Finite K M]
    (hM : Module.finrank K M = 2) (f : M →ₗ[K] K) (hf : f ≠ 0) :
    ∃ g : M →ₗ[K] K, IndepPair f g := by
  classical
  have hex : ∃ z : M, f z ≠ 0 := by
    by_contra hcon
    apply hf
    ext z
    by_contra hz
    exact hcon ⟨z, hz⟩
  obtain ⟨z0, hz0⟩ := hex
  have hf_surj : Function.Surjective f := by
    intro x
    refine ⟨(x * (f z0)⁻¹) • z0, ?_⟩
    rw [map_smul]
    change (x * (f z0)⁻¹) * f z0 = x
    rw [mul_assoc, inv_mul_cancel₀ hz0, mul_one]
  have hkerdim : Module.finrank K (LinearMap.ker f) = Module.finrank K M - 1 := by
    have h := finrank_ker_of_surjective (K := K) f hf_surj
    rw [Module.finrank_self] at h
    exact h
  have hkerpos : 0 < Module.finrank K (LinearMap.ker f) := by
    rw [hkerdim, hM]
    norm_num
  have hkernt : Nontrivial (LinearMap.ker f) := Module.finrank_pos_iff.mp hkerpos
  obtain ⟨y, hyne⟩ : ∃ y : LinearMap.ker f, y ≠ 0 := by
    obtain ⟨y0, y1, hy01⟩ := exists_pair_ne (LinearMap.ker f)
    by_cases h0 : y0 = 0
    · refine ⟨y1, ?_⟩
      intro h1
      exact hy01 (by rw [h0, h1])
    · exact ⟨y0, h0⟩
  have hy : f (y : M) = 0 := y.2
  have hyne' : (y : M) ≠ 0 := fun h => hyne (Subtype.ext h)
  obtain ⟨g, hgy⟩ := Module.Projective.exists_dual_ne_zero K (x := (y : M)) hyne'
  refine ⟨g, ?_⟩
  intro a b hab
  have h1 := LinearMap.congr_fun hab (y : M)
  simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    LinearMap.zero_apply, hy, mul_zero, zero_add] at h1
  have hb : b = 0 := (mul_eq_zero.mp h1).resolve_right hgy
  subst hb
  have h2 := LinearMap.congr_fun hab z0
  simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    LinearMap.zero_apply, zero_smul, add_zero] at h2
  exact ⟨(mul_eq_zero.mp h2).resolve_right hz0, rfl⟩

/-- Over a field in which every element is `0` or `1`, two distinct elements
differ by `1`. -/
lemma eq_add_one_of_ne_of_field_two (hK : ∀ x : K, x = 0 ∨ x = 1)
    {a b : K} (hne : a ≠ b) : a = b + 1 := by
  have h11 : (1 : K) + 1 = 0 := by
    rcases hK ((1 : K) + 1) with h0 | h1
    · exact h0
    · exfalso
      have h10 : (1 : K) = 0 := by
        have h := congrArg (fun x : K => x - 1) h1
        simpa using h
      exact one_ne_zero h10
  rcases hK a with ha | ha <;> rcases hK b with hb | hb
  · exact absurd (ha.trans hb.symm) hne
  · rw [ha, hb, h11.symm]
  · rw [ha, hb, zero_add]
  · exact absurd (ha.trans hb.symm) hne


/-- The slice-hitting property that suffices for the forward implication of
`lem:codim2`: a functional independent of `σ` which avoids one value on the
rank-at-most-two slice `Z_σ` is constant on `Z_σ`.  This holds over a field
with two elements; over a general field it is the precise geometric content
missing from the published proof (see the report). -/
def SliceConstOnZ (K : Type*) [Field K] : Prop :=
  ∀ (σ : Module.Dual K (KSpace K)), σ ≠ 0 → KillsKOne σ →
    ∀ (lam : Vmon K →ₗ[K] K), IndepPair (liftSigma σ) lam →
      ∀ b1 : K, (∀ z ∈ Zsigma σ, lam z ≠ b1) →
        ∀ z ∈ Zsigma σ, ∀ z' ∈ Zsigma σ, lam z = lam z'

/-- The forward implication of `lem:codim2`, assuming that the slice `Z_σ`
meets every affine hyperplane on which a complementary functional would have
to be constant (`SliceConstOnZ`). -/
theorem lem_codim2_forward_of_slice (K : Type*) [Field K]
    (hSlice : SliceConstOnZ K) :
    HasAvoidingDim42 K → ExistsGoodSigma K := by
  classical
  intro hA
  -- reduce to an avoiding affine flat of dimension exactly 42
  obtain ⟨S, hSV, hne, hdim, hav⟩ :=
    (hasAvoidingDim42_iff_exists_dim42 (K := K)).mp hA
  obtain ⟨p, hpS⟩ := hne
  have hpV : p ∈ Vmon K := hSV hpS
  let D : Submodule K (Mat7 K) := S.direction
  have hDV : D ≤ Vmon K := by
    intro d hd
    rw [AffineSubspace.mem_direction_iff_eq_vsub ⟨p, hpS⟩] at hd
    rcases hd with ⟨x, hxS, y, hyS, rfl⟩
    exact (Vmon K).sub_mem (hSV hxS) (hSV hyS)
  let Dv : Submodule K (Vmon K) :=
    Submodule.comap (Submodule.subtype (Vmon K)) D
  have hDvfin : Module.finrank K Dv = 42 := by
    have hEq := LinearEquiv.finrank_eq (Submodule.comapSubtypeEquivOfLe hDV)
    change Module.finrank K (Submodule.comap (Submodule.subtype (Vmon K)) D) = 42
    rw [hEq]
    exact hdim
  have hquot : Module.finrank K (Vmon K ⧸ Dv) + Module.finrank K Dv =
      Module.finrank K (Vmon K) := Submodule.finrank_quotient_add_finrank Dv
  rw [hDvfin, finrank_Vmon] at hquot
  have hqfin : Module.finrank K (Vmon K ⧸ Dv) = 2 := by
    have h2 : Module.finrank K (Vmon K ⧸ Dv) + 42 = 2 + 42 := by
      rw [hquot]
    exact Nat.add_right_cancel h2
  let eQ : (Vmon K ⧸ Dv) ≃ₗ[K] (Fin 2 → K) :=
    LinearEquiv.ofFinrankEq (Vmon K ⧸ Dv) (Fin 2 → K) (by
      rw [hqfin, Module.finrank_fin_fun])
  let π : Vmon K →ₗ[K] (Fin 2 → K) := eQ.toLinearMap.comp (Submodule.mkQ Dv)
  have hπsurj : Function.Surjective π :=
    eQ.surjective.comp (Submodule.mkQ_surjective Dv)
  have hπker : ∀ z : Vmon K, π z = 0 ↔ z ∈ Dv := by
    intro z
    constructor
    · intro hz
      have hz' : eQ (Submodule.mkQ Dv z) = 0 := hz
      have hmk0 : Submodule.mkQ Dv z = 0 := by
        apply eQ.injective
        rw [hz', map_zero]
      exact (Submodule.Quotient.mk_eq_zero Dv).mp hmk0
    · intro hz
      have hmk0 : Submodule.mkQ Dv z = 0 := (Submodule.Quotient.mk_eq_zero Dv).mpr hz
      change eQ (Submodule.mkQ Dv z) = 0
      rw [hmk0, map_zero]
  let pV : Vmon K := ⟨p, hpV⟩
  let b : Fin 2 → K := π pV
  have hπfiber : ∀ z : Vmon K, π z = π pV ↔ z.1 ∈ S := by
    intro z
    constructor
    · intro hz
      have hzsub : π (z - pV) = 0 := by rw [map_sub, hz, sub_self]
      have hmemDv : z - pV ∈ Dv := (hπker (z - pV)).mp hzsub
      have hmemD : (z - pV).1 ∈ D := by
        change z.1 - p ∈ D at hmemDv
        exact hmemDv
      have hmemD : z.1 -ᵥ p ∈ S.direction := by
        change z.1 - p ∈ S.direction at *
        exact hmemD
      exact (AffineSubspace.vsub_right_mem_direction_iff_mem hpS z.1).mp hmemD
    · intro hzS
      have hmemD : z.1 -ᵥ p ∈ S.direction :=
        (AffineSubspace.vsub_right_mem_direction_iff_mem hpS z.1).mpr hzS
      have hmemD' : z.1 - p ∈ D := hmemD
      have hmemDv : z - pV ∈ Dv := hmemD'
      have hzsub : π (z - pV) = 0 := (hπker (z - pV)).mpr hmemDv
      rw [map_sub] at hzsub
      exact sub_eq_zero.mp hzsub
  have hbne : b ≠ 0 := by
    intro hb0
    have hpDv : pV ∈ Dv := (hπker pV).mp hb0
    have hpD : p ∈ S.direction := by
      change p ∈ D at hpDv
      exact hpDv
    have h0S : (0 : Mat7 K) ∈ S := by
      rw [← AffineSubspace.vsub_right_mem_direction_iff_mem hpS (0 : Mat7 K)]
      have hneg : -p ∈ S.direction := S.direction.neg_mem hpD
      simpa only [vsub_eq_sub, zero_sub] using hneg
    have hrank0 := hav 0 h0S
    rw [Matrix.rank_zero] at hrank0
    norm_num at hrank0
  -- images of rank-one matrices are pairwise dependent
  have himg_dep : ∀ u v : Vmon K, u.1.rank ≤ 1 → v.1.rank ≤ 1 →
      ¬ LinearIndependent K ![π u, π v] := by
    intro u v hu hv hli
    let su : Submodule K (Fin 2 → K) :=
      Submodule.span K (Set.range ![π u, π v])
    have hsu_fin : Module.finrank K su = 2 := by
      rw [finrank_span_eq_card hli, Fintype.card_fin]
    have hsu_top : su = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      rw [hsu_fin, Module.finrank_fin_fun]
    have hb_mem : b ∈ su := by rw [hsu_top]; exact Submodule.mem_top
    rw [Submodule.mem_span_range_iff_exists_fun] at hb_mem
    obtain ⟨c, hc⟩ := hb_mem
    let a : K := c 0
    let d : K := c 1
    have hcomb : a • π u + d • π v = b := by
      have hc' := hc
      rw [Fin.sum_univ_two] at hc'
      change c 0 • π u + c 1 • π v = b at hc'
      simpa only [a, d] using hc' 
    let z : Vmon K := a • u + d • v
    have hπz : π z = b := by
      change π (a • u + d • v) = b
      rw [map_add, map_smul, map_smul, hcomb]
    have hzrank : z.1.rank ≤ 2 := by
      change (a • u.1 + d • v.1).rank ≤ 2
      calc (a • u.1 + d • v.1).rank
          ≤ (a • u.1).rank + (d • v.1).rank := rank_add_le_mat7 _ _
        _ ≤ u.1.rank + v.1.rank :=
            Nat.add_le_add (rank_smul_le_mat7 a u.1) (rank_smul_le_mat7 d v.1)
        _ ≤ 2 := by
            have := Nat.add_le_add hu hv
            simpa only [one_add_one_eq_two] using this
    have hzS : z.1 ∈ S := by
      rw [← hπfiber z]
      exact hπz
    have hrankz := hav z.1 hzS
    have : 3 ≤ 2 := le_trans hrankz hzrank
    norm_num at this
  -- the line spanned by the images of rank-one matrices
  let W1 : Submodule K (Fin 2 → K) := Submodule.map π (VOne K)
  have hWfin : Module.finrank K W1 ≤ 1 := finrank_map_VOne_le_one π himg_dep
  have hWspan : W1 = Submodule.span K (π '' {z : Vmon K | z.1.rank ≤ 1}) := by
    dsimp only [W1]
    rw [VOne, Submodule.map_span]
  have hbW : b ∉ W1 := by
    intro hbWmem
    have hex_u : ∃ u : Vmon K, u.1.rank ≤ 1 ∧ π u ≠ 0 := by
      by_contra hcon
      have hzero : ∀ u ∈ ({z : Vmon K | z.1.rank ≤ 1} : Set (Vmon K)), π u = 0 := by
        intro u hu
        by_contra hne
        exact hcon ⟨u, hu, hne⟩
      have hbot : W1 = ⊥ := by
        rw [hWspan, Submodule.span_eq_bot]
        rintro x ⟨u, hu, rfl⟩
        exact hzero u hu
      have hb0 : b ∈ (⊥ : Submodule K (Fin 2 → K)) := by
        rw [← hbot]
        exact hbWmem
      exact hbne hb0
    obtain ⟨u, hu, hπune⟩ := hex_u
    let w0 : W1 := ⟨π u, Submodule.mem_map.mpr
      ⟨u, Submodule.subset_span hu, rfl⟩⟩
    have hw0ne : w0 ≠ 0 := by
      intro h
      apply hπune
      exact congrArg Subtype.val h
    obtain ⟨w, hw⟩ := (finrank_le_one_iff (K := K) (V := ↥W1)).mp hWfin
    obtain ⟨c0, hc0⟩ := hw w0
    have hc0ne : c0 ≠ 0 := by
      intro h
      apply hw0ne
      rw [← hc0, h]
      simp only [zero_smul]
    let bW : W1 := ⟨b, hbWmem⟩
    obtain ⟨d, hd⟩ := hw bW
    have hw_eq : w = c0⁻¹ • w0 := by
      rw [← hc0, smul_smul, inv_mul_cancel₀ hc0ne, one_smul]
    have hmult : b = (d * c0⁻¹) • π u := by
      have h1 : d • w = bW := hd
      rw [hw_eq, smul_smul] at h1
      have h2 := congrArg Subtype.val h1
      change (d * c0⁻¹) • π u = b at h2
      exact h2.symm
    let z : Vmon K := (d * c0⁻¹) • u
    have hπz : π z = b := by
      change π ((d * c0⁻¹) • u) = b
      rw [map_smul]
      exact hmult.symm
    have hzrank : z.1.rank ≤ 1 := by
      change ((d * c0⁻¹) • u.1).rank ≤ 1
      exact le_trans (rank_smul_le_mat7 (d * c0⁻¹) u.1) hu
    have hzS : z.1 ∈ S := by
      rw [← hπfiber z]
      exact hπz
    have hzrankge := hav z.1 hzS
    have : 3 ≤ 1 := le_trans hzrankge hzrank
    norm_num at this
  -- choose the functional on `K^2` vanishing on the rank-one image line
  obtain ⟨f, hfb, hfmap⟩ :=
    Submodule.exists_dual_map_eq_bot_of_notMem (p := W1) hbW (inferInstance)
  have hfkill : ∀ w ∈ W1, f w = 0 := by
    intro w hw
    have hmem : f w ∈ Submodule.map f W1 := Submodule.mem_map.mpr ⟨w, hw, rfl⟩
    rw [hfmap] at hmem
    exact hmem
  let σ2 : Module.Dual K (Fin 2 → K) := (f b)⁻¹ • f
  have hσ2b : σ2 b = 1 := by
    change ((f b)⁻¹ • f) b = 1
    rw [LinearMap.smul_apply, smul_eq_mul, inv_mul_cancel₀ hfb]
  have hσ2kill : ∀ w ∈ W1, σ2 w = 0 := by
    intro w hw
    change ((f b)⁻¹ • f) w = 0
    rw [LinearMap.smul_apply, smul_eq_mul, hfkill w hw, mul_zero]
  let σ : Module.Dual K (KSpace K) := σ2.comp (π.comp (embKSLin K))
  have hσne : σ ≠ 0 := by
    intro hσ0
    have hσ2zero : σ2 = 0 := by
      apply LinearMap.ext
      intro y
      obtain ⟨z, hz⟩ := hπsurj y
      have hkill_emb : ∀ C : KSpace K, σ2 (π (embKSLin K C)) = 0 := by
        intro C
        have h := LinearMap.congr_fun hσ0 C
        exact h
      have hkill_border : ∀ u : Vmon K, u.1 ∈ borderU K → σ2 (π u) = 0 := by
        intro u hu
        have huVOne : u ∈ VOne K :=
          borderUInV_le_VOne (K := K) (show u ∈ borderUInV K from hu)
        exact hσ2kill (π u) (Submodule.mem_map.mpr ⟨u, huVOne, rfl⟩)
      let C : KSpace K := topLeftKS K z
      have hzdecomp : z = embKSLin K C + (z - embKSLin K C) := by abel
      have hborder : (z - embKSLin K C).1 ∈ borderU K := by
        change topLeftLin K (z.1 - (embKSLin K C).1) = 0
        have hval : (embKSLin K C).1 = emb5 K C.1 := rfl
        rw [hval, map_sub, topLeft_emb5]
        change topLeftLin K z.1 - C.1 = 0
        have hC : C.1 = topLeftLin K z.1 := rfl
        rw [hC, sub_self]
      have hsum : π z = π (embKSLin K C) + π (z - embKSLin K C) := by
        calc π z = π (embKSLin K C + (z - embKSLin K C)) := congrArg π hzdecomp
          _ = π (embKSLin K C) + π (z - embKSLin K C) := map_add _ _ _
      have h1 : σ2 (π z) = 0 := by
        rw [hsum, map_add, hkill_emb C, hkill_border _ hborder, add_zero]
      change σ2 y = 0
      rw [← hz]
      exact h1
    have h10 : (1 : K) = 0 := by
      rw [← hσ2b, hσ2zero]
      rfl
    exact one_ne_zero h10
  have hkill : KillsKOne σ := by
    intro C hC
    change σ2 (π (embKSLin K C)) = 0
    have hemb : embKSLin K C ∈ embKOneInV K :=
      Submodule.mem_map.mpr ⟨C, hC, rfl⟩
    have hVOne : embKSLin K C ∈ VOne K := embKOneInV_le_VOne hemb
    exact hσ2kill (π (embKSLin K C)) (Submodule.mem_map.mpr ⟨embKSLin K C, hVOne, rfl⟩)
  -- `liftSigma σ` agrees with `σ2 ∘ π` on all of `Vmon K`
  have hσV_eq : ∀ z : Vmon K, liftSigma σ z = σ2 (π z) := by
    intro z
    let C : KSpace K := topLeftKS K z
    have hzdecomp : z = embKSLin K C + (z - embKSLin K C) := by abel
    have htop_u : topLeftKS K (z - embKSLin K C) = 0 := by
      rw [map_sub, topLeftKS_embKSLin]
      change C - C = 0
      rw [sub_self]
    have hσu : liftSigma σ (z - embKSLin K C) = 0 := by
      rw [liftSigma_apply, htop_u, map_zero]
    have hborder : (z - embKSLin K C).1 ∈ borderU K := by
      have hu : topLeftKS K (z - embKSLin K C) = 0 := htop_u
      have := congrArg (fun w : KSpace K => w.1) hu
      change topLeftLin K (z.1 - (embKSLin K C).1) = 0
      simpa only [Submodule.coe_sub, topLeftKS_apply, Submodule.coe_zero] using this
    have huVOne : z - embKSLin K C ∈ VOne K :=
      borderUInV_le_VOne (show z - embKSLin K C ∈ borderUInV K from hborder)
    have hπu : σ2 (π (z - embKSLin K C)) = 0 :=
      hσ2kill (π (z - embKSLin K C))
        (Submodule.mem_map.mpr ⟨z - embKSLin K C, huVOne, rfl⟩)
    have hsum : π z = π (embKSLin K C) + π (z - embKSLin K C) := by
      calc π z = π (embKSLin K C + (z - embKSLin K C)) := congrArg π hzdecomp
        _ = π (embKSLin K C) + π (z - embKSLin K C) := map_add _ _ _
    calc liftSigma σ z
        = liftSigma σ (embKSLin K C) + liftSigma σ (z - embKSLin K C) := by
          calc liftSigma σ z
              = liftSigma σ (embKSLin K C + (z - embKSLin K C)) := congrArg (liftSigma σ) hzdecomp
            _ = liftSigma σ (embKSLin K C) + liftSigma σ (z - embKSLin K C) :=
                map_add _ _ _
      _ = σ C + 0 := by rw [liftSigma_embKSLin, hσu]
      _ = σ2 (π (embKSLin K C)) := by
          rw [add_zero]
          rfl
      _ = σ2 (π z) := by
          rw [hsum, map_add, hπu, add_zero]
  -- choose a complementary functional `λ2` on `K^2`
  have hind2_exists : ∃ lam2 : Module.Dual K (Fin 2 → K), IndepPair σ2 lam2 := by
    apply exists_indep_functional_of_finrank_two
    · rw [Module.finrank_fin_fun]
    · intro hσ20
      have h10 : (1 : K) = 0 := by
        rw [← hσ2b, hσ20]
        rfl
      exact one_ne_zero h10
  obtain ⟨lam2, hind2⟩ := hind2_exists
  let lamV : Vmon K →ₗ[K] K := lam2.comp π
  have hindV : IndepPair (liftSigma σ) lamV := by
    intro a c hab
    have hQ : a • σ2 + c • lam2 = 0 := by
      apply LinearMap.ext
      intro y
      obtain ⟨z, hz⟩ := hπsurj y
      have h := LinearMap.congr_fun hab z
      have hσVz : liftSigma σ z = σ2 (π z) := hσV_eq z
      change a • liftSigma σ z + c • lam2 (π z) = 0 at h
      rw [hσVz, hz] at h
      simpa only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
        LinearMap.zero_apply] using h
    exact hind2 a c hQ
  -- the two-element argument: `lamV` is constant on `Z_σ`
  have hpair2inj : Function.Injective (pairLin σ2 lam2) := by
    refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mpr ?_
    · rfl
    · exact pairLin_surjective_of_indep σ2 lam2 hind2
  have hpVsigma : liftSigma σ pV = 1 := by
    rw [hσV_eq pV]
    change σ2 b = 1
    exact hσ2b
  have hlam_avoid : ∀ z ∈ Zsigma σ, lamV z ≠ lamV pV := by
    intro z hz
    have hzσ : liftSigma σ z = 1 := hz.2
    intro heq
    have hpair_eq : pairLin σ2 lam2 (π z) = pairLin σ2 lam2 (π pV) := by
      funext i
      fin_cases i
      · change σ2 (π z) = σ2 (π pV)
        rw [← hσV_eq z, ← hσV_eq pV, hzσ, hpVsigma]
      · change lam2 (π z) = lam2 (π pV)
        exact heq
    have hπeq : π z = π pV := hpair2inj hpair_eq
    have hzS : z.1 ∈ S := (hπfiber z).mp hπeq
    have hrankz := hav z.1 hzS
    have : 3 ≤ 2 := le_trans hrankz hz.1
    norm_num at this
  have hlam_const : ∀ z ∈ Zsigma σ, ∀ z' ∈ Zsigma σ, lamV z = lamV z' :=
    hSlice σ hσne hkill lamV hindV (lamV pV) hlam_avoid
  -- bound `dim D_1(σ)`
  have hDleker : D1 σ ≤ LinearMap.ker (liftSigma σ) ⊓ LinearMap.ker lamV := by
    apply Submodule.span_le.mpr
    rintro v ⟨z, hz, z', hz', rfl⟩
    constructor
    · change liftSigma σ (z - z') = 0
      rw [map_sub, liftSigma_eq_one_of_mem_Zsigma hz,
        liftSigma_eq_one_of_mem_Zsigma hz', sub_self]
    · change lamV (z - z') = 0
      rw [map_sub, hlam_const z hz z' hz', sub_self]
  have hDle_pair : D1 σ ≤ LinearMap.ker (pairLin (liftSigma σ) lamV) := by
    intro v hv
    have hv' := hDleker hv
    have h1 : liftSigma σ v = 0 := LinearMap.mem_ker.mp hv'.1
    have h2 : lamV v = 0 := LinearMap.mem_ker.mp hv'.2
    rw [LinearMap.mem_ker]
    funext i
    fin_cases i
    · change liftSigma σ v = 0
      exact h1
    · change lamV v = 0
      exact h2
  have hDle42 : Module.finrank K (D1 σ) ≤ 42 := by
    by_cases hZ : (Zsigma σ).Nonempty
    · have hkerfin : Module.finrank K (LinearMap.ker (pairLin (liftSigma σ) lamV)) = 42 := by
        have hsurjp := pairLin_surjective_of_indep (liftSigma σ) lamV hindV
        have h := finrank_ker_of_surjective (K := K) (pairLin (liftSigma σ) lamV) hsurjp
        rw [finrank_Vmon, Module.finrank_fin_fun] at h
        exact h
      calc Module.finrank K (D1 σ)
          ≤ Module.finrank K (LinearMap.ker (pairLin (liftSigma σ) lamV)) :=
            Submodule.finrank_mono hDle_pair
        _ = 42 := hkerfin
    · have hbot : D1 σ = ⊥ := D1_eq_bot_of_Zsigma_empty hZ
      rw [hbot, finrank_bot K (Vmon K)]
      norm_num
  exact ⟨σ, hσne, hkill, hDle42⟩


/-- Over a field with two elements, `SliceConstOnZ` holds. -/
theorem sliceConstOnZ_of_field_two (K : Type*) [Field K]
    (hK : ∀ x : K, x = 0 ∨ x = 1) : SliceConstOnZ K := by
  intro σ hσne hkill lam hind b1 havoid z hz z' hz'
  have h1 : lam z = b1 + 1 :=
    eq_add_one_of_ne_of_field_two hK (havoid z hz)
  have h2 : lam z' = b1 + 1 :=
    eq_add_one_of_ne_of_field_two hK (havoid z' hz')
  exact h1.trans h2.symm

/-- The forward implication of `lem:codim2` over a field with two elements. -/
theorem lem_codim2_forward_of_field_two (K : Type*) [Field K]
    (hK : ∀ x : K, x = 0 ∨ x = 1) :
    HasAvoidingDim42 K → ExistsGoodSigma K :=
  lem_codim2_forward_of_slice K (sliceConstOnZ_of_field_two K hK)

/-- Every element of `F₂ = ZMod 2` is `0` or `1`. -/
theorem field_two_F2 : ∀ x : F2, x = 0 ∨ x = 1 := by
  intro x
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- `lem:codim2` over a field satisfying the slice-hitting property
`SliceConstOnZ`. -/
theorem lem_codim2_of_slice (K : Type*) [Field K] (hSlice : SliceConstOnZ K) :
    HasAvoidingDim42 K ↔ ExistsGoodSigma K :=
  ⟨lem_codim2_forward_of_slice K hSlice, lem_codim2_backward K⟩

/-- `lem:codim2` over a field in which every element is `0` or `1` (in
particular over `F₂`). -/
theorem lem_codim2_of_field_two (K : Type*) [Field K]
    (hK : ∀ x : K, x = 0 ∨ x = 1) :
    HasAvoidingDim42 K ↔ ExistsGoodSigma K :=
  ⟨lem_codim2_forward_of_field_two K hK, lem_codim2_backward K⟩

/-- `lem:codim2` over `F₂`. -/
theorem lem_codim2_f2 : HasAvoidingDim42 F2 ↔ ExistsGoodSigma F2 :=
  lem_codim2_of_field_two F2 field_two_F2

/-- The backward implication of `lem:codim2` over an arbitrary field (stated
with explicit argument `K`). -/
theorem lem_codim2_backward_field (K : Type*) [Field K] :
    ExistsGoodSigma K → HasAvoidingDim42 K :=
  lem_codim2_backward K

end Monomial
end ZpdAffineRank
