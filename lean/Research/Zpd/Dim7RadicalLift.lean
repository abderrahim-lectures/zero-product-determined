import Research.Zpd.Dim7Idempotent
import Research.Zpd.Dim7Peirce
import Research.Zpd.Dim7NonnilBase
import Research.Zpd.Dim7NonnilR34Integrated

/-!
# Radical-lift idempotents with nilpotent Peirce corners

The unitization argument in `Dim7Idempotent` is strengthened here.  The
idempotent is chosen to lift the identity of the image of the original
nonunital algebra in the semisimple quotient.  Consequently its complementary
Peirce corner maps into the nilpotent Jacobson radical.
-/

open Zpd.Dim7

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
set_option maxHeartbeats 800000

namespace ZpdDim7RadicalLift

variable {K : Type*} [Field K]

/-- In a semisimple ring, every two-sided ideal has an idempotent which is a
right identity on that ideal.  This retains the fixing property of the
projection that is discarded by `IsSemisimpleRing.ideal_eq_span_idempotent`. -/
lemma exists_idempotent_rightIdentity_mem_ideal_semisimple
    {R : Type*} [Ring R] [IsSemisimpleRing R] (I : Ideal R) :
    ∃ e : R, IsIdempotentElem e ∧ e ∈ I ∧ ∀ x ∈ I, x * e = x := by
  obtain ⟨J, hJ⟩ := exists_isCompl I
  obtain ⟨f, hf, hrange⟩ :=
    I.isIdempotentElemEquiv.symm (I.isComplEquivProj ⟨J, hJ⟩)
  refine ⟨f 1, LinearMap.isIdempotentElem_map_one_iff.mpr hf, ?_, ?_⟩
  · rw [← hrange]
    exact LinearMap.mem_range_self f 1
  · intro x hx
    have hxrange : x ∈ LinearMap.range f := by rwa [hrange]
    obtain ⟨y, rfl⟩ := LinearMap.mem_range.mp hxrange
    have hfix : f (f y) = f y := by
      have h := congrArg (fun g : Module.End R R => g y) hf.eq
      exact h
    have hmul : f (f y) = f y * f 1 := by
      have h := f.map_smul (f y) 1
      simpa only [smul_eq_mul, mul_one] using h
    rw [← hmul]
    exact hfix

/-- If a nonunital algebra embeds multiplicatively into a nilpotent ideal,
its nonunital power spans eventually vanish.  This is the generic form of
`ZpdDim7Idem.isNilpotent_of_inr_mem_jacobson_generic`. -/
lemma exists_powSubG_eq_bot_of_map_mem_nilpotent
    {B R : Type*} [NonUnitalRing B] [Module K B]
    [Ring R] [Algebra K R] [Nontrivial R]
    (J : Ideal R) [J.IsTwoSided] (hJnil : IsNilpotent J)
    (φ : B →ₗ[K] R) (hφ_mul : ∀ x y : B, φ (x * y) = φ x * φ y)
    (hφ_inj : Function.Injective φ) (hφJ : ∀ x : B, φ x ∈ J) :
    ∃ m : ℕ, ZpdDim7Idem.powSubG (K := K) B m = ⊥ := by
  let Jk : ℕ → Submodule K R := fun k => (J ^ k).restrictScalars K
  have hpow : ∀ k : ℕ,
      (ZpdDim7Idem.powSubG (K := K) B k).map φ ≤ Jk (k + 1) := by
    intro k
    induction k with
    | zero =>
        rw [ZpdDim7Idem.powSubG_zero, Submodule.map_top]
        rintro z ⟨x, rfl⟩
        change φ x ∈ J ^ 1
        rw [Submodule.pow_one]
        exact hφJ x
    | succ k ih =>
        change (Submodule.span K
          {z : B | ∃ x ∈ ZpdDim7Idem.powSubG (K := K) B k,
            ∃ y : B, z = x * y}).map φ ≤ Jk (k + 1 + 1)
        rw [Submodule.map_le_iff_le_comap, Submodule.span_le, Set.subset_def]
        rintro z hz
        rcases hz with ⟨x, hx, y, rfl⟩
        change φ (x * y) ∈ J ^ ((k + 1) + 1)
        rw [hφ_mul]
        have hxJ : φ x ∈ J ^ (k + 1) := ih ⟨x, hx, rfl⟩
        have hyJ : φ y ∈ J := hφJ y
        have hmul : φ x * φ y ∈ J ^ (k + 1) * J :=
          Ideal.mul_mem_mul hxJ hyJ
        change φ x * φ y ∈ J ^ (k + 1) * J
        exact hmul
  rcases hJnil with ⟨n, hn⟩
  have hn_pos : 0 < n := by
    by_contra hnot
    have hn0 : n = 0 := Nat.eq_zero_of_not_pos hnot
    have htop : (⊤ : Ideal R) = ⊥ := by
      calc
        (⊤ : Ideal R) = (1 : Ideal R) := (Ideal.one_eq_top (R := R)).symm
        _ = J ^ 0 := (Submodule.pow_zero J).symm
        _ = J ^ n := by rw [hn0]
        _ = (0 : Ideal R) := hn
        _ = ⊥ := rfl
    have h1 : (1 : R) ∈ (⊥ : Ideal R) := by
      rw [← htop]
      exact Submodule.mem_top
    have h10 : (1 : R) = 0 := (Submodule.mem_bot R).mp h1
    exact one_ne_zero h10
  refine ⟨n - 1, ?_⟩
  have hmn : (n - 1) + 1 = n := Nat.sub_add_cancel (Nat.succ_le_of_lt hn_pos)
  have hmap_m := hpow (n - 1)
  rw [hmn] at hmap_m
  apply le_antisymm _ bot_le
  intro z hz
  have hmem : φ z ∈ Jk n := hmap_m ⟨z, hz, rfl⟩
  have hmemI : φ z ∈ J ^ n := hmem
  rw [hn] at hmemI
  have hφ0 : φ z = 0 := (Submodule.mem_bot R).mp hmemI
  have hz0 : z = 0 := hφ_inj (by rw [hφ0, map_zero])
  simpa only [hz0] using (Submodule.mem_bot K).mpr rfl

/-- The complementary Peirce corner as a nonunital subalgebra. -/
noncomputable def peirceCornerSubalgebra
    {B : Type*} [NonUnitalRing B] [Module K B]
    [IsScalarTower K B B] [SMulCommClass K B B]
    (e : B) (he : e * e = e) : NonUnitalSubalgebra K B :=
  (ZpdPeirce.C (K := K) e).toNonUnitalSubalgebra (by
    intro x y hx hy
    exact ZpdPeirce.mul_mem_C_of_mem_C_of_mem_C he hx hy)

@[simp] lemma peirceCornerSubalgebra_toSubmodule
    {B : Type*} [NonUnitalRing B] [Module K B]
    [IsScalarTower K B B] [SMulCommClass K B B]
    (e : B) (he : e * e = e) :
    (peirceCornerSubalgebra (K := K) e he).toSubmodule =
      ZpdPeirce.C (K := K) e := by
  simp only [peirceCornerSubalgebra, Submodule.toNonUnitalSubalgebra_toSubmodule]

/-- Nilpotence of the complementary Peirce corner as a nonunital algebra. -/
def IsNilpotentPeirceCorner
    {B : Type*} [NonUnitalRing B] [Module K B]
    [IsScalarTower K B B] [SMulCommClass K B B]
    (e : B) (he : e * e = e) : Prop :=
  ∃ m : ℕ, ZpdDim7Idem.powSubG (K := K)
    (peirceCornerSubalgebra (K := K) e he) m = ⊥

/-- Idempotents in a finite-dimensional nonunital algebra can be chosen so
that the whole complementary Peirce corner lies in the Jacobson radical of
its unitization. -/
theorem exists_idempotent_corner_mem_jacobson_generic
    {B : Type*} [NonUnitalRing B] [Module K B]
    [IsScalarTower K B B] [SMulCommClass K B B] [Module.Finite K B] :
    ∃ e : B, ∃ he : e * e = e,
      ∀ c ∈ ZpdPeirce.C (K := K) e,
        (c : Unitization K B) ∈ Ring.jacobson (Unitization K B) := by
  let R := Unitization K B
  let J : Ideal R := Ring.jacobson R
  haveI hJtwo : J.IsTwoSided := by
    dsimp only [J]
    infer_instance
  letI : IsArtinianRing R := ZpdDim7Idem.unitization_artinian_general (K := K) (B := B)
  letI : IsSemiprimaryRing R := inferInstance
  let S := R ⧸ J
  letI : IsSemisimpleRing S := inferInstance
  let π : R →+* S := Ideal.Quotient.mk J
  let fst : R →+* K := (Unitization.fstHom K B).toRingHom
  let Aideal : Ideal R := RingHom.ker fst
  let Abar : Ideal S := Ideal.map π Aideal
  have hJnil : IsNilpotent J :=
    ZpdDim7Idem.unitization_jacobson_nilpotent_general (K := K) (B := B)
  have hJle : J ≤ Aideal :=
    ZpdDim7Idem.jacobson_le_ker_fstHom_general (K := K) (B := B)
  obtain ⟨ebar, hebar_idem, hebar_mem, hebar_right⟩ :=
    exists_idempotent_rightIdentity_mem_ideal_semisimple Abar
  rcases (Ideal.mem_map_iff_of_surjective π
    Ideal.Quotient.mk_surjective).mp hebar_mem with ⟨x0, hx0A, hx0π⟩
  have hebar_range : ebar ∈ π.range := ⟨x0, hx0π⟩
  have hker_nil : ∀ x ∈ RingHom.ker π, IsNilpotent x := by
    intro x hx
    have hxJ : x ∈ J := by
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      exact RingHom.mem_ker.mp hx
    rcases hJnil with ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have hmem : x ^ n ∈ (⊥ : Ideal R) := by
      have hp := Ideal.pow_mem_pow hxJ n
      rw [hn] at hp
      exact hp
    exact (Submodule.mem_bot R).mp hmem
  obtain ⟨e', he'_idem, he'_π⟩ :=
    exists_isIdempotentElem_eq_of_ker_isNilpotent π hker_nil ebar
      hebar_range hebar_idem
  have he'A : e' ∈ Aideal := by
    have hdiff_π : π (e' - x0) = 0 := by
      rw [map_sub, he'_π, hx0π, sub_self]
    have hdiff_J : e' - x0 ∈ J := Ideal.Quotient.eq_zero_iff_mem.mp hdiff_π
    have hdiff_A : e' - x0 ∈ Aideal := hJle hdiff_J
    have hsum : e' = (e' - x0) + x0 := by abel
    rw [hsum]
    exact Aideal.add_mem hdiff_A hx0A
  have he'_fst : e'.toProd.1 = 0 := by
    exact RingHom.mem_ker.mp he'A
  let a' : B := e'.snd
  have he'_inr : e' = (a' : R) := by
    apply Unitization.ext
    · exact he'_fst
    · rfl
  have ha'_mul : a' * a' = a' := by
    have hmulR : (a' : R) * (a' : R) = ((a' * a' : B) : R) :=
      (Unitization.inr_mul K a' a').symm
    have heqR : ((a' * a' : B) : R) = (a' : R) := by
      rw [← hmulR, ← he'_inr]
      exact he'_idem.eq
    exact Unitization.inr_injective (R := K) (A := B) heqR
  refine ⟨a', ha'_mul, ?_⟩
  intro c hc
  have hcA : (c : R) ∈ Aideal := by
    rw [RingHom.mem_ker]
    change (c : R).toProd.1 = 0
    rfl
  have hπcAbar : π (c : R) ∈ Abar := by
    rw [Ideal.mem_map_iff_of_surjective π Ideal.Quotient.mk_surjective]
    exact ⟨(c : R), hcA, rfl⟩
  have hright := hebar_right (π (c : R)) hπcAbar
  have hce' : (c : R) * e' = 0 := by
    have hc' := (ZpdPeirce.mem_C_iff ha'_mul c).mp hc
    rw [he'_inr, ← Unitization.inr_mul, hc'.2]
    exact Unitization.inr_zero K
  have hπzero : π (c : R) = 0 := by
    calc
      π (c : R) = π (c : R) * ebar := hright.symm
      _ = π ((c : R) * e') := by rw [map_mul, he'_π]
      _ = π 0 := by rw [hce']
      _ = 0 := map_zero π
  exact Ideal.Quotient.eq_zero_iff_mem.mp hπzero

/-- A nonnilpotent finite-dimensional nonunital algebra has a nonzero
idempotent whose complementary Peirce corner is nilpotent as a nonunital
algebra. -/
theorem exists_nonzero_idempotent_nilpotent_peirceCorner_generic
    {B : Type*} [NonUnitalRing B] [Module K B]
    [IsScalarTower K B B] [SMulCommClass K B B] [Module.Finite K B]
    (hnon : ¬ ∃ m : ℕ, ZpdDim7Idem.powSubG (K := K) B m = ⊥) :
    ∃ e : B, e ≠ 0 ∧ ∃ he : e * e = e,
      ∃ m : ℕ, ZpdDim7Idem.powSubG (K := K)
        (peirceCornerSubalgebra (K := K) e he) m = ⊥ := by
  obtain ⟨e, he, hmem⟩ :=
    exists_idempotent_corner_mem_jacobson_generic (K := K) (B := B)
  have hJnil : IsNilpotent (Ring.jacobson (Unitization K B)) :=
    ZpdDim7Idem.unitization_jacobson_nilpotent_general (K := K) (B := B)
  have hne : e ≠ 0 := by
    intro he0
    subst e
    apply hnon
    refine ZpdDim7Idem.isNilpotent_of_inr_mem_jacobson_generic
      (K := K) (B := B) ?_ hJnil
    intro a
    apply hmem a
    exact (ZpdPeirce.mem_C_iff he a).mpr ⟨zero_mul a, mul_zero a⟩
  let C := peirceCornerSubalgebra (K := K) e he
  let φ : C →ₗ[K] Unitization K B :=
    { toFun := fun x => (x.val : Unitization K B)
      map_add' := fun x y => Unitization.inr_add K x.val y.val
      map_smul' := fun c x =>
        Unitization.inr_smul (S := K) (R := K) (A := B) c x.val }
  have hφ_mul : ∀ x y : C, φ (x * y) = φ x * φ y := by
    intro x y
    exact Unitization.inr_mul K x.val y.val
  have hφ_inj : Function.Injective φ := by
    intro x y hxy
    apply Subtype.ext
    exact Unitization.inr_injective (R := K) (A := B) hxy
  have hφJ : ∀ x : C, φ x ∈ Ring.jacobson (Unitization K B) := by
    intro x
    apply hmem x.val
    exact x.property
  obtain ⟨m, hm⟩ := exists_powSubG_eq_bot_of_map_mem_nilpotent
    (K := K) (Ring.jacobson (Unitization K B)) hJnil φ hφ_mul hφ_inj hφJ
  refine ⟨e, hne, he, ?_⟩
  change ∃ m : ℕ, ZpdDim7Idem.powSubG (K := K) C m = ⊥
  exact ⟨m, hm⟩

/-- Power spans on the nonnilpotent-classification carrier agree with the
intrinsic `Alg7` powers. -/
lemma powSubG_nonnilCarrier_eq_apow (A : Alg7 K) : ∀ n : ℕ,
    ZpdDim7Idem.powSubG (K := K) (ZpdNonnil.AlgCarrier A) n = Zpd.Dim7.apow A n
  | 0 => rfl
  | n + 1 => by
      rw [show ZpdDim7Idem.powSubG (K := K) (ZpdNonnil.AlgCarrier A) (n + 1) =
        Zpd.Dim7.powStep A
          (ZpdDim7Idem.powSubG (K := K) (ZpdNonnil.AlgCarrier A) n) from rfl,
        powSubG_nonnilCarrier_eq_apow A n]
      rfl

/-- Specialization of the radical-lift theorem to the coordinate algebras used
by the seven-dimensional classification. -/
theorem exists_nonzero_idempotent_nilpotent_peirceCorner_alg7
    (A : Alg7 K) (hnon : IsNonNilpotentAlg A) :
    ∃ e : ZpdNonnil.AlgCarrier A, e ≠ 0 ∧ ∃ he : e * e = e,
      ∃ m : ℕ, ZpdDim7Idem.powSubG (K := K)
        (peirceCornerSubalgebra (K := K) e he) m = ⊥ := by
  apply exists_nonzero_idempotent_nilpotent_peirceCorner_generic
    (K := K) (B := ZpdNonnil.AlgCarrier A)
  rintro ⟨m, hm⟩
  apply hnon
  refine ⟨m, ?_⟩
  rw [← powSubG_nonnilCarrier_eq_apow A m]
  exact hm

/-- The radical-lift idempotent reduces the full nonnilpotent classification
to an r=6 implication that explicitly assumes nilpotence of the corner.  The
other three dimension branches are discharged by the canonical theorems. -/
theorem nonNilpotent_classification_of_nilpotentCorner_R6
    (hR6 : ∀ (A : Alg7 K) (e : ZpdNonnil.AlgCarrier A) (he : e * e = e),
      e ≠ 0 → InDecompClass A →
      Module.finrank K (ZpdPeirce.C (K := K) e) = 6 →
      IsNilpotentPeirceCorner (K := K) e he →
      IsIso A (R6 (K := K)))
    (A : Alg7 K) (hnon : IsNonNilpotentAlg A) (hA : InDecompClass A) :
    ∃! i : Fin 8, IsIso A (ZpdNonnilFinal.nonnilModel8 (K := K) i) := by
  obtain ⟨e, hne, he, m, hm⟩ :=
    exists_nonzero_idempotent_nilpotent_peirceCorner_alg7 A hnon
  have hc := ZpdNonnil.dimC_cases A e he hne hA
  have h5 := ZpdNonnil.finrank_C_ne_five A e he hne hA
  rcases hc with h2 | h3 | h4 | h5' | h6
  · exact ZpdNonnilFinal.existsUnique_nonnilModel8_of_finrank_C_two
      A e he hne hA h2
  · rcases ZpdNonnil.r3_classification A e he hne hA h3 with h | h | h | h
    · exact ZpdNonnilFinal.existsUnique_nonnilModel8_iso_of_iso (i := 1) h
    · exact ZpdNonnilFinal.existsUnique_nonnilModel8_iso_of_iso (i := 2) h
    · exact ZpdNonnilFinal.existsUnique_nonnilModel8_iso_of_iso (i := 3) h
    · exact ZpdNonnilFinal.existsUnique_nonnilModel8_iso_of_iso (i := 4) h
  · rcases ZpdNonnil.r4_isIso_trichotomy A e he hne hA h4 with h | h | h
    · exact ZpdNonnilFinal.existsUnique_nonnilModel8_iso_of_iso (i := 5) h
    · exact ZpdNonnilFinal.existsUnique_nonnilModel8_iso_of_iso (i := 6) h
    · exact ZpdNonnilFinal.existsUnique_nonnilModel8_iso_of_iso (i := 1) h
  · exact absurd h5' h5
  · apply ZpdNonnilFinal.existsUnique_nonnilModel8_iso_of_iso (i := 7)
    simpa only [ZpdNonnilFinal.nonnilModel8_seven] using
      hR6 A e he hne hA h6 ⟨m, hm⟩

/-- Left-associated powers of the complementary Peirce corner, viewed as
submodules of the ambient algebra.  Index `n` corresponds to `C^(n+1)`. -/
noncomputable def peirceCornerPow
    {B : Type*} [NonUnitalRing B] [Module K B]
    [IsScalarTower K B B] [SMulCommClass K B B]
    (e : B) : ℕ → Submodule K B
  | 0 => ZpdPeirce.C (K := K) e
  | n + 1 => ZpdPeirce.mulSpan (K := K) (peirceCornerPow e n)
      (ZpdPeirce.C (K := K) e)

/-- The subtype power spans map exactly to the ambient corner powers. -/
lemma map_powSubG_peirceCornerSubalgebra
    {B : Type*} [NonUnitalRing B] [Module K B]
    [IsScalarTower K B B] [SMulCommClass K B B]
    (e : B) (he : e * e = e) (n : ℕ) :
    (ZpdDim7Idem.powSubG (K := K) (peirceCornerSubalgebra (K := K) e he) n).map
      (peirceCornerSubalgebra (K := K) e he).toSubmodule.subtype =
        peirceCornerPow (K := K) e n := by
  induction n with
  | zero =>
      rw [ZpdDim7Idem.powSubG_zero, Submodule.map_top, Submodule.range_subtype,
        peirceCornerSubalgebra_toSubmodule]
      rfl
  | succ n ih =>
      change (Submodule.span K
        {z : peirceCornerSubalgebra (K := K) e he |
          ∃ x ∈ ZpdDim7Idem.powSubG (K := K)
            (peirceCornerSubalgebra (K := K) e he) n,
            ∃ y : peirceCornerSubalgebra (K := K) e he, z = x * y}).map
          (peirceCornerSubalgebra (K := K) e he).toSubmodule.subtype = _
      rw [Submodule.map_span]
      change Submodule.span K _ = ZpdPeirce.mulSpan (K := K) _ _
      rw [ZpdPeirce.mulSpan, ← ih]
      congr 1
      ext z
      constructor
      · rintro ⟨w, ⟨x, hx, y, rfl⟩, rfl⟩
        refine ⟨x.val, Submodule.mem_map_of_mem hx, y.val, y.property, rfl⟩
      · rintro ⟨u, hu, v, hv, rfl⟩
        rw [Submodule.mem_map] at hu
        obtain ⟨x, hx, rfl⟩ := hu
        let x' : peirceCornerSubalgebra (K := K) e he := ⟨x.val, x.property⟩
        let y : peirceCornerSubalgebra (K := K) e he := ⟨v, hv⟩
        have hx' : x' ∈ ZpdDim7Idem.powSubG (K := K)
            (peirceCornerSubalgebra (K := K) e he) n := hx
        exact ⟨x' * y, ⟨x', hx', y, rfl⟩, rfl⟩

/-- Nilpotence of the corner subtype gives vanishing of an ambient corner
power. -/
lemma exists_peirceCornerPow_eq_bot_of_isNilpotentPeirceCorner
    {B : Type*} [NonUnitalRing B] [Module K B]
    [IsScalarTower K B B] [SMulCommClass K B B]
    {e : B} {he : e * e = e}
    (h : IsNilpotentPeirceCorner (K := K) e he) :
    ∃ m : ℕ, peirceCornerPow (K := K) e m = ⊥ := by
  obtain ⟨m, hm⟩ := h
  refine ⟨m, ?_⟩
  rw [← map_powSubG_peirceCornerSubalgebra e he m, hm]
  simp only [Submodule.map_bot]

@[simp] lemma peirceCornerPow_one
    {B : Type*} [NonUnitalRing B] [Module K B]
    [IsScalarTower K B B] [SMulCommClass K B B]
    (e : B) : peirceCornerPow (K := K) e 1 = ZpdPeirce.C2 (K := K) e := rfl

@[simp] lemma peirceCornerPow_two
    {B : Type*} [NonUnitalRing B] [Module K B]
    [IsScalarTower K B B] [SMulCommClass K B B]
    (e : B) : peirceCornerPow (K := K) e 2 =
      ZpdPeirce.mulSpan (K := K) (ZpdPeirce.C2 (K := K) e)
        (ZpdPeirce.C (K := K) e) := rfl

/-- Vanishing of `peirceCornerPow e 2` is the usual assertion `C³ = 0`. -/
lemma triple_mul_eq_zero_of_peirceCornerPow_two_eq_bot
    {B : Type*} [NonUnitalRing B] [Module K B]
    [IsScalarTower K B B] [SMulCommClass K B B]
    {e x y z : B} (h : peirceCornerPow (K := K) e 2 = ⊥)
    (hx : x ∈ ZpdPeirce.C (K := K) e) (hy : y ∈ ZpdPeirce.C (K := K) e)
    (hz : z ∈ ZpdPeirce.C (K := K) e) : (x * y) * z = 0 := by
  have hmem : (x * y) * z ∈ peirceCornerPow (K := K) e 2 :=
    ZpdPeirce.mul_mem_mulSpan (ZpdPeirce.mul_mem_mulSpan hx hy) hz
  rw [h] at hmem
  exact (Submodule.mem_bot K).mp hmem

end ZpdDim7RadicalLift
