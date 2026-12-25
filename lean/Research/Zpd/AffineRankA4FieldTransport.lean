import Research.Zpd.AffineRankA4Main
import Research.Zpd.AffineRankA4Statements

/-!
# Assembly glue: field splitting and transport of `Statement_thm_a4_s0`

This file contains:

* `finrank_eq_of_ringEquiv`: semilinear additive equivalences over a ring
  isomorphism preserve `Module.finrank`;
* `matrix_rank_map_ringEquiv`: entrywise ring isomorphisms preserve matrix
  rank;
* `mem_paperK4_map_ringEquiv`: the `K_4` constraints are invariant under a
  ring isomorphism;
* `statement_thm_a4_s0_of_ringEquiv`: `Statement_thm_a4_s0` transports
  across a ring isomorphism;
* `field_third_or_zmod_two` and `statement_thm_a4_s0_fieldSplit`: a field
  either has an element different from `0` and `1`, or is isomorphic to
  `ZMod 2`.  Hence the `|K| ≥ 3` branch and the `ZMod 2` branch assemble
  into `Statement_thm_a4_s0` over every field.

No `sorry`, `admit`, new axioms, `unsafe`, `native_decide`, `decide`, `omega`,
`tauto` or `aesop` are used.
-/

open Matrix ZpdAffineRank
open scoped BigOperators Matrix

set_option linter.unusedVariables false

namespace ZpdAssembly

/-! ## Semilinear transport of finrank and rank -/

section RingEquivTransport

variable {K L : Type*} [Field K] [Field L]

/-- A semilinear additive equivalence over a ring isomorphism preserves
`Module.finrank` between finite-dimensional vector spaces. -/
lemma finrank_eq_of_ringEquiv (e : K ≃+* L)
    {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module L W]
    [Module.Finite K V] (f : V ≃+ W)
    (hf : ∀ (c : K) (v : V), f (c • v) = e c • f v) :
    Module.finrank K V = Module.finrank L W := by
  classical
  letI : Module K W := Module.compHom W (e : K →+* L)
  let fK : V ≃ₗ[K] W :=
    { toFun := f
      invFun := f.symm
      map_add' := fun x y => f.map_add x y
      map_smul' := fun c x => hf c x
      left_inv := fun x => f.left_inv x
      right_inv := fun x => f.right_inv x }
  let bV := Module.finBasis K V
  let bW := bV.map fK
  have hsmul : ∀ (c : K) (w : W), e c • w = c • w := by
    intro c w
    rfl
  let bL := bW.mapCoeffs e hsmul
  have h1 : Module.finrank L W = Fintype.card (Fin (Module.finrank K V)) := by
    rw [Module.finrank_eq_card_basis bL]
  have h2 : Module.finrank K V = Fintype.card (Fin (Module.finrank K V)) := by
    simp only [Fintype.card_fin]
  rw [h2, h1]

/-- Entrywise action of a ring equivalence on functions, as an additive equiv. -/
def vecMapEquiv (e : K ≃+* L) (α : Type*) : (α → K) ≃+ (α → L) where
  toFun v i := e (v i)
  invFun w i := e.symm (w i)
  left_inv v := by funext i; exact e.symm_apply_apply (v i)
  right_inv w := by funext i; exact e.apply_symm_apply (w i)
  map_add' v w := by funext i; exact e.map_add (v i) (w i)

lemma vecMapEquiv_smul (e : K ≃+* L) (α : Type*) (c : K) (v : α → K) :
    vecMapEquiv e α (c • v) = e c • vecMapEquiv e α v := by
  funext i
  exact e.map_mul c (v i)

/-- Entrywise action of a ring equivalence on matrices, as an additive equiv. -/
def matMapEquiv (e : K ≃+* L) (m n : Type*) :
    Matrix m n K ≃+ Matrix m n L where
  toFun M := M.map (e : K →+* L)
  invFun M := M.map (e.symm : L →+* K)
  left_inv M := by ext i j; exact e.symm_apply_apply (M i j)
  right_inv M := by ext i j; exact e.apply_symm_apply (M i j)
  map_add' M N := by ext i j; exact e.map_add (M i j) (N i j)

lemma matMapEquiv_smul (e : K ≃+* L) (m n : Type*) (c : K) (M : Matrix m n K) :
    matMapEquiv e m n (c • M) = e c • matMapEquiv e m n M := by
  ext i j
  exact e.map_mul c (M i j)

/-- Entrywise ring equivalence preserves the matrix rank. -/
lemma matrix_rank_map_ringEquiv (e : K ≃+* L)
    {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n K) :
    Matrix.rank (M.map (e : K →+* L)) = Matrix.rank M := by
  classical
  let fM : (m → K) ≃+ (m → L) := vecMapEquiv e m
  let fN : (n → K) ≃+ (n → L) := vecMapEquiv e n
  let rM : Submodule K (m → K) := LinearMap.range M.mulVecLin
  let rM' : Submodule L (m → L) :=
    LinearMap.range (M.map (e : K →+* L)).mulVecLin
  have hmul : ∀ v : n → K,
      fM (M.mulVecLin v) = (M.map (e : K →+* L)).mulVecLin (fN v) := by
    intro v
    funext i
    rw [Matrix.mulVecLin_apply, Matrix.mulVecLin_apply]
    exact RingHom.map_mulVec (e : K →+* L) M v i
  have hinv : ∀ u : n → L,
      fM (M.mulVecLin (fN.symm u)) =
        (M.map (e : K →+* L)).mulVecLin u := by
    intro u
    rw [hmul (fN.symm u), fN.apply_symm_apply]
  let fsub : rM ≃+ rM' :=
    { toFun := fun x => ⟨fM x.1, by
        rcases x.2 with ⟨v, hv⟩
        refine ⟨fN v, ?_⟩
        rw [← hmul v, hv]⟩
      invFun := fun y => ⟨fM.symm y.1, by
        rcases y.2 with ⟨u, hu⟩
        refine ⟨fN.symm u, ?_⟩
        apply fM.injective
        rw [hmul (fN.symm u), fN.apply_symm_apply, hu, fM.apply_symm_apply]⟩
      left_inv := fun x => by
        apply Subtype.ext
        exact fM.symm_apply_apply x.1
      right_inv := fun y => by
        apply Subtype.ext
        exact fM.apply_symm_apply y.1
      map_add' := fun x y => by
        apply Subtype.ext
        exact fM.map_add x.1 y.1 }
  have hfsub : ∀ (c : K) (x : rM), fsub (c • x) = e c • fsub x := by
    intro c x
    apply Subtype.ext
    exact vecMapEquiv_smul e m c x.1
  have hfin := finrank_eq_of_ringEquiv e fsub hfsub
  change Module.finrank K rM = Module.finrank L rM' at hfin
  rw [← Matrix.finrank_range_mulVecLin M,
    ← Matrix.finrank_range_mulVecLin (M.map (e : K →+* L))]
  exact hfin.symm

/-- View a semilinear additive equivalence as a semilinear linear map. -/
def semilinearOfAddEquiv (e : K ≃+* L)
    {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module L W]
    (f : V ≃+ W) (hf : ∀ (c : K) (v : V), f (c • v) = e c • f v) :
    V →ₛₗ[(e : K →+* L)] W where
  toFun := f
  map_add' := fun x y => f.map_add x y
  map_smul' := fun c v => hf c v

/-- A semilinear additive equivalence sends a submodule to a submodule with
the same dimension. -/
lemma finrank_map_eq_of_ringEquiv (e : K ≃+* L)
    {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module L W]
    [Module.Finite K V] (f : V ≃+ W)
    (hf : ∀ (c : K) (v : V), f (c • v) = e c • f v)
    (p : Submodule K V) :
    Module.finrank L (p.map (semilinearOfAddEquiv e f hf)) =
      Module.finrank K p := by
  classical
  let F := semilinearOfAddEquiv e f hf
  let fsub : p ≃+ p.map F :=
    { toFun := fun x => ⟨f x.1, Submodule.apply_coe_mem_map F x⟩
      invFun := fun y => ⟨f.symm y.1, by
        rcases y.2 with ⟨v, hv, hvf⟩
        have hvf' : f v = y.1 := hvf
        have hy : f.symm y.1 = v := by
          rw [← hvf', f.symm_apply_apply]
        rw [hy]
        exact hv⟩
      left_inv := fun x => by
        apply Subtype.ext
        exact f.symm_apply_apply x.1
      right_inv := fun y => by
        apply Subtype.ext
        exact f.apply_symm_apply y.1
      map_add' := fun x y => by
        apply Subtype.ext
        exact f.map_add x.1 y.1 }
  have hfsub : ∀ (c : K) (x : p), fsub (c • x) = e c • fsub x := by
    intro c x
    apply Subtype.ext
    exact hf c x.1
  exact (finrank_eq_of_ringEquiv e fsub hfsub).symm

end RingEquivTransport

/-! ## `K_4` constraint invariance -/

section PaperK4Transport

variable {K L : Type*} [Field K] [Field L]

/-- The `K_4` block is invariant under entrywise ring isomorphisms. -/
lemma mem_paperK4_map_ringEquiv (e : K ≃+* L)
    (M : Matrix (Fin 7) (Fin 3) K) :
    M ∈ ZpdPaperAudit.paperK4 (K := K) ↔
      M.map (e : K →+* L) ∈ ZpdPaperAudit.paperK4 (K := L) := by
  change M ∈ ZpdAffineRankA4.K4 (K := K) ↔
    M.map (e : K →+* L) ∈ ZpdAffineRankA4.K4 (K := L)
  rw [ZpdAffineRankA4.mem_K4_iff, ZpdAffineRankA4.mem_K4_iff]
  simp only [Matrix.map_apply]
  have hsum : (e : K →+* L) (M 4 0) + (e : K →+* L) (M 5 1) +
      (e : K →+* L) (M 6 2) =
      (e : K →+* L) (M 4 0 + M 5 1 + M 6 2) := by
    rw [← map_add, ← map_add]
  constructor
  · rintro ⟨h0, h1, h2, h3, h4⟩
    refine ⟨(RingEquiv.map_eq_zero_iff e).mpr h0,
      (RingEquiv.map_eq_zero_iff e).mpr h1,
      (RingEquiv.map_eq_zero_iff e).mpr h2,
      (RingEquiv.map_eq_zero_iff e).mpr h3, ?_⟩
    rw [hsum, h4, map_zero]
  · rintro ⟨h0, h1, h2, h3, h4⟩
    refine ⟨(RingEquiv.map_eq_zero_iff e).mp h0,
      (RingEquiv.map_eq_zero_iff e).mp h1,
      (RingEquiv.map_eq_zero_iff e).mp h2,
      (RingEquiv.map_eq_zero_iff e).mp h3, ?_⟩
    exact (RingEquiv.map_eq_zero_iff e).mp (hsum.symm.trans h4)

end PaperK4Transport

/-! ## Transport of `Statement_thm_a4_s0` across a ring isomorphism -/

section StatementTransport

variable {K L : Type*} [Field K] [Field L]

lemma finrank_paperK4_eq_sixteen (K : Type*) [Field K] :
    Module.finrank K (ZpdPaperAudit.paperK4 (K := K)) = 16 := by
  change Module.finrank K (ZpdAffineRankA4.K4 (K := K)) = 16
  exact ZpdAffineRankA4.finrank_K4 (K := K)

/-- `Statement_thm_a4_s0` transports across a ring isomorphism. -/
lemma statement_thm_a4_s0_of_ringEquiv (e : K ≃+* L)
    (h : ZpdPaperAudit.Statement_thm_a4_s0 (K := L)) :
    ZpdPaperAudit.Statement_thm_a4_s0 (K := K) := by
  classical
  intro T hTcont hcodim
  have hTne : (↑T : Set (Matrix (Fin 7) (Fin 3) K)).Nonempty := by
    by_contra hne
    have hbot : T = ⊥ := by
      by_contra hnebot
      exact hne ((AffineSubspace.nonempty_iff_ne_bot T).mpr hnebot)
    unfold ZpdPaperAudit.AffCodim at hcodim
    rw [hbot, AffineSubspace.direction_bot, finrank_bot, Nat.sub_zero] at hcodim
    rw [finrank_paperK4_eq_sixteen K] at hcodim
    exact (by norm_num : (16 : ℕ) ≠ 3) hcodim
  obtain ⟨p, hpT⟩ := hTne
  let φ : Matrix (Fin 7) (Fin 3) K ≃+ Matrix (Fin 7) (Fin 3) L :=
    matMapEquiv e (Fin 7) (Fin 3)
  have hφsmul : ∀ (c : K) (v : Matrix (Fin 7) (Fin 3) K),
      φ (c • v) = e c • φ v :=
    matMapEquiv_smul e (Fin 7) (Fin 3)
  let F : Matrix (Fin 7) (Fin 3) K →ₛₗ[(e : K →+* L)]
      Matrix (Fin 7) (Fin 3) L :=
    semilinearOfAddEquiv e φ hφsmul
  let D' : Submodule L (Matrix (Fin 7) (Fin 3) L) := T.direction.map F
  let p' : Matrix (Fin 7) (Fin 3) L := φ p
  let T' : AffineSubspace L (Matrix (Fin 7) (Fin 3) L) :=
    AffineSubspace.mk' p' D'
  have hmemT' : ∀ x : Matrix (Fin 7) (Fin 3) L, x ∈ T' ↔ φ.symm x ∈ T := by
    intro x
    change x -ᵥ p' ∈ D' ↔ φ.symm x ∈ T
    constructor
    · intro hx
      rw [show x -ᵥ p' = x - p' from vsub_eq_sub x p'] at hx
      rcases Submodule.mem_map.mp hx with ⟨d, hd, hd_eq⟩
      have hxφ : x = φ (d + p) := by
        have hdφ : φ d = x - φ p := hd_eq
        rw [φ.map_add, hdφ]
        exact (sub_add_cancel x (φ p)).symm
      rw [hxφ, φ.symm_apply_apply]
      have hv := AffineSubspace.vadd_mem_of_mem_direction hd hpT
      simpa only [vadd_eq_add] using hv
    · intro hyT
      have hd : φ.symm x - p ∈ T.direction := by
        have hv := AffineSubspace.vsub_mem_direction hyT hpT
        simpa only [vsub_eq_sub] using hv
      rw [show x -ᵥ p' = x - p' from vsub_eq_sub x p']
      refine Submodule.mem_map.mpr ⟨φ.symm x - p, hd, ?_⟩
      change φ (φ.symm x - p) = x - φ p
      rw [φ.map_sub, φ.apply_symm_apply]
  have hcont' : ZpdPaperAudit.AffContained T'
      (ZpdPaperAudit.paperK4 (K := L)) := by
    intro x hxT'
    have hψT : φ.symm x ∈ T := (hmemT' x).mp hxT'
    have hmemK : φ.symm x ∈ ZpdPaperAudit.paperK4 (K := K) :=
      hTcont _ hψT
    have hmapped := (mem_paperK4_map_ringEquiv e (φ.symm x)).mp hmemK
    have hxeq : x = (φ.symm x).map (e : K →+* L) := by
      change x = φ (φ.symm x)
      exact (φ.apply_symm_apply x).symm
    rw [hxeq]
    exact hmapped
  have hcodim' : ZpdPaperAudit.AffCodim
      (ZpdPaperAudit.paperK4 (K := L)) T' = 3 := by
    unfold ZpdPaperAudit.AffCodim
    rw [AffineSubspace.direction_mk']
    have hD' : Module.finrank L D' = Module.finrank K T.direction := by
      exact finrank_map_eq_of_ringEquiv e φ hφsmul T.direction
    rw [finrank_paperK4_eq_sixteen L, hD']
    unfold ZpdPaperAudit.AffCodim at hcodim
    rw [finrank_paperK4_eq_sixteen K] at hcodim
    exact hcodim
  obtain ⟨A', hA'T', hrank'⟩ := h T' hcont' hcodim'
  refine ⟨φ.symm A', (hmemT' A').mp hA'T', ?_⟩
  have hrank := matrix_rank_map_ringEquiv e.symm A'
  have hA : φ.symm A' = A'.map (e.symm : L →+* K) := rfl
  rw [hA, hrank]
  exact hrank'

end StatementTransport

/-! ## Field splitting -/

/-- A field either has an element different from `0` and `1`, or is
isomorphic to `ZMod 2`. -/
lemma field_third_or_zmod_two (K : Type*) [Field K] :
    (∃ c : K, c ≠ 0 ∧ c ≠ 1) ∨ Nonempty (ZMod 2 ≃+* K) := by
  classical
  by_cases h : ∃ c : K, c ≠ 0 ∧ c ≠ 1
  · exact Or.inl h
  · refine Or.inr ⟨?_⟩
    have h01 : ∀ x : K, x = 0 ∨ x = 1 := by
      intro x
      by_cases hx0 : x = 0
      · exact Or.inl hx0
      · by_cases hx1 : x = 1
        · exact Or.inr hx1
        · exact (h ⟨x, hx0, hx1⟩).elim
    let f : Fin 2 → K := ![0, 1]
    let g : K → Fin 2 := fun x => if x = 0 then 0 else 1
    have hfg : Function.LeftInverse g f := by
      intro i
      fin_cases i
      · change (if f (0 : Fin 2) = 0 then (0 : Fin 2) else 1) = 0
        have hf0 : f (0 : Fin 2) = (0 : K) := rfl
        rw [hf0, if_pos rfl]
      · change (if f (1 : Fin 2) = 0 then (0 : Fin 2) else 1) = 1
        have hf1 : f (1 : Fin 2) = (1 : K) := rfl
        rw [hf1, if_neg one_ne_zero]
    have hgf : Function.RightInverse g f := by
      intro x
      rcases h01 x with hx | hx
      · rw [hx]
        have hg0 : g (0 : K) = (0 : Fin 2) := by
          unfold g
          rw [if_pos rfl]
        rw [hg0]
        rfl
      · rw [hx]
        have hg1 : g (1 : K) = (1 : Fin 2) := by
          unfold g
          rw [if_neg one_ne_zero]
        rw [hg1]
        rfl
    let e2 : Fin 2 ≃ K :=
      { toFun := f
        invFun := g
        left_inv := hfg
        right_inv := hgf }
    haveI : Fintype K := Fintype.ofEquiv (Fin 2) e2
    have hcard : Fintype.card K = 2 := by
      rw [← Fintype.card_congr e2]
      simp only [Fintype.card_fin]
    haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    haveI : CharP K 2 := charP_of_card_eq_prime (R := K) hcard
    exact ZMod.ringEquiv K hcard

universe u

/-- Assembly of `Statement_thm_a4_s0` over every field from a proof in the
`∃ c ≠ 0, 1` branch and a proof over `ZMod 2`. -/
theorem statement_thm_a4_s0_fieldSplit
    (h3 : ∀ (K : Type u) [Field K], (∃ c : K, c ≠ 0 ∧ c ≠ 1) →
      ZpdPaperAudit.Statement_thm_a4_s0 (K := K))
    (h2 : ZpdPaperAudit.Statement_thm_a4_s0 (K := ZMod 2)) :
    ∀ (K : Type u) [Field K], ZpdPaperAudit.Statement_thm_a4_s0 (K := K) := by
  intro K _
  rcases field_third_or_zmod_two K with h | hne
  · exact h3 K h
  · obtain ⟨e⟩ := hne
    exact statement_thm_a4_s0_of_ringEquiv e.symm h2

/-! ## Packaging and capstone wiring -/

section Capstone

variable {K : Type u} [Field K]

/-- Package the `K_3` and `K_4` pair dichotomies into the paper statement. -/
theorem statement_pair_dichotomy_of
    (hK4 : ZpdPaperAudit.PairDichotomy 3 (ZpdPaperAudit.paperK4 (K := K)))
    (hK3 : ZpdPaperAudit.PairDichotomy 4 (ZpdPaperAudit.paperK3 (K := K))) :
    ZpdPaperAudit.Statement_pair_dichotomy (K := K) :=
  ⟨hK3, hK4⟩

/-- Package the two upper-41 codimension-two statements. -/
theorem statement_lem_upper_41_of
    (hVK3 : ZpdPaperAudit.NoCodim2Avoiding (ZpdPaperAudit.paperVK3 (K := K)))
    (hVK4 : ZpdPaperAudit.NoCodim2Avoiding (ZpdPaperAudit.paperVK4 (K := K))) :
    ZpdPaperAudit.Statement_lem_upper_41 (K := K) :=
  ⟨hVK3, hVK4⟩

/-- The main paper conclusions from the remaining target statements. -/
theorem paper_main_from_targets
    (hpair : ZpdPaperAudit.Statement_pair_dichotomy (K := K))
    (hs0 : ZpdPaperAudit.Statement_thm_a4_s0 (K := K))
    (hup : ZpdPaperAudit.Statement_lem_upper_41 (K := K))
    (hpair2 : ZpdPaperAudit.Statement_pair_dichotomy (K := ZMod 2))
    (ha3f2 : ZpdPaperAudit.A3F2S0) :
    ZpdPaperAudit.Statement_thm_main_a4 (K := K) ∧
      ZpdPaperAudit.Statement_thm_main_a3_F2 ∧
      ZpdPaperAudit.Statement_thm_no_s1 (K := K) ∧
      ZpdPaperAudit.Statement_cor_upper_41 (K := K) := by
  have hno_s1 : ZpdPaperAudit.Statement_thm_no_s1 (K := K) :=
    ZpdPaperAudit.paper_thm_no_s1_of_pair_dichotomy hpair
  have hcor : ZpdPaperAudit.Statement_cor_upper_41 (K := K) :=
    ZpdPaperAudit.paper_cor_upper_41_of_lem_upper_41 hup
  have hmain : ZpdPaperAudit.Statement_thm_main_a4 (K := K) :=
    ZpdPaperAudit.paper_thm_main_a4_of hno_s1 hs0 hcor
  have hf2 : ZpdPaperAudit.Statement_thm_main_a3_F2 :=
    ZpdPaperAudit.paper_thm_main_a3_F2_of
      (ZpdPaperAudit.paper_thm_no_s1_of_pair_dichotomy hpair2) ha3f2
  exact ⟨hmain, hf2, hno_s1, hcor⟩

/-- `Statement_thm_main_a4` over every field of a fixed universe from the
three component statements over that universe. -/
theorem paper_thm_main_a4_all_fields_of
    (hpair : ∀ (K : Type u) [Field K],
      ZpdPaperAudit.Statement_pair_dichotomy (K := K))
    (hs0 : ∀ (K : Type u) [Field K],
      ZpdPaperAudit.Statement_thm_a4_s0 (K := K))
    (hup : ∀ (K : Type u) [Field K],
      ZpdPaperAudit.Statement_lem_upper_41 (K := K)) :
    ∀ (K : Type u) [Field K], ZpdPaperAudit.Statement_thm_main_a4 (K := K) := by
  intro K _
  have hno1 := ZpdPaperAudit.paper_thm_no_s1_of_pair_dichotomy (hpair K)
  have hcor := ZpdPaperAudit.paper_cor_upper_41_of_lem_upper_41 (hup K)
  exact ZpdPaperAudit.paper_thm_main_a4_of hno1 (hs0 K) hcor

end Capstone

end ZpdAssembly
