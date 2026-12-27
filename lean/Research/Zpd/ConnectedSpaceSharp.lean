import Research.Zpd.ConnectedSpace

/-!
# Sharp connected-space theorem for unital zpd matrix algebras

This module formalizes the sharp boundary theorem `thm:cs-boundary` of
`papers/zpd-connected-space.tex`.

Let `F` be `ℝ` or `ℂ` (parametrized by `[RCLike F]`) and let `X` be a
topological space.  We reuse `Research.Zpd.ConnectedSpace` for the definitions
`R = C_c(X,F)`, `D = M₂(R)` and `A = Unitization F D`, and for the zpd,
cutoff, common-multiplier, bump-function and infinite-dimensionality lemmas.

The new sharp results are:

* `NoNonemptyCompactClopen X` expresses that `X` has no nonempty compact clopen
  subset;
* `R_idempotent_trivial_iff_noCompactClopen`: `R` has no nonzero idempotent
  iff `X` has no nonempty compact clopen subset;
* `A_idempotent_trivial_iff_R_idempotent_trivial` and
  `A_idempotent_trivial_iff_noCompactClopen`: without connectedness or
  noncompactness, the only idempotents of `A` are `0,1` iff `R` has no nonzero
  idempotent iff (for all topological spaces; in particular Hausdorff spaces)
  `X` has no nonempty compact clopen subset;
* `matrix_eq_zero_of_idem_of_noCompactClopen`: the rank/trace argument at
  infinity for idempotents of `D = M₂(R)`, replacing connectedness by the
  compact-clopen hypothesis;
* `sharp_main_theorem` (Theorem B): if `X` is nonempty, locally compact and
  Hausdorff and has no nonempty compact clopen subset, then `A` is
  infinite-dimensional, has only idempotents `0,1`, and is zero product
  determined;
* `main_theorem_of_sharp`: Theorem A follows from Theorem B;
* `realSumReal_no_compact_clopen`, `realSumReal_not_connected` and
  `realSumReal_main_theorem`: `X = ℝ ⊔ ℝ` is a disconnected example.

The zpd part is inherited from `ConnectedSpace.lean` (`A_isZPD`), whose proof
uses the corrected cutoff construction: for compact `K` there are a relatively
compact open `U ⊇ K` and continuous `f` with `f = 0` on `K`, `f = 1` outside
`U`, and only `f - 1` compactly supported (`exists_one_at_infinity_zero_on_compact`).
In particular `f` itself need not be compactly supported.  No new cutoff
construction is needed here.
-/

open scoped CompactlySupported Matrix
open Set Filter Topology
open Research.Zpd

namespace Zpd.ConnectedSpaceSharp

open Zpd.ConnectedSpace

/-- The sharp topological hypothesis: `X` has no nonempty compact clopen
subset.  This is the exact obstruction to nontrivial idempotents in `C_c(X,F)`
and in `(M₂(C_c(X,F)))^#`. -/
def NoNonemptyCompactClopen (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ S : Set X, IsClopen S → S.Nonempty → ¬ IsCompact S

variable {X F : Type*} [TopologicalSpace X] [RCLike F]

/-! ## Compact clopen subsets and idempotents of `R = C_c(X,F)` -/

/-- A nonzero idempotent of `R = C_c(X,F)` yields a nonempty compact clopen
subset of `X`.  Pointwise an idempotent takes values `0` and `1`; its support
is closed (indeed its `1`-locus is closed and its complement is the `0`-locus)
and is contained in its compact topological support. -/
theorem exists_compact_clopen_of_idempotent
    {g : R X F} (hg : g * g = g) (hgne : g ≠ 0) :
    ∃ S : Set X, IsClopen S ∧ S.Nonempty ∧ IsCompact S := by
  -- Pointwise idempotence forces `g x ∈ {0,1}` for every `x`.
  have hpoint : ∀ x : X, g x = 0 ∨ g x = 1 := by
    intro x
    have hx : g x * g x = g x := by
      have h := congrArg (fun h : R X F => h x) hg
      change g x * g x = g x at h
      exact h
    have hm : g x * (g x - 1) = 0 := by
      rw [mul_sub, mul_one, hx, sub_self]
    rcases mul_eq_zero.mp hm with h | h
    · exact Or.inl h
    · exact Or.inr (sub_eq_zero.mp h)
  -- The `1`-locus is also the support of `g`.
  let S : Set X := {x : X | g x = 1}
  have hSsupp : S = Function.support (g : X → F) := by
    ext x
    constructor
    · intro hx
      exact Function.mem_support.mpr (by rw [show g x = 1 from hx]; exact one_ne_zero)
    · intro hx
      rcases hpoint x with h0 | h1
      · exact absurd h0 hx
      · exact h1
  -- `S` is clopen: the preimages of the closed singletons `{1}` and `{0}`.
  have hSclopen : IsClopen S := by
    constructor
    · exact isClosed_singleton.preimage (map_continuous g)
    · have hcomp : Sᶜ = ((fun x : X => g x) ⁻¹' ({0} : Set F)) := by
        ext x
        constructor
        · intro hx
          rcases hpoint x with h0 | h1
          · exact h0
          · exact absurd h1 hx
        · intro h0 h1
          have h00 : g x = 0 := h0
          have h01 : g x = 1 := h1
          rw [h01] at h00
          exact one_ne_zero h00
      have hclosed : IsClosed Sᶜ := by
        rw [hcomp]
        exact isClosed_singleton.preimage (map_continuous g)
      simpa only [compl_compl] using hclosed.isOpen_compl
  -- `S` is compact because it is closed and equals the compact support of `g`.
  have hScomp : IsCompact S := by
    have hclosureS : tsupport (g : X → F) = S := by
      rw [tsupport, ← hSsupp, hSclopen.isClosed.closure_eq]
    rw [← hclosureS]
    exact g.hasCompactSupport
  -- `g ≠ 0` means the `1`-locus is nonempty.
  have hSne : S.Nonempty := by
    by_contra hne
    apply hgne
    apply CompactlySupportedContinuousMap.ext
    intro x
    rcases hpoint x with h0 | h1
    · exact h0
    · exact absurd ⟨x, h1⟩ hne
  exact ⟨S, hSclopen, hSne, hScomp⟩

/-- A nonempty compact clopen subset of `X` yields a nonzero idempotent of
`R = C_c(X,F)`: the indicator function of the subset.  Its continuity is the
continuity of the indicator of a clopen set, and compactness of the subset
gives compact support. -/
theorem exists_nonzero_idempotent_of_compact_clopen
    {S : Set X} (hScl : IsClopen S) (hSne : S.Nonempty) (hSc : IsCompact S) :
    ∃ g : R X F, g * g = g ∧ g ≠ 0 := by
  -- The indicator of the clopen set `S` is continuous.
  let f : X → F := Set.indicator S (fun _ : X => (1 : F))
  have hfcont : Continuous f := hScl.continuous_indicator continuous_const
  -- Its support is contained in `S`; since `S` is closed and compact, the
  -- topological support (the closure of the support) is compact as well.
  have hsupport_subset : Function.support f ⊆ S := by
    intro x hx
    by_contra hxS
    have hzero : f x = 0 := Set.indicator_of_notMem hxS _
    exact hx hzero
  have hclosure : closure (Function.support f) ⊆ S :=
    closure_minimal hsupport_subset hScl.isClosed
  have hfsupp : HasCompactSupport f := by
    change IsCompact (tsupport f)
    rw [tsupport]
    exact hSc.of_isClosed_subset isClosed_closure hclosure
  let fc : C(X, F) := ⟨f, hfcont⟩
  let g : R X F := ⟨fc, hfsupp⟩
  -- The indicator is pointwise `0` or `1`, hence idempotent.
  have hgidem : g * g = g := by
    apply CompactlySupportedContinuousMap.ext
    intro x
    rw [CompactlySupportedContinuousMap.mul_apply]
    change f x * f x = f x
    by_cases hx : x ∈ S
    · rw [show f x = 1 from Set.indicator_of_mem hx _]
      exact one_mul 1
    · rw [show f x = 0 from Set.indicator_of_notMem hx _]
      exact zero_mul 0
  -- Evaluating at a point of `S` gives `1 ≠ 0`.
  have hgne : g ≠ 0 := by
    obtain ⟨x0, hx0⟩ := hSne
    intro hzero
    have hvalg : g x0 = 0 := by
      rw [hzero]
      exact CompactlySupportedContinuousMap.zero_apply (α := X) (β := F) (x := x0)
    change f x0 = 0 at hvalg
    have hgx0 : f x0 = 1 := Set.indicator_of_mem hx0 _
    rw [hgx0] at hvalg
    exact one_ne_zero hvalg
  exact ⟨g, hgidem, hgne⟩

/-- `R = C_c(X,F)` has no nonzero idempotent iff `X` has no nonempty compact
clopen subset.  No separation or local compactness hypothesis is needed. -/
theorem R_idempotent_trivial_iff_noCompactClopen :
    (∀ g : R X F, g * g = g → g = 0) ↔ NoNonemptyCompactClopen X := by
  constructor
  · intro hR S hScl hSne hSc
    obtain ⟨g, hgidem, hgne⟩ :=
      exists_nonzero_idempotent_of_compact_clopen (X := X) (F := F) hScl hSne hSc
    exact hgne (hR g hgidem)
  · intro hX g hg
    by_contra hgne
    obtain ⟨S, hScl, hSne, hSc⟩ :=
      exists_compact_clopen_of_idempotent hg hgne
    exact (hX S hScl hSne) hSc

/-! ## The trace/rank argument at infinity for idempotents of `D = M₂(R)`

The connected-space module `ConnectedSpace.lean` used connectedness of `X` to make
the continuous trace function constant.
Without connectedness, its nonvanishing locus is a clopen subset of `X` that
is contained in the compact union of entry supports; the sharp hypothesis says
this clopen subset is empty. -/

/-- If `X` has no nonempty compact clopen subset, then `D = M₂(C_c(X,F))` has
no nonzero idempotent.  At every point the evaluated idempotent matrix has trace
in `{0,1,2}`; the locus where the trace is nonzero is clopen and, since entries
have compact support, it is compact.  Therefore it is empty, the trace vanishes
everywhere (including at infinity), and a characteristic-zero `2 × 2`
idempotent matrix with trace zero is zero. -/
theorem matrix_eq_zero_of_idem_of_noCompactClopen
    (hX : NoNonemptyCompactClopen X) {a : D X F} (ha : a * a = a) : a = 0 := by
  -- The continuous trace function of the pointwise evaluated idempotent matrix.
  let τ : X → F := fun x => Zpd.InfiniteUnital.tr2 (evalD x a)
  have hcont : Continuous τ := continuous_tr2_eval a
  -- The trace takes values only in `{0,1,2}`.
  -- The nonvanishing locus `S` is closed because it is the union of the
  -- preimages of the closed singletons `{1}` and `{2}`.
  let S : Set X := {x : X | τ x ≠ 0}
  have hSclosed : IsClosed S := by
    have h1 : IsClosed {x : X | τ x = 1} := isClosed_singleton.preimage hcont
    have h2 : IsClosed {x : X | τ x = 2} := isClosed_singleton.preimage hcont
    have hun : IsClosed ({x : X | τ x = 1} ∪ {x : X | τ x = 2}) := h1.union h2
    convert hun using 1
    ext x
    constructor
    · intro hx
      rcases tr2_eval_mem ha x with h0 | h1' | h2'
      · exact absurd h0 hx
      · exact Or.inl h1'
      · exact Or.inr h2'
    · intro hx h0
      rcases hx with h1' | h2'
      · rw [h1'] at h0
        exact one_ne_zero h0
      · rw [h2'] at h0
        exact two_ne_zero h0
  -- The vanishing locus is the preimage of `{0}`, so `S` is also open.
  have hSopen : IsOpen S := by
    have hcompClosed : IsClosed Sᶜ := by
      have h0 : Sᶜ = {x : X | τ x = 0} := by
        ext x
        constructor
        · intro hx
          by_contra hne
          exact hx hne
        · intro h0 hne
          exact hne h0
      rw [h0]
      exact isClosed_singleton.preimage hcont
    simpa only [compl_compl] using hcompClosed.isOpen_compl
  have hSclopen : IsClopen S := ⟨hSclosed, hSopen⟩
  -- Outside the compact union of entry supports, `a` evaluates to zero, hence
  -- the trace vanishes there.  Thus `S` is contained in that compact set.
  let K : Set X := ⋃ p : Fin 2 × Fin 2, tsupport (a p.1 p.2 : X → F)
  have hK : IsCompact K :=
    isCompact_iUnion (fun p => (a p.1 p.2).hasCompactSupport)
  have hSK : S ⊆ K := by
    intro x hx
    by_contra hxK
    have heval0 : evalD x a = 0 := by
      apply Matrix.ext
      intro i j
      rw [Matrix.zero_apply, evalD_apply]
      by_contra hval
      have hmem : x ∈ tsupport (a i j : X → F) :=
        subset_tsupport (a i j : X → F) (Function.mem_support.mpr hval)
      exact hxK (Set.mem_iUnion.mpr ⟨(i, j), hmem⟩)
    have htr0 : τ x = 0 := by
      change Zpd.InfiniteUnital.tr2 (evalD x a) = 0
      rw [heval0]
      change (0 : Matrix (Fin 2) (Fin 2) F) 0 0 +
        (0 : Matrix (Fin 2) (Fin 2) F) 1 1 = 0
      rw [Matrix.zero_apply, Matrix.zero_apply, add_zero]
    exact hx htr0
  have hScomp : IsCompact S := hK.of_isClosed_subset hSclosed hSK
  -- The sharp hypothesis forces `S` to be empty, so the trace is identically 0.
  have hSempty : S = ∅ := by
    by_contra hne
    have hSne : S.Nonempty := Set.ne_empty_iff_nonempty.mp hne
    exact (hX S hSclopen hSne) hScomp
  have htr : ∀ x : X, τ x = 0 := by
    intro x
    have hxnot : x ∉ S := by
      rw [hSempty]
      exact Set.notMem_empty x
    by_contra hne
    exact hxnot hne
  -- At each point, the evaluated idempotent matrix has trace 0 and therefore is 0.
  have heval : ∀ x : X, evalD x a = 0 := by
    intro x
    have hidem : evalD x a * evalD x a = evalD x a := evalD_idem ha x
    have htrx : Zpd.InfiniteUnital.tr2 (evalD x a) = 0 := htr x
    exact Zpd.InfiniteUnital.eq_zero_of_idem_of_tr2_eq_zero (K := F) hidem htrx
  apply Matrix.ext
  intro i j
  apply CompactlySupportedContinuousMap.ext
  intro x
  have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) F => M i j) (heval x)
  change (a i j : X → F) x = 0
  simpa only [evalD_apply, Matrix.zero_apply] using h

/-- The unitization `A = Unitization F M₂(C_c(X,F))` has only idempotents `0`
and `1` when `X` has no nonempty compact clopen subset.  The algebraic reduction
to the matrix case is the same as in `ConnectedSpace.lean`, with the connectedness
hypothesis
replaced by `matrix_eq_zero_of_idem_of_noCompactClopen`. -/
theorem unitization_idempotent_eq_zero_or_one_of_noCompactClopen
    (hX : NoNonemptyCompactClopen X) {e : A X F} (he : e * e = e) :
    e = 0 ∨ e = 1 := by
  -- The scalar part of an idempotent satisfies `λ² = λ`, so `λ ∈ {0,1}`.
  have hfst : e.fst * e.fst = e.fst := by
    have h := congrArg (fun x : A X F => x.fst) he
    simpa only [Unitization.fst_mul] using h
  have hlam : e.fst = 0 ∨ e.fst = 1 := by
    have hm : e.fst * (e.fst - 1) = 0 := by
      rw [mul_sub, mul_one, hfst, sub_self]
    rcases mul_eq_zero.mp hm with h | h
    · exact Or.inl h
    · exact Or.inr (sub_eq_zero.mp h)
  rcases hlam with h0 | h1
  · -- Scalar part 0: `e` is a matrix idempotent in `D`, hence zero.
    left
    have he_eq : (e.snd : A X F) = e := by
      have h := Unitization.inl_fst_add_inr_snd_eq (R := F) e
      rw [h0, Unitization.inl_zero, zero_add] at h
      exact h
    have hidemA : ((e.snd * e.snd : D X F) : A X F) = (e.snd : A X F) := by
      rw [Unitization.inr_mul F e.snd e.snd]
      calc
        (e.snd : A X F) * (e.snd : A X F) = e * e := by rw [he_eq]
        _ = e := he
        _ = (e.snd : A X F) := he_eq.symm
    have hidem : e.snd * e.snd = e.snd := by
      apply Unitization.inr_injective (R := F)
      exact hidemA
    have hsnd0 : e.snd = 0 :=
      matrix_eq_zero_of_idem_of_noCompactClopen (X := X) (F := F) hX hidem
    exact Unitization.ext (by rw [h0, Unitization.fst_zero])
      (by rw [hsnd0, Unitization.snd_zero])
  · -- Scalar part 1: `e = 1 + a` with `a + a² = 0`, so `-a` is a matrix
    -- idempotent, hence `-a = 0` and `e = 1`.
    right
    have he_eq : (1 : A X F) + (e.snd : A X F) = e := by
      have h := Unitization.inl_fst_add_inr_snd_eq (R := F) e
      rw [h1, Unitization.inl_one] at h
      exact h
    have hprod : (1 : A X F) + (e.snd : A X F) + (e.snd : A X F) +
        ((e.snd * e.snd : D X F) : A X F) = e := by
      have hmul : (1 : A X F) + (e.snd : A X F) + (e.snd : A X F) +
          ((e.snd * e.snd : D X F) : A X F) =
          (1 + (e.snd : A X F)) * (1 + (e.snd : A X F)) := by
        rw [mul_add, mul_one, add_mul, one_mul, ← Unitization.inr_mul F e.snd e.snd]
        abel
      rw [hmul, he_eq, he]
    have hsumA : (e.snd : A X F) + ((e.snd * e.snd : D X F) : A X F) = 0 := by
      have hnorm : (1 : A X F) + ((e.snd : A X F) +
          ((e.snd : A X F) + ((e.snd * e.snd : D X F) : A X F))) =
          (1 : A X F) + (e.snd : A X F) := by
        calc
          (1 : A X F) + ((e.snd : A X F) +
              ((e.snd : A X F) + ((e.snd * e.snd : D X F) : A X F))) =
              (1 : A X F) + (e.snd : A X F) + (e.snd : A X F) +
                ((e.snd * e.snd : D X F) : A X F) := by abel
          _ = e := hprod
          _ = (1 : A X F) + (e.snd : A X F) := he_eq.symm
      have hc1 : (e.snd : A X F) +
          ((e.snd : A X F) + ((e.snd * e.snd : D X F) : A X F)) =
          (e.snd : A X F) := add_left_cancel hnorm
      exact add_left_cancel (a := (e.snd : A X F))
        (show (e.snd : A X F) + ((e.snd : A X F) +
            ((e.snd * e.snd : D X F) : A X F)) =
            (e.snd : A X F) + 0 by rw [add_zero]; exact hc1)
    have hrel : e.snd + e.snd * e.snd = 0 := by
      apply Unitization.inr_injective (R := F)
      rw [Unitization.inr_add F, Unitization.inr_zero F]
      exact hsumA
    have hneg : (-e.snd) * (-e.snd) = -e.snd := by
      have hsq : e.snd * e.snd = -e.snd :=
        eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact hrel)
      have hnegm : (-e.snd) * e.snd = -(e.snd * e.snd) := by
        apply eq_neg_of_add_eq_zero_left
        rw [← add_mul, neg_add_cancel, zero_mul]
      have hnegmul : (-e.snd) * (-e.snd) = e.snd * e.snd := by
        calc
          (-e.snd) * (-e.snd) = -((-e.snd) * e.snd) := by
            apply eq_neg_of_add_eq_zero_left
            rw [← mul_add, neg_add_cancel, mul_zero]
          _ = - (-(e.snd * e.snd)) := by rw [hnegm]
          _ = e.snd * e.snd := neg_neg _
      exact hnegmul.trans hsq
    have hsnd0 : e.snd = 0 := by
      have hneg0 : -e.snd = 0 :=
        matrix_eq_zero_of_idem_of_noCompactClopen (X := X) (F := F) hX hneg
      exact neg_eq_zero.mp hneg0
    exact Unitization.ext (by rw [h1, Unitization.fst_one])
      (by rw [hsnd0, Unitization.snd_one])

/-! ## The exact idempotent criterion for `A` -/

/-- Multiplying scalar diagonal matrices multiplies the scalar entries. -/
lemma scalarMat_mul_scalarMat (χ η : R X F) :
    scalarMat (X := X) (F := F) χ * scalarMat (X := X) (F := F) η =
      scalarMat (X := X) (F := F) (χ * η) := by
  change Matrix.diagonal (fun _ : Fin 2 => χ) *
      Matrix.diagonal (fun _ : Fin 2 => η) =
    Matrix.diagonal (fun _ : Fin 2 => χ * η)
  rw [Matrix.diagonal_mul_diagonal]

/-- Without connectedness or noncompactness, the unitization `A` has only
idempotents `0` and `1` iff `R = C_c(X,F)` has no nonzero idempotent.
For the backward direction we use the compact-clopen characterization of
idempotents of `R` and the trace-at-infinity theorem for matrices. -/
theorem A_idempotent_trivial_iff_R_idempotent_trivial :
    (∀ e : A X F, e * e = e → e = 0 ∨ e = 1) ↔
      (∀ g : R X F, g * g = g → g = 0) := by
  constructor
  · -- A nonzero idempotent `g ∈ R` gives the nonzero idempotent
    -- `g I₂ ∈ D ⊆ A`, which is neither `0` nor `1`.
    intro hA g hg
    by_contra hgne
    have hss : scalarMat (X := X) (F := F) g *
        scalarMat (X := X) (F := F) g = scalarMat (X := X) (F := F) g := by
      rw [scalarMat_mul_scalarMat, hg]
    let e : A X F := ((scalarMat (X := X) (F := F) g : D X F) : A X F)
    have heidem : e * e = e := by
      change ((scalarMat (X := X) (F := F) g : D X F) : A X F) *
          ((scalarMat (X := X) (F := F) g : D X F) : A X F) =
        ((scalarMat (X := X) (F := F) g : D X F) : A X F)
      rw [← Unitization.inr_mul F (scalarMat (X := X) (F := F) g)
        (scalarMat (X := X) (F := F) g)]
      exact congrArg (fun a : D X F => (a : A X F)) hss
    have hne0 : e ≠ 0 := by
      intro h0
      apply hgne
      have hsnd : scalarMat (X := X) (F := F) g = 0 := by
        apply Unitization.inr_injective (R := F)
        rw [Unitization.inr_zero F]
        exact h0
      have hentry := congrArg (fun M : D X F => M 0 0) hsnd
      rw [scalarMat_entry00, Matrix.zero_apply] at hentry
      exact hentry
    have hne1 : e ≠ 1 := by
      intro h1
      have hfst := congrArg (fun x : A X F => x.fst) h1
      have h01 : (0 : F) = 1 := by
        simpa only [e, Unitization.fst_inr, Unitization.fst_one] using hfst
      exact one_ne_zero h01.symm
    rcases hA e heidem with h0 | h1
    · exact hne0 h0
    · exact hne1 h1
  · intro hR e he
    have hX : NoNonemptyCompactClopen X :=
      (R_idempotent_trivial_iff_noCompactClopen (X := X) (F := F)).mp hR
    exact unitization_idempotent_eq_zero_or_one_of_noCompactClopen
      (X := X) (F := F) hX he

/-- Combined exact idempotent criterion: `Idem(A) = {0,1}` iff `X` has no
nonempty compact clopen subset.  This holds for every topological space; in
particular it holds for every Hausdorff space, with no connectedness or
noncompactness assumption. -/
theorem A_idempotent_trivial_iff_noCompactClopen :
    (∀ e : A X F, e * e = e → e = 0 ∨ e = 1) ↔
      NoNonemptyCompactClopen X := by
  rw [A_idempotent_trivial_iff_R_idempotent_trivial,
    R_idempotent_trivial_iff_noCompactClopen]

/-- The Hausdorff specialization of the combined exact idempotent criterion,
matching the statement in the brief: for a Hausdorff space `X`, `Idem(A) =
{0,1}` iff `X` has no nonempty compact clopen subset. -/
theorem A_idempotent_trivial_iff_noCompactClopen_hausdorff [T2Space X] :
    (∀ e : A X F, e * e = e → e = 0 ∨ e = 1) ↔
      NoNonemptyCompactClopen X :=
  A_idempotent_trivial_iff_noCompactClopen (X := X) (F := F)

/-! ## Infinite-dimensionality and Theorem B -/

/-- A nonempty space with no nonempty compact clopen subset is infinite.  Indeed,
if it were finite, the whole space would be compact (finite sets are compact),
nonempty and clopen. -/
theorem infinite_of_nonempty_noCompactClopen [Nonempty X]
    (hX : NoNonemptyCompactClopen X) : Infinite X := by
  by_contra hfin
  have hFin : Finite X := not_infinite_iff_finite.mp hfin
  have hcomp : IsCompact (Set.univ : Set X) := Set.finite_univ.isCompact
  have hne : (Set.univ : Set X).Nonempty :=
    ⟨Classical.arbitrary X, Set.mem_univ _⟩
  exact hX Set.univ isClopen_univ hne hcomp

/-- Hence `A = (M₂(C_c(X,F)))^#` is infinite-dimensional under the sharp
hypothesis.  We reuse the bump-function proof `ConnectedSpace.A_not_finiteDimensional` on
pairwise disjoint open sets, applied to the `Infinite X` derived above. -/
theorem A_not_finiteDimensional_of_noCompactClopen
    [T2Space X] [LocallyCompactSpace X] [Nonempty X]
    (hX : NoNonemptyCompactClopen X) :
    ¬ FiniteDimensional F (A X F) := by
  have hInf : Infinite X := infinite_of_nonempty_noCompactClopen (X := X) hX
  exact A_not_finiteDimensional (X := X) (F := F)

/-- The unitization is nontrivial as a unital algebra: `1 ≠ 0` (the scalar
component of `1` is `1` and that of `0` is `0`). -/
lemma A_one_ne_zero : (1 : A X F) ≠ 0 := by
  intro h
  have hfst := congrArg (fun x : A X F => x.fst) h
  rw [Unitization.fst_one, Unitization.fst_zero] at hfst
  exact one_ne_zero hfst

/-- **Theorem B (sharp connected-space theorem).**  Let `F` be `ℝ` or `ℂ`
(parametrized by `[RCLike F]`).  Let `X` be a nonempty locally compact
Hausdorff space having no nonempty compact clopen subset.  Put
`R = C_c(X,F)` and `A = (M₂(R))^#`.  Then:

1. `A` is a (unital associative `F`-)algebra which is zero product determined;
2. the only idempotents of `A` are `0` and `1`;
3. `A` is infinite-dimensional.

The unital associative `Ring`/`Algebra F` structure is Mathlib's canonical
unitization structure on `A X F`; nontriviality is `A_one_ne_zero`. -/
theorem sharp_main_theorem [T2Space X] [LocallyCompactSpace X] [Nonempty X]
    (hX : NoNonemptyCompactClopen X) :
    IsZPDAlgebra (K := F) (A := A X F) ∧
      (∀ e : A X F, e * e = e → e = 0 ∨ e = 1) ∧
      ¬ FiniteDimensional F (A X F) := by
  refine ⟨A_isZPD (X := X) (F := F), ?_,
    A_not_finiteDimensional_of_noCompactClopen (X := X) (F := F) hX⟩
  intro e he
  exact unitization_idempotent_eq_zero_or_one_of_noCompactClopen
    (X := X) (F := F) hX he

/-- In a connected noncompact space there is no nonempty compact clopen subset:
connectedness forces a nonempty clopen subset to be the whole space, and
noncompactness forbids the whole space from being compact. -/
theorem noCompactClopen_of_connected_noncompact [ConnectedSpace X]
    [NoncompactSpace X] : NoNonemptyCompactClopen X := by
  intro S hScl hSne hScomp
  have hSuniv : S = Set.univ := hScl.eq_univ hSne
  have hcompUniv : IsCompact (Set.univ : Set X) := by
    rw [← hSuniv]
    exact hScomp
  exact (noncompact_univ X) hcompUniv

/-- **Theorem A follows from Theorem B.**  A connected locally compact
noncompact Hausdorff space has no nonempty compact clopen subset by
`noCompactClopen_of_connected_noncompact`, so Theorem B applies (its `Nonempty`
instance is supplied by `ConnectedSpace`). -/
theorem main_theorem_of_sharp [T2Space X] [LocallyCompactSpace X]
    [ConnectedSpace X] [NoncompactSpace X] :
    IsZPDAlgebra (K := F) (A := A X F) ∧
      (∀ e : A X F, e * e = e → e = 0 ∨ e = 1) ∧
      ¬ FiniteDimensional F (A X F) :=
  sharp_main_theorem (X := X) (F := F)
    (noCompactClopen_of_connected_noncompact (X := X))

/-! ## The disconnected example `X = ℝ ⊔ ℝ` -/

/-- The disjoint union of two weakly locally compact spaces is weakly locally
compact.  Compact neighborhoods in a summand transfer to the corresponding
summand of the disjoint union. -/
lemma weaklyLocallyCompactSpace_sum (Y Z : Type*) [TopologicalSpace Y]
    [TopologicalSpace Z] [WeaklyLocallyCompactSpace Y]
    [WeaklyLocallyCompactSpace Z] :
    WeaklyLocallyCompactSpace (Y ⊕ Z) := by
  constructor
  rintro (y | z)
  · obtain ⟨K, hKc, hKy⟩ := exists_compact_mem_nhds y
    refine ⟨Sum.inl '' K, hKc.image continuous_inl, ?_⟩
    rw [nhds_inl]
    exact Filter.image_mem_map hKy
  · obtain ⟨K, hKc, hKz⟩ := exists_compact_mem_nhds z
    refine ⟨Sum.inr '' K, hKc.image continuous_inr, ?_⟩
    rw [nhds_inr]
    exact Filter.image_mem_map hKz

/-- The disjoint union of two locally compact Hausdorff spaces is locally
compact: weak local compactness of the sum plus the `T2Space` instance for the
sum gives `R1Space`, hence local compactness. -/
lemma locallyCompactSpace_sum (Y Z : Type*) [TopologicalSpace Y]
    [TopologicalSpace Z] [T2Space Y] [T2Space Z]
    [LocallyCompactSpace Y] [LocallyCompactSpace Z] :
    LocallyCompactSpace (Y ⊕ Z) := by
  have hWeak : WeaklyLocallyCompactSpace (Y ⊕ Z) :=
    weaklyLocallyCompactSpace_sum Y Z
  infer_instance

/-- `ℝ ⊔ ℝ` has no nonempty compact clopen subset, even though it is
disconnected.  A clopen subset of the disjoint union restricts to clopen
subsets in each connected copy of `ℝ`, hence each restriction is empty or all
of `ℝ`; a nonempty restriction would make `ℝ` compact (using the closed
embedding of a summand into the disjoint union), contradicting
noncompactness of `ℝ`. -/
theorem realSumReal_no_compact_clopen :
    NoNonemptyCompactClopen (ℝ ⊕ ℝ) := by
  intro S hScl hSne hScomp
  have hpre_inl : IsClopen (Sum.inl ⁻¹' S : Set ℝ) :=
    hScl.preimage continuous_inl
  have hpre_inr : IsClopen (Sum.inr ⁻¹' S : Set ℝ) :=
    hScl.preimage continuous_inr
  obtain ⟨z, hz⟩ := hSne
  cases z with
  | inl x =>
      have hnonempty : (Sum.inl ⁻¹' S : Set ℝ).Nonempty := ⟨x, hz⟩
      have huniv : (Sum.inl ⁻¹' S : Set ℝ) = Set.univ := by
        rcases isClopen_iff.mp hpre_inl with h0 | hu
        · rw [h0] at hnonempty
          exfalso
          exact Set.not_nonempty_empty hnonempty
        · exact hu
      have hcompPre : IsCompact (Sum.inl ⁻¹' S : Set ℝ) :=
        (Topology.IsClosedEmbedding.inl (X := ℝ) (Y := ℝ)).isCompact_preimage hScomp
      have hcompUniv : IsCompact (Set.univ : Set ℝ) := by
        rw [← huniv]
        exact hcompPre
      exact (noncompact_univ ℝ) hcompUniv
  | inr y =>
      have hnonempty : (Sum.inr ⁻¹' S : Set ℝ).Nonempty := ⟨y, hz⟩
      have huniv : (Sum.inr ⁻¹' S : Set ℝ) = Set.univ := by
        rcases isClopen_iff.mp hpre_inr with h0 | hu
        · rw [h0] at hnonempty
          exfalso
          exact Set.not_nonempty_empty hnonempty
        · exact hu
      have hcompPre : IsCompact (Sum.inr ⁻¹' S : Set ℝ) :=
        (Topology.IsClosedEmbedding.inr (X := ℝ) (Y := ℝ)).isCompact_preimage hScomp
      have hcompUniv : IsCompact (Set.univ : Set ℝ) := by
        rw [← huniv]
        exact hcompPre
      exact (noncompact_univ ℝ) hcompUniv

/-- `ℝ ⊔ ℝ` is disconnected: the left summand is a nonempty proper clopen
subset. -/
theorem realSumReal_not_connected : ¬ ConnectedSpace (ℝ ⊕ ℝ) := by
  intro hconn
  have hcl : IsClopen (Set.range (Sum.inl : ℝ → ℝ ⊕ ℝ)) := isClopen_range_inl
  have hcases : Set.range (Sum.inl : ℝ → ℝ ⊕ ℝ) = ∅ ∨
      Set.range (Sum.inl : ℝ → ℝ ⊕ ℝ) = Set.univ := isClopen_iff.mp hcl
  rcases hcases with h0 | hu
  · have hmem : (Sum.inl (0 : ℝ) : ℝ ⊕ ℝ) ∈
        Set.range (Sum.inl : ℝ → ℝ ⊕ ℝ) := ⟨0, rfl⟩
    rw [h0] at hmem
    exact (Set.notMem_empty _) hmem
  · have hmem : (Sum.inr (0 : ℝ) : ℝ ⊕ ℝ) ∈
        Set.range (Sum.inl : ℝ → ℝ ⊕ ℝ) := by
      rw [hu]
      exact Set.mem_univ _
    rcases hmem with ⟨x, hx⟩
    cases hx

/-- The sharp theorem applied to the disconnected space `ℝ ⊔ ℝ`: this gives
an explicit disconnected example satisfying all conclusions of Theorem B. -/
theorem realSumReal_main_theorem (F : Type*) [RCLike F] :
    IsZPDAlgebra (K := F) (A := A (ℝ ⊕ ℝ) F) ∧
      (∀ e : A (ℝ ⊕ ℝ) F, e * e = e → e = 0 ∨ e = 1) ∧
      ¬ FiniteDimensional F (A (ℝ ⊕ ℝ) F) := by
  have hNonempty : Nonempty (ℝ ⊕ ℝ) := ⟨Sum.inl (0 : ℝ)⟩
  have hLocComp : LocallyCompactSpace (ℝ ⊕ ℝ) := locallyCompactSpace_sum ℝ ℝ
  exact sharp_main_theorem (X := ℝ ⊕ ℝ) (F := F) realSumReal_no_compact_clopen

end Zpd.ConnectedSpaceSharp
