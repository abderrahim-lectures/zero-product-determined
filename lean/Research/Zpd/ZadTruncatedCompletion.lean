import Research.Zpd.ZadTruncated

open Research.Zpd

/-!
# Jordan-chain decomposition and the truncated-module classification

This file completes Theorem `thm:truncated-modules` and Corollary
`cor:truncated-modules` of *Zero Action Determined Modules for Associative
Algebras*, building on `Research.Zpd.ZadTruncated`.

The results are:
* `Zpd.ZadTruncated.exists_jordanBasis`: every nilpotent endomorphism of a
  finite-dimensional vector space over an arbitrary field admits a
  Jordan-chain basis (a decomposition into cyclic blocks `J_k`);
* `Zpd.ZadTruncated.jordanEquiv` and `exists_jordanDecomposition`: an explicit
  linear equivalence `V ≃ₗ[K] ∏ i, JMod K (k i)` intertwining `T` with the
  product Jordan shift, giving the block decomposition of every
  finite-dimensional `K[t]/(t^m)`-module;
* `Zpd.ZadTruncated.zadDefect_truncAction_eq_sum_choose`: for a nilpotent
  operator `T` with `T^m = 0` and a Jordan-chain basis with block lengths
  `k_i`, the defect of the truncated-polynomial action is `∑ binom(k_i, 2)`;
* `Zpd.ZadTruncated.isZAD_truncAction_iff`: the module is zero action
  determined if and only if `T = 0` (equivalently `tV = 0`);
* module-level forms for actual `Module (TruncAlg K m) V` structures:
  `truncRootEnd`, `moduleAct_eq_truncAction`, `isZADModule_truncAlg_iff`,
  `zadDefect_moduleAct_truncAlg_eq_sum_choose`,
  `exists_jordanDecomposition_module`, using the componentwise quotient action
  `truncActionJ m (k i)` on each cyclic block `J_{k_i}`;
* paper-facing wrappers in `Zpd.PaperZadModules`:
  `paper_thm_truncated_modules_jordan_decomposition`,
  `paper_cor_truncated_modules_defect`,
  `paper_cor_truncated_modules_zad_iff`,
  `paper_thm_truncated_modules_jordan_decomposition_module`,
  `paper_cor_truncated_modules_defect_module`,
  `paper_cor_truncated_modules_zad_module_iff`.
-/

open scoped TensorProduct
open LinearMap

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

namespace Zpd
namespace ZadTruncated

section JordanExistence

universe u

variable {K : Type*} [Field K]

/-- Auxiliary existence theorem for Jordan-chain bases, proved by strong
induction on the dimension of the vector space. The induction passes from `V`
to the image of `T` and lifts a Jordan basis of the image by adjoining a
preimage of the bottom vector of each chain. -/
theorem exists_jordanBasis_aux (n : ℕ) :
    ∀ (V : Type u) [AddCommGroup V] [Module K V] [FiniteDimensional K V],
      Module.finrank K V = n →
      ∀ (T : V →ₗ[K] V) (m : ℕ), T ^ m = 0 →
      ∃ (ι : Type) (_ : Fintype ι) (k : ι → ℕ)
        (b : Module.Basis (Σ i : ι, Fin (k i)) K V),
        JordanBasis (K := K) T k b := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V _ _ _ hdim T m hT
    classical
    by_cases hT0 : T = 0
    · -- Zero operator: any basis is a union of blocks of length one.
      let e : Fin (Module.finrank K V) ≃ Σ i : Fin (Module.finrank K V), Fin 1 :=
        (Equiv.sigmaUnique (Fin (Module.finrank K V))
          (fun _ : Fin (Module.finrank K V) => Fin 1)).symm
      refine ⟨Fin (Module.finrank K V), inferInstance, fun _ => 1,
        (Module.finBasis K V).reindex e, ?_, ?_⟩
      · intro i
        exact le_rfl
      · intro i j
        rw [hT0]
        have hj : (j : ℕ) = 0 := Nat.lt_one_iff.mp j.isLt
        have hnot : ¬ ((j : ℕ) + 1 < 1) := by
          rw [hj]
          exact Nat.not_lt.mpr (Nat.le_refl 1)
        rw [dite_eq_right hnot]
        exact LinearMap.zero_apply _
    · -- Nonzero nilpotent operator: pass to the image `R = range T`.
      let R : Submodule K V := LinearMap.range T
      have hTmap : ∀ x ∈ R, T x ∈ R := by
        rintro x ⟨y, rfl⟩
        exact ⟨T y, rfl⟩
      let TR : R →ₗ[K] R := T.restrict hTmap
      have hpowTR : TR ^ m = 0 := by
        apply Module.End.submodule_pow_eq_zero_of_pow_eq_zero
          (N := R) (g := TR) (G := T) ?_ hT
        ext x
        rfl
      -- The kernel of `T` is nonzero: otherwise `T` would be injective and
      -- its power `T^m = 0` would force `T = 0`.
      have hker_ne : LinearMap.ker T ≠ ⊥ := by
        intro hkbot
        have hinj : Function.Injective T := LinearMap.ker_eq_bot.mp hkbot
        have hinjpow : Function.Injective (T ^ m) :=
          Module.End.iterate_injective hinj m
        rw [hT] at hinjpow
        have hzeroinj : Function.Injective (⇑(0 : V →ₗ[K] V)) := by
          simpa only using hinjpow
        have hsub : Subsingleton V := ⟨fun a b => hzeroinj rfl⟩
        apply hT0
        ext x
        exact Subsingleton.elim (T x) 0
      -- Consequently the image has strictly smaller dimension.
      have hfin_lt : Module.finrank K R < n := by
        have hsum : Module.finrank K R + Module.finrank K (LinearMap.ker T) = n := by
          rw [← hdim]
          exact LinearMap.finrank_range_add_finrank_ker T
        have hpos : 0 < Module.finrank K (LinearMap.ker T) := by
          have h1 : 1 ≤ Module.finrank K (LinearMap.ker T) :=
            (Submodule.one_le_finrank_iff).mpr hker_ne
          exact Nat.lt_of_lt_of_le Nat.zero_lt_one h1
        rw [← hsum]
        exact Nat.lt_add_of_pos_right hpos
      -- Apply the induction hypothesis to the restriction `T|_R`.
      obtain ⟨ι, hιfin, l, bR, hJ⟩ :=
        ih (Module.finrank K R) hfin_lt R rfl TR m hpowTR
      -- Choose a preimage in `V` of the bottom vector of each chain of `R`.
      let zeroIdx : (j : ι) → Fin (l j) := fun j =>
        ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one (hJ.pos j)⟩
      let w0 : ι → R := fun j => bR ⟨j, zeroIdx j⟩
      have hw0mem : ∀ j : ι, (w0 j : V) ∈ LinearMap.range T := fun j => (w0 j).2
      let v : ι → V := fun j => Classical.choose (hw0mem j)
      have hv : ∀ j : ι, T (v j) = (w0 j : V) := fun j => Classical.choose_spec (hw0mem j)
      -- The top vector of each chain of `R` lies in `ker T` and is independent.
      let topIdx : (j : ι) → Fin (l j) := fun j =>
        ⟨l j - 1, Nat.sub_lt (Nat.lt_of_lt_of_le Nat.zero_lt_one (hJ.pos j)) Nat.zero_lt_one⟩
      have eq_top_of_not_lt : ∀ (j : ι) (c : Fin (l j)),
          ¬ ((c : ℕ) + 1 < l j) → c = topIdx j := by
        intro j c hc
        apply Fin.ext
        have hsucc : (c : ℕ) + 1 = l j :=
          le_antisymm (Nat.succ_le_of_lt c.isLt) (Nat.le_of_not_lt hc)
        show (c : ℕ) = l j - 1
        calc (c : ℕ) = (c : ℕ) + 1 - 1 := (Nat.add_sub_cancel (c : ℕ) 1).symm
          _ = l j - 1 := by rw [hsucc]
      let top : ι → V := fun j => (bR ⟨j, topIdx j⟩ : V)
      have htop_mem : ∀ j : ι, top j ∈ LinearMap.ker T := by
        intro j
        rw [LinearMap.mem_ker]
        have hshift := hJ.shift j (topIdx j)
        have hval : (topIdx j : ℕ) + 1 = l j := by
          change l j - 1 + 1 = l j
          exact Nat.sub_add_cancel (hJ.pos j)
        have hnot : ¬ ((topIdx j : ℕ) + 1 < l j) := by
          rw [hval]
          exact Nat.lt_irrefl _
        rw [dite_eq_right hnot] at hshift
        have hcoerce := congrArg (fun x : R => (x : V)) hshift
        change T ((bR ⟨j, topIdx j⟩ : R) : V) = 0
        rw [← LinearMap.coe_restrict_apply hTmap (bR ⟨j, topIdx j⟩)]
        simpa only [ZeroMemClass.coe_zero] using hcoerce
      let topKer : ι → LinearMap.ker T := fun j => ⟨top j, htop_mem j⟩
      have htopKer_ind : LinearIndependent K topKer := by
        have htop_ind : LinearIndependent K top := by
          let emb : ι → Σ i : ι, Fin (l i) := fun j => ⟨j, topIdx j⟩
          have hemb : Function.Injective emb := by
            intro j j' hEq
            exact congrArg Sigma.fst hEq
          have h1 : LinearIndependent K (fun j => bR (emb j)) :=
            bR.linearIndependent.comp emb hemb
          have h2 : LinearIndependent K (fun j => ((bR (emb j) : R) : V)) :=
            h1.map' R.subtype (Submodule.ker_subtype R)
          simpa only [Function.comp_apply, top, topIdx, emb] using h2
        rw [Fintype.linearIndependent_iff]
        intro g hg
        have hsum : (LinearMap.ker T).subtype (∑ j : ι, g j • topKer j) =
            ∑ j : ι, g j • top j := by
          rw [map_sum]
          apply Finset.sum_congr rfl
          intro j _
          rw [map_smul]
          rfl
        have hgV : (∑ j : ι, g j • top j) = 0 := by
          rw [← hsum, hg, map_zero]
        exact (Fintype.linearIndependent_iff.mp htop_ind) g hgV
      -- Split `ker T = span(tops) ⊕ C` and choose a basis of the complement.
      let Ktop : Submodule K (LinearMap.ker T) :=
        Submodule.span K (Set.range topKer)
      obtain ⟨C, hC⟩ := Submodule.exists_isCompl Ktop
      let d : ℕ := Module.finrank K C
      let zBasis : Module.Basis (Fin d) K C := Module.finBasis K C
      let zKer : Fin d → LinearMap.ker T := fun r => (zBasis r : C)
      have hzKer_ind : LinearIndependent K zKer := by
        have h1 : LinearIndependent K (fun r : Fin d => (zBasis r : C)) :=
          zBasis.linearIndependent
        rw [Fintype.linearIndependent_iff]
        intro g hg
        have hsum : C.subtype (∑ r : Fin d, g r • (zBasis r : C)) =
            ∑ r : Fin d, g r • zKer r := by
          rw [map_sum]
          apply Finset.sum_congr rfl
          intro r _
          rw [map_smul]
          rfl
        have hgC : (∑ r : Fin d, g r • (zBasis r : C)) = 0 := by
          apply Submodule.subtype_injective C
          rw [map_zero, hsum, hg]
        exact (Fintype.linearIndependent_iff.mp h1) g hgC
      -- Dimension counts for the new index set.
      have hfinR : Module.finrank K R = ∑ j : ι, l j := by
        rw [Module.finrank_eq_card_basis bR]
        simp only [Fintype.card_sigma, Fintype.card_fin]
      have hfinKtop : Module.finrank K Ktop = Fintype.card ι := by
        change Module.finrank K (Submodule.span K (Set.range topKer)) = Fintype.card ι
        exact finrank_span_eq_card htopKer_ind
      have hfinC : Module.finrank K C = d := by
        rw [Module.finrank_eq_card_basis zBasis, Fintype.card_fin]
      have hfinKer : Module.finrank K (LinearMap.ker T) = Fintype.card ι + d := by
        rw [← Submodule.finrank_add_eq_of_isCompl hC, hfinKtop, hfinC]
      have hfinV : Module.finrank K V = (∑ j : ι, l j) + (Fintype.card ι + d) := by
        rw [← LinearMap.finrank_range_add_finrank_ker T, hfinR, hfinKer]
      -- New block index and block lengths: lengthen each old chain by one at
      -- the bottom vector `v j`, and add `d` blocks of length one.
      let k' : ι ⊕ Fin d → ℕ := Sum.elim (fun j => l j + 1) (fun _ => 1)
      let chainVec : ∀ j : ι, Fin (l j + 1) → V := fun j c =>
        match c with
        | ⟨0, _⟩ => v j
        | ⟨c' + 1, hc⟩ => (bR ⟨j, ⟨c', Nat.lt_of_succ_lt_succ hc⟩⟩ : V)
      let newVec : (Σ b : ι ⊕ Fin d, Fin (k' b)) → V := fun p =>
        match p with
        | ⟨Sum.inl j, c⟩ => chainVec j c
        | ⟨Sum.inr r, _⟩ => (zKer r : V)
      have chain_zero : ∀ j : ι, chainVec j (0 : Fin (l j + 1)) = v j := by
        intro j
        rfl
      have chain_succ : ∀ (j : ι) (c : Fin (l j)),
          chainVec j c.succ = (bR ⟨j, c⟩ : V) := by
        intro j c
        rfl
      have newVec_inl : ∀ (j : ι) (c : Fin (l j + 1)),
          newVec ⟨Sum.inl j, c⟩ = chainVec j c := by
        intro j c
        rfl
      have newVec_inr : ∀ (r : Fin d) (c : Fin 1),
          newVec ⟨Sum.inr r, c⟩ = (zKer r : V) := by
        intro r c
        rfl
      -- Auxiliary map from `V` to the image `R` of `T`.
      let ToR : V →ₗ[K] R := T.codRestrict R (fun x => ⟨x, rfl⟩)
      have hToR_v : ∀ j : ι, ToR (v j) = w0 j := by
        intro j
        apply Subtype.ext
        change T (v j) = (w0 j : V)
        exact hv j
      have hToR_bR : ∀ (j : ι) (c : Fin (l j)),
          ToR ((bR ⟨j, c⟩ : V)) = TR (bR ⟨j, c⟩) := by
        intro j c
        apply Subtype.ext
        rfl
      have hToR_z : ∀ r : Fin d, ToR (zKer r : V) = 0 := by
        intro r
        apply Subtype.ext
        change T (zKer r : V) = 0
        exact LinearMap.mem_ker.mp (zKer r).2
      -- Linear independence of the lifted family.
      have hli : LinearIndependent K newVec := by
        rw [Fintype.linearIndependent_iff]
        intro g hg
        -- Split the sum according to the sum type and the blocks.
        have hg_sum :
            (∑ j : ι, ∑ c : Fin (l j + 1), g ⟨Sum.inl j, c⟩ • chainVec j c) +
            (∑ r : Fin d, ∑ c : Fin 1, g ⟨Sum.inr r, c⟩ • (zKer r : V)) = 0 := by
          rw [Fintype.sum_sigma, Fintype.sum_sum_type] at hg
          change (∑ j : ι, ∑ c : Fin (l j + 1), g ⟨Sum.inl j, c⟩ • chainVec j c) +
            (∑ r : Fin d, ∑ c : Fin 1, g ⟨Sum.inr r, c⟩ • (zKer r : V)) = 0 at hg
          exact hg
        have hchain : ∀ j : ι,
            ∑ c : Fin (l j + 1), g ⟨Sum.inl j, c⟩ • chainVec j c =
              g ⟨Sum.inl j, (0 : Fin (l j + 1))⟩ • v j +
              ∑ c : Fin (l j), g ⟨Sum.inl j, c.succ⟩ • (bR ⟨j, c⟩ : V) := by
          intro j
          rw [Fin.sum_univ_succ]
          simp only [chain_zero, chain_succ]
        -- Coefficient functions extracted from `g`.
        let α : ι → K := fun j => g ⟨Sum.inl j, (0 : Fin (l j + 1))⟩
        let β : ∀ j : ι, Fin (l j) → K := fun j c => g ⟨Sum.inl j, c.succ⟩
        let γ : Fin d → K := fun r => g ⟨Sum.inr r, (0 : Fin 1)⟩
        -- Apply the projection `V → R` and use coordinates in `bR`.
        have hrel : ToR (∑ j : ι, ∑ c : Fin (l j + 1), g ⟨Sum.inl j, c⟩ • chainVec j c) +
            ToR (∑ r : Fin d, ∑ c : Fin 1, g ⟨Sum.inr r, c⟩ • (zKer r : V)) = 0 := by
          have h := congrArg ToR hg_sum
          simpa only [map_add, map_zero] using h
        have hrel_chain : ∀ j : ι,
            ToR (∑ c : Fin (l j + 1), g ⟨Sum.inl j, c⟩ • chainVec j c) =
              α j • bR ⟨j, zeroIdx j⟩ +
              ∑ c : Fin (l j), β j c • TR (bR ⟨j, c⟩) := by
          intro j
          have hmap : ToR (∑ c : Fin (l j + 1), g ⟨Sum.inl j, c⟩ • chainVec j c) =
              ∑ c : Fin (l j + 1), g ⟨Sum.inl j, c⟩ • ToR (chainVec j c) := by
            simp only [map_sum, map_smul]
          rw [hmap, Fin.sum_univ_succ]
          simp only [chain_zero, chain_succ, hToR_v, hToR_bR]
          change g ⟨Sum.inl j, (0 : Fin (l j + 1))⟩ • w0 j +
              ∑ c : Fin (l j), g ⟨Sum.inl j, c.succ⟩ • TR (bR ⟨j, c⟩) = _
          rw [show w0 j = bR ⟨j, zeroIdx j⟩ from rfl]
        have hrel_inr : ToR (∑ r : Fin d, ∑ c : Fin 1, g ⟨Sum.inr r, c⟩ • (zKer r : V)) = 0 := by
          have hmap : ToR (∑ r : Fin d, ∑ c : Fin 1, g ⟨Sum.inr r, c⟩ • (zKer r : V)) =
              ∑ r : Fin d, ∑ c : Fin 1, g ⟨Sum.inr r, c⟩ • ToR (zKer r : V) := by
            simp only [map_sum, map_smul]
          rw [hmap]
          apply Finset.sum_eq_zero
          intro r _
          apply Finset.sum_eq_zero
          intro c _
          rw [hToR_z r, smul_zero]
        have hrelR : (∑ j : ι, α j • bR ⟨j, zeroIdx j⟩) +
            (∑ j : ι, ∑ c : Fin (l j), β j c • TR (bR ⟨j, c⟩)) = 0 := by
          have hsum : ToR (∑ j : ι, ∑ c : Fin (l j + 1), g ⟨Sum.inl j, c⟩ • chainVec j c) =
              ∑ j : ι, (α j • bR ⟨j, zeroIdx j⟩ +
                ∑ c : Fin (l j), β j c • TR (bR ⟨j, c⟩)) := by
            rw [map_sum]
            apply Finset.sum_congr rfl
            intro j _
            exact hrel_chain j
          rw [hsum, hrel_inr, add_zero] at hrel
          rw [Finset.sum_add_distrib] at hrel
          exact hrel
        -- Coordinate extraction at the bottom coordinate of a block.
        have hcoord_basis_self : ∀ p : Σ i : ι, Fin (l i),
            bR.coord p (bR p) = (1 : K) := by
          intro p
          rw [Module.Basis.coord_apply, Module.Basis.repr_self]
          exact Finsupp.single_eq_same
        have hcoord_basis_ne : ∀ {p q : Σ i : ι, Fin (l i)}, p ≠ q →
            bR.coord p (bR q) = (0 : K) := by
          intro p q hpq
          rw [Module.Basis.coord_apply, Module.Basis.repr_self]
          exact Finsupp.single_eq_of_ne hpq
        have hcoord_TR_zero : ∀ (j : ι),
            bR.coord ⟨j, zeroIdx j⟩ (TR (bR ⟨j, zeroIdx j⟩)) = 0 := by
          intro j
          by_cases h : (zeroIdx j : ℕ) + 1 < l j
          · rw [hJ.shift j (zeroIdx j)]
            rw [dite_eq_left h]
            have hne : (⟨j, zeroIdx j⟩ : Σ i : ι, Fin (l i)) ≠
                ⟨j, ⟨(zeroIdx j : ℕ) + 1, h⟩⟩ := by
              intro hEq
              have hv := congrArg (fun p : Σ i : ι, Fin (l i) => (p.2 : ℕ)) hEq
              simp only [zeroIdx] at hv
              exact Nat.succ_ne_zero 0 hv.symm
            exact hcoord_basis_ne hne
          · rw [hJ.shift j (zeroIdx j), dite_eq_right h, map_zero]
        have halpha : ∀ j : ι, α j = 0 := by
          intro j
          let idx : Σ i : ι, Fin (l i) := ⟨j, zeroIdx j⟩
          have hcoord := congrArg (fun x : R => bR.coord idx x) hrelR
          simp only [map_add, map_sum, map_smul, map_zero, smul_eq_mul] at hcoord
          have hfirst : (∑ j' : ι, α j' * bR.coord idx (bR ⟨j', zeroIdx j'⟩)) = α j := by
            rw [Finset.sum_eq_single j]
            · have hidx : idx = ⟨j, zeroIdx j⟩ := rfl
              rw [hidx, hcoord_basis_self, mul_one]
            · intro j' _ hj'
              have hne : idx ≠ ⟨j', zeroIdx j'⟩ := by
                intro hEq
                apply hj'
                have hv := congrArg Sigma.fst hEq
                exact hv.symm
              rw [hcoord_basis_ne hne, mul_zero]
            · intro hj
              exact absurd (Finset.mem_univ j) hj
          have hsecond : (∑ j' : ι, ∑ c : Fin (l j'),
              β j' c * bR.coord idx (TR (bR ⟨j', c⟩))) = 0 := by
            apply Finset.sum_eq_zero
            intro j' _
            apply Finset.sum_eq_zero
            intro c _
            have hcoord0 : bR.coord idx (TR (bR ⟨j', c⟩)) = 0 := by
              by_cases hc : (c : ℕ) + 1 < l j'
              · rw [hJ.shift j' c, dite_eq_left hc]
                have hne : idx ≠ ⟨j', ⟨(c : ℕ) + 1, hc⟩⟩ := by
                  intro hEq
                  have hv := congrArg (fun p : Σ i : ι, Fin (l i) => (p.2 : ℕ)) hEq
                  simp only [idx, zeroIdx] at hv
                  exact Nat.succ_ne_zero (c : ℕ) hv.symm
                exact hcoord_basis_ne hne
              · rw [hJ.shift j' c, dite_eq_right hc, map_zero]
            rw [hcoord0, mul_zero]
          rw [hfirst, hsecond, add_zero] at hcoord
          exact hcoord
        -- Coordinate extraction at a non-top coordinate `c+1 < l j`.
        have hbeta_nontop : ∀ (j : ι) (c : Fin (l j)),
            (c : ℕ) + 1 < l j → β j c = 0 := by
          intro j c hc
          let dIdx : Fin (l j) := ⟨(c : ℕ) + 1, hc⟩
          let idx : Σ i : ι, Fin (l i) := ⟨j, dIdx⟩
          have hcoord := congrArg (fun x : R => bR.coord idx x) hrelR
          simp only [map_add, map_sum, map_smul, map_zero, smul_eq_mul] at hcoord
          have hfirst : (∑ j' : ι, α j' * bR.coord idx (bR ⟨j', zeroIdx j'⟩)) = 0 := by
            apply Finset.sum_eq_zero
            intro j' _
            have hne : idx ≠ ⟨j', zeroIdx j'⟩ := by
              intro hEq
              have hv := congrArg (fun p : Σ i : ι, Fin (l i) => (p.2 : ℕ)) hEq
              simp only [idx, dIdx, zeroIdx] at hv
              exact Nat.succ_ne_zero (c : ℕ) hv
            rw [hcoord_basis_ne hne, mul_zero]
          have hsecond : (∑ j' : ι, ∑ c' : Fin (l j'),
              β j' c' * bR.coord idx (TR (bR ⟨j', c'⟩))) = β j c := by
            rw [Finset.sum_eq_single j]
            · rw [Finset.sum_eq_single c]
              · have hself : bR.coord idx (TR (bR ⟨j, c⟩)) = 1 := by
                  rw [← pow_one TR, hJ.coord_pow_same_block 1 j c dIdx]
                  have hval : (c : ℕ) + 1 = (dIdx : ℕ) := rfl
                  rw [ite_eq_left hval]
                rw [hself, mul_one]
              · intro c' _ hc'ne
                have hnot : ¬ ((c' : ℕ) + 1 = (dIdx : ℕ)) := by
                  intro hEq
                  apply hc'ne
                  apply Fin.ext
                  have hval : (c' : ℕ) + 1 = (c : ℕ) + 1 := by
                    simpa only [dIdx] using hEq
                  exact Nat.succ.inj hval
                rw [← pow_one TR, hJ.coord_pow_same_block 1 j c' dIdx]
                rw [ite_eq_right hnot, mul_zero]
              · intro hcnot
                exact absurd (Finset.mem_univ c) hcnot
            · intro j' _ hj'
              apply Finset.sum_eq_zero
              intro c' _
              rw [← pow_one TR, hJ.coord_pow_other_block 1 hj' c' dIdx, mul_zero]
            · intro hjnot
              exact absurd (Finset.mem_univ j) hjnot
          rw [hfirst, hsecond, zero_add] at hcoord
          exact hcoord
        -- The remaining terms are precisely the top vectors and the basis of `C`.
        let τ : ι → K := fun j => β j (topIdx j)
        have hres : (∑ j : ι, τ j • top j) +
            (∑ r : Fin d, γ r • (zKer r : V)) = 0 := by
          have hchain' : (∑ j : ι, ∑ c : Fin (l j + 1), g ⟨Sum.inl j, c⟩ • chainVec j c) =
              ∑ j : ι, (α j • v j +
                ∑ c : Fin (l j), β j c • (bR ⟨j, c⟩ : V)) := by
            apply Finset.sum_congr rfl
            intro j _
            exact hchain j
          rw [hchain'] at hg_sum
          have hzero_one : ∀ r : Fin d,
              ∑ c : Fin 1, g ⟨Sum.inr r, c⟩ • (zKer r : V) =
                γ r • (zKer r : V) := by
            intro r
            rw [Fin.sum_univ_one]
          have hzsum : (∑ r : Fin d, ∑ c : Fin 1, g ⟨Sum.inr r, c⟩ • (zKer r : V)) =
              ∑ r : Fin d, γ r • (zKer r : V) := by
            apply Finset.sum_congr rfl
            intro r _
            exact hzero_one r
          rw [hzsum] at hg_sum
          have hterm : ∀ j : ι,
              α j • v j + ∑ c : Fin (l j), β j c • (bR ⟨j, c⟩ : V) =
                τ j • top j := by
            intro j
            rw [halpha j, zero_smul, zero_add]
            have hsum_c : (∑ c : Fin (l j), β j c • (bR ⟨j, c⟩ : V)) =
                β j (topIdx j) • (bR ⟨j, topIdx j⟩ : V) := by
              apply Finset.sum_eq_single (topIdx j)
              · intro c _ hcne
                have hc_lt : (c : ℕ) + 1 < l j := by
                  by_contra hnot
                  exact hcne (eq_top_of_not_lt j c hnot)
                rw [hbeta_nontop j c hc_lt, zero_smul]
              · intro hnot
                exact absurd (Finset.mem_univ (topIdx j)) hnot
            rw [hsum_c]
          rw [Finset.sum_congr rfl (fun j _ => hterm j)] at hg_sum
          exact hg_sum
        -- Pass the relation to `ker T` and use `ker T = Ktop ⊕ C`.
        have hmapKer : (LinearMap.ker T).subtype
            ((∑ j : ι, τ j • topKer j) + (∑ r : Fin d, γ r • zKer r)) =
            (∑ j : ι, τ j • top j) + (∑ r : Fin d, γ r • (zKer r : V)) := by
          simp only [map_add, map_sum, map_smul, Submodule.subtype_apply, topKer, top]
        have hrelKer : (∑ j : ι, τ j • topKer j) + (∑ r : Fin d, γ r • zKer r) = 0 := by
          apply Submodule.subtype_injective (LinearMap.ker T)
          rw [map_zero]
          exact hmapKer.trans hres
        have hk_mem : (∑ j : ι, τ j • topKer j) ∈ Ktop := by
          apply Submodule.sum_mem
          intro j _
          apply Submodule.smul_mem
          exact Submodule.subset_span ⟨j, rfl⟩
        have hc_mem : (∑ r : Fin d, γ r • zKer r) ∈ C := by
          apply Submodule.sum_mem
          intro r _
          apply Submodule.smul_mem
          exact (zBasis r).property
        have hk_zero : (∑ j : ι, τ j • topKer j) = 0 := by
          have hneg : -(∑ r : Fin d, γ r • zKer r) ∈ C := Submodule.neg_mem C hc_mem
          have hkC : (∑ j : ι, τ j • topKer j) ∈ C := by
            have heq : (∑ j : ι, τ j • topKer j) = -(∑ r : Fin d, γ r • zKer r) :=
              eq_neg_of_add_eq_zero_left hrelKer
            rw [heq]
            exact hneg
          have hmem : (∑ j : ι, τ j • topKer j) ∈ Ktop ⊓ C := ⟨hk_mem, hkC⟩
          have hbot : Ktop ⊓ C = ⊥ := hC.inf_eq_bot
          rw [hbot] at hmem
          exact (Submodule.mem_bot K).mp hmem
        have hc_zero : (∑ r : Fin d, γ r • zKer r) = 0 := by
          rw [hk_zero, zero_add] at hrelKer
          exact hrelKer
        have hτ : ∀ j : ι, τ j = 0 := by
          have h := (Fintype.linearIndependent_iff.mp htopKer_ind) τ hk_zero
          exact h
        have hγ : ∀ r : Fin d, γ r = 0 := by
          have h := (Fintype.linearIndependent_iff.mp hzKer_ind) γ hc_zero
          exact h
        have hbeta_all : ∀ (j : ι) (c : Fin (l j)), β j c = 0 := by
          intro j c
          by_cases hc : (c : ℕ) + 1 < l j
          · exact hbeta_nontop j c hc
          · rw [eq_top_of_not_lt j c hc]
            exact hτ j
        -- Conclude `g = 0`.
        intro p
        rcases p with ⟨b, c⟩
        cases b with
        | inl j =>
          rcases c with ⟨cn, hcn⟩
          cases cn with
          | zero =>
            change g ⟨Sum.inl j, (0 : Fin (l j + 1))⟩ = 0
            exact halpha j
          | succ cn =>
            have hcn' : cn < l j := Nat.lt_of_succ_lt_succ hcn
            change g ⟨Sum.inl j, (⟨cn, hcn'⟩ : Fin (l j)).succ⟩ = 0
            exact hbeta_all j ⟨cn, hcn'⟩
        | inr r =>
          have hc0 : (c : ℕ) = 0 := Nat.lt_one_iff.mp c.isLt
          have hpos : 0 < k' (Sum.inr r) := by
            rw [← hc0]
            exact c.isLt
          have hcfin : c = ⟨0, hpos⟩ := Fin.ext hc0
          rw [hcfin]
          change g ⟨Sum.inr r, (0 : Fin 1)⟩ = 0
          exact hγ r
      -- Cardinality of the new index set equals the dimension of `V`.
      have hcard : Fintype.card (Σ b : ι ⊕ Fin d, Fin (k' b)) = Module.finrank K V := by
        have hsum1 : ∑ j : ι, (l j + 1) = (∑ j : ι, l j) + Fintype.card ι := by
          rw [Finset.sum_add_distrib]
          simp only [Finset.sum_const, Finset.card_univ, Nat.nsmul_eq_mul, mul_one]
        have hsum2 : ∑ r : Fin d, (1 : ℕ) = d := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
          simp only [Nat.nsmul_eq_mul, mul_one]
        calc Fintype.card (Σ b : ι ⊕ Fin d, Fin (k' b))
            = ∑ b : ι ⊕ Fin d, k' b := by
                rw [Fintype.card_sigma]
                simp only [Fintype.card_fin]
          _ = (∑ j : ι, (l j + 1)) + (∑ r : Fin d, (1 : ℕ)) := by
                rw [Fintype.sum_sum_type]
                simp only [k', Sum.elim_inl, Sum.elim_inr]
          _ = (∑ j : ι, l j) + (Fintype.card ι + d) := by
                rw [hsum1, hsum2, Nat.add_assoc]
          _ = Module.finrank K V := by
                rw [hfinV]
      let newBasis : Module.Basis (Σ b : ι ⊕ Fin d, Fin (k' b)) K V :=
        basisOfLinearIndependentOfCardEqFinrank' newVec hli hcard
      have hnewBasis_eq : ⇑newBasis = newVec :=
        coe_basisOfLinearIndependentOfCardEqFinrank' newVec hli hcard
      have hJB : JordanBasis (K := K) T k' newBasis := by
        refine ⟨?_, ?_⟩
        · intro b
          cases b with
          | inl j => exact Nat.succ_le_succ (Nat.zero_le (l j))
          | inr r => exact le_rfl
        · intro b c
          simp only [hnewBasis_eq]
          cases b with
          | inl j =>
            change T (newVec ⟨Sum.inl j, c⟩) =
              (if h : (c : ℕ) + 1 < l j + 1 then
                newVec ⟨Sum.inl j, ⟨(c : ℕ) + 1, h⟩⟩ else 0)
            rcases c with ⟨cn, hcn⟩
            cases cn with
            | zero =>
              dsimp only
              have hcond : 0 + 1 < l j + 1 := Nat.succ_lt_succ (hJ.pos j)
              rw [dite_eq_left hcond]
              have hlhs : T (newVec ⟨Sum.inl j, ⟨0, hcn⟩⟩) = (bR ⟨j, zeroIdx j⟩ : V) := by
                change T (v j) = (bR ⟨j, zeroIdx j⟩ : V)
                exact hv j
              rw [hlhs]
            | succ cn =>
              have hlt : cn + 1 < l j + 1 := hcn
              have hcn' : cn < l j := Nat.lt_of_succ_lt_succ hlt
              dsimp only
              by_cases hsmall : cn + 1 < l j
              · have hcond : (cn + 1) + 1 < l j + 1 := Nat.succ_lt_succ hsmall
                rw [dite_eq_left hcond]
                have hlhs : T (newVec ⟨Sum.inl j, ⟨cn + 1, hcn⟩⟩) =
                    (TR (bR ⟨j, ⟨cn, hcn'⟩⟩) : V) := by
                  change T ((bR ⟨j, ⟨cn, hcn'⟩⟩ : R) : V) = _
                  exact (LinearMap.coe_restrict_apply hTmap _).symm
                rw [hlhs]
                rw [show (TR (bR ⟨j, ⟨cn, hcn'⟩⟩) : R) =
                    (if h : cn + 1 < l j then
                      bR ⟨j, ⟨cn + 1, h⟩⟩ else 0) from hJ.shift j ⟨cn, hcn'⟩]
                rw [dite_eq_left hsmall]
              · have hcond : ¬ ((cn + 1) + 1 < l j + 1) := by
                  intro hc
                  exact hsmall (Nat.lt_of_succ_lt_succ hc)
                rw [dite_eq_right hcond]
                have hlhs : T (newVec ⟨Sum.inl j, ⟨cn + 1, hcn⟩⟩) =
                    (TR (bR ⟨j, ⟨cn, hcn'⟩⟩) : V) := by
                  change T ((bR ⟨j, ⟨cn, hcn'⟩⟩ : R) : V) = _
                  exact (LinearMap.coe_restrict_apply hTmap _).symm
                rw [hlhs]
                rw [show (TR (bR ⟨j, ⟨cn, hcn'⟩⟩) : R) =
                    (if h : cn + 1 < l j then
                      bR ⟨j, ⟨cn + 1, h⟩⟩ else 0) from hJ.shift j ⟨cn, hcn'⟩]
                rw [dite_eq_right hsmall]
                rfl
          | inr r =>
            change T (newVec ⟨Sum.inr r, c⟩) =
              (if h : (c : ℕ) + 1 < 1 then
                newVec ⟨Sum.inr r, ⟨(c : ℕ) + 1, h⟩⟩ else 0)
            have hc0 : (c : ℕ) = 0 := by
              have hlt : (c : ℕ) < 1 := c.isLt
              exact Nat.lt_one_iff.mp hlt
            have hnot : ¬ ((c : ℕ) + 1 < 1) := by
              rw [hc0]
              exact Nat.not_lt.mpr (Nat.le_refl 1)
            rw [dite_eq_right hnot]
            have hlhs : T (newVec ⟨Sum.inr r, c⟩) = 0 := by
              change T (zKer r : V) = 0
              exact LinearMap.mem_ker.mp (zKer r).2
            rw [hlhs]
      exact ⟨ι ⊕ Fin d, inferInstance, k', newBasis, hJB⟩

/-- Every nilpotent endomorphism of a finite-dimensional vector space over an
arbitrary field admits a Jordan-chain basis. -/
theorem exists_jordanBasis {V : Type u} [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (T : V →ₗ[K] V) (m : ℕ) (hT : T ^ m = 0) :
    ∃ (ι : Type) (_ : Fintype ι) (k : ι → ℕ)
      (b : Module.Basis (Σ i : ι, Fin (k i)) K V),
      JordanBasis (K := K) T k b :=
  exists_jordanBasis_aux (Module.finrank K V) V rfl T m hT

end JordanExistence

/-! ## Direct-sum decomposition into Jordan blocks

A Jordan-chain basis `b` of `T` identifies `V` with the product (finite direct
sum) of the standard Jordan blocks `J_{k_i} = K[t]/(t^{k_i})`, under which `T`
becomes the product of the Jordan shifts `jordanShift (k i)`. -/

section JordanDecomposition

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
  {ι : Type*} [Fintype ι]

/-- The product (finite direct sum) of the standard Jordan shifts on
`∏ i, J_{k i}`: on the `i`-th factor it acts by `jordanShift (k i)`. -/
noncomputable def prodJordanShift (k : ι → ℕ) :
    (Π i : ι, JMod K (k i)) →ₗ[K] (Π i : ι, JMod K (k i)) :=
  LinearMap.pi (fun i : ι => (jordanShift (K := K) (k i)).comp (LinearMap.proj i))

/-- Coordinate formula for `prodJordanShift`. -/
lemma prodJordanShift_apply (k : ι → ℕ) (w : Π i : ι, JMod K (k i)) (i : ι) :
    prodJordanShift (K := K) k w i = jordanShift (K := K) (k i) (w i) := rfl

/-- The linear equivalence `V ≃ₗ[K] ∏ i, J_{k_i}` attached to a Jordan-chain
basis `b`: it sends a basis vector `b ⟨i, j⟩` to the `j`-th coordinate vector
in the `i`-th block. -/
noncomputable def jordanEquiv {k : ι → ℕ}
    (b : Module.Basis (Σ i : ι, Fin (k i)) K V) :
    V ≃ₗ[K] (Π i : ι, JMod K (k i)) :=
  (b.repr.trans (Finsupp.linearEquivFunOnFinite K K (Σ i : ι, Fin (k i)))).trans
    (LinearEquiv.piCurry K (fun (i : ι) (_ : Fin (k i)) => K))

/-- Coordinate formula for `jordanEquiv`: the `(i, j)` coordinate of the image
of `v` is the `b`-coordinate at `⟨i, j⟩`. -/
lemma jordanEquiv_coord {k : ι → ℕ}
    (b : Module.Basis (Σ i : ι, Fin (k i)) K V) (v : V) (i : ι) (j : Fin (k i)) :
    jordanEquiv (K := K) b v i j = b.repr v ⟨i, j⟩ := rfl

/-- The equivalence `jordanEquiv` intertwines `T` with the product Jordan
shift. -/
lemma jordanEquiv_commutes {T : V →ₗ[K] V} {k : ι → ℕ}
    {b : Module.Basis (Σ i : ι, Fin (k i)) K V}
    (hJ : JordanBasis (K := K) T k b) (v : V) :
    jordanEquiv (K := K) b (T v) =
      prodJordanShift (K := K) k (jordanEquiv (K := K) b v) := by
  funext i j
  rw [prodJordanShift_apply, jordanShift_apply (v := jordanEquiv (K := K) b v i)]
  rw [jordanEquiv_coord (b := b) (v := T v) (i := i) (j := j)]
  rw [← pow_one T, hJ.coeff_pow 1 v i j]
  rw [jordanEquiv_coord (b := b) (v := v) (i := i)
    (j := ⟨(j : ℕ) - 1, lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩)]
  by_cases hj : 1 ≤ (j : ℕ)
  · have hpos : 0 < (j : ℕ) := lt_of_lt_of_le Nat.zero_lt_one hj
    rw [dite_eq_left hpos, dite_eq_left hj]
  · have hnot : ¬ 0 < (j : ℕ) := fun h => hj (Nat.succ_le_of_lt h)
    rw [dite_eq_right hnot, dite_eq_right hj]

end JordanDecomposition

/-! ## Block lengths, dimension counts and the general defect formula -/

section JordanDefect

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
  {ι : Type*} [Fintype ι]
  {T : V →ₗ[K] V} {k : ι → ℕ} {b : Module.Basis (Σ i : ι, Fin (k i)) K V}

/-- A Jordan chain of a nilpotent operator `T` with `T^m = 0` has length at
most `m`: applying `T^m` to the bottom vector would otherwise produce a
non-zero basis vector. -/
lemma JordanBasis.length_le (hJ : JordanBasis (K := K) T k b)
    {m : ℕ} (hT : T ^ m = 0) (i : ι) : k i ≤ m := by
  by_contra h
  have hlt : m < k i := Nat.lt_of_not_le h
  have hpos : 1 ≤ k i := hJ.pos i
  let j0 : Fin (k i) := ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hpos⟩
  have hpow := hJ.pow_shift (K := K) m i j0
  have hcond : (j0 : ℕ) + m < k i := by
    change 0 + m < k i
    rw [Nat.zero_add]
    exact hlt
  rw [dite_eq_left hcond] at hpow
  have hT0 : (T ^ m) (b ⟨i, j0⟩) = 0 := by
    rw [hT]; exact LinearMap.zero_apply _
  rw [hT0] at hpow
  have hidx : (⟨i, ⟨(j0 : ℕ) + m, hcond⟩⟩ : Σ i : ι, Fin (k i)) = ⟨i, ⟨m, hlt⟩⟩ := by
    congr 1
    apply Fin.ext
    change 0 + m = m
    exact Nat.zero_add m
  have hne : b ⟨i, ⟨m, hlt⟩⟩ ≠ 0 := by
    intro h0
    have hc := congrArg (fun v => b.repr v ⟨i, ⟨m, hlt⟩⟩) h0
    rw [Module.Basis.repr_self, Finsupp.single_eq_same, map_zero] at hc
    exact one_ne_zero hc
  have hcontra : b ⟨i, ⟨(j0 : ℕ) + m, hcond⟩⟩ = 0 := hpow.symm
  rw [hidx] at hcontra
  exact hne hcontra

/-- Counting the allowed pairs for a general Jordan-chain basis: the number of
pairs `(a, (i, b))` with `a < m`, `b < k i` and `k i ≤ b + a` equals
`∑ i, k i (2m - k i - 1) / 2`. -/
lemma card_jordanAllowed {k : ι → ℕ} (m : ℕ) (hlen : ∀ i, k i ≤ m) :
    (Finset.univ.filter (fun p : Fin m × Σ i : ι, Fin (k i) =>
      k p.2.1 ≤ (p.2.2 : ℕ) + (p.1 : ℕ))).card
      = ∑ i : ι, k i * (2 * m - k i - 1) / 2 := by
  classical
  -- Regroup the pairs by their block index `i : ι`.
  let e : {p : Fin m × Σ i : ι, Fin (k i) //
        k p.2.1 ≤ (p.2.2 : ℕ) + (p.1 : ℕ)} ≃
      Σ i : ι, {q : Fin m × Fin (k i) // k i ≤ (q.2 : ℕ) + (q.1 : ℕ)} :=
    { toFun := fun p =>
        ⟨p.1.2.1, ⟨(p.1.1, p.1.2.2), p.2⟩⟩
      invFun := fun q => ⟨(q.2.1.1, ⟨q.1, q.2.1.2⟩), q.2.2⟩
      left_inv := by intro p; rfl
      right_inv := by intro q; rfl }
  rw [← Fintype.card_subtype (fun p : Fin m × Σ i : ι, Fin (k i) =>
      k p.2.1 ≤ (p.2.2 : ℕ) + (p.1 : ℕ))]
  rw [Fintype.card_congr e, Fintype.card_sigma]
  apply Finset.sum_congr rfl
  intro i _
  rw [Fintype.card_subtype]
  exact card_allowedFilter m (k i) (hlen i)

/-- The dimension of the zero-action span for a general Jordan-chain basis is
`∑ i, k i (2m - k i - 1) / 2`. -/
lemma finrank_zadZ_truncAction_eq_sum
    (hJ : JordanBasis (K := K) T k b) (m : ℕ) (hT : T ^ m = 0) :
    Module.finrank K (Zad.zadZ (truncAction (K := K) m T))
      = ∑ i : ι, k i * (2 * m - k i - 1) / 2 := by
  classical
  have hlen : ∀ i : ι, k i ≤ m := fun i => JordanBasis.length_le hJ hT i
  rw [hJ.zadZ_truncAction_eq_span (K := K) m hlen]
  let B := (truncBasis (K := K) m).tensorProduct b
  have hset : ((truncBasis (K := K) m).tensorProduct b) '' JordanAllowed m k =
      Set.range (fun p : {p : Fin m × Σ i : ι, Fin (k i) // p ∈ JordanAllowed m k} => B p.1) := by
    ext x
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨⟨p, hp⟩, rfl⟩
    · rintro ⟨p, rfl⟩
      exact ⟨p.1, p.2, rfl⟩
  rw [hset]
  have hlin : LinearIndependent K
      (fun p : {p : Fin m × Σ i : ι, Fin (k i) // p ∈ JordanAllowed m k} => B p.1) :=
    B.linearIndependent.comp Subtype.val Subtype.val_injective
  rw [finrank_span_eq_card hlin]
  have hcard : Fintype.card {p : Fin m × Σ i : ι, Fin (k i) // p ∈ JordanAllowed m k} =
      Fintype.card {p : Fin m × Σ i : ι, Fin (k i) //
        k p.2.1 ≤ (p.2.2 : ℕ) + (p.1 : ℕ)} := by
    apply Fintype.card_congr
    exact Equiv.refl _
  rw [hcard, Fintype.card_subtype]
  exact card_jordanAllowed m hlen

/-- General defect formula: for a nilpotent operator `T` with `T^m = 0` and a
Jordan-chain basis with block lengths `k i`, the defect of the truncated
polynomial action is `∑ i, binom(k i, 2)`. -/
theorem zadDefect_truncAction_eq_sum_choose [FiniteDimensional K V]
    (hJ : JordanBasis (K := K) T k b) {m : ℕ} (hm : 1 ≤ m) (hT : T ^ m = 0) :
    Zad.zadDefect (truncAction (K := K) m T) =
      ∑ i : ι, (Nat.choose (k i) 2 : ℤ) := by
  classical
  have hlen : ∀ i : ι, k i ≤ m := fun i => JordanBasis.length_le hJ hT i
  -- The dimension of `V` is the total number of basis vectors in the blocks.
  have hfinV : Module.finrank K V = ∑ i : ι, k i := by
    rw [Module.finrank_eq_card_basis b]
    simp only [Fintype.card_sigma, Fintype.card_fin]
  unfold Zad.zadDefect
  rw [finrank_zadK_truncAction (K := K) (V := V) m hm T, hfinV,
      finrank_zadZ_truncAction_eq_sum (K := K) (V := V) hJ m hT]
  -- Distribute the product over the sum and cast to `ℤ` termwise.
  have hsum1 : ((m - 1) * ∑ i : ι, k i : ℕ) = ∑ i : ι, (m - 1) * k i := by
    rw [Finset.mul_sum]
  rw [hsum1, Nat.cast_sum, Nat.cast_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have hper := choose_plus_allowed m (k i) (hJ.pos i) (hlen i)
  have hcast := congrArg (Nat.cast (R := ℤ)) hper
  push_cast at hcast ⊢
  linarith

/-- If `T = 0`, every Jordan block of a Jordan-chain basis has length `1`. -/
lemma JordanBasis.length_eq_one_of_eq_zero (hJ : JordanBasis (K := K) T k b)
    (hT : T = 0) (i : ι) : k i = 1 := by
  have hpos := hJ.pos i
  apply le_antisymm ?_ hpos
  by_contra h
  have hlt : 1 < k i := Nat.lt_of_not_le h
  let j0 : Fin (k i) := ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hpos⟩
  have hcond : (j0 : ℕ) + 1 < k i := by
    change 0 + 1 < k i
    rw [Nat.zero_add]
    exact hlt
  have hval : T (b ⟨i, j0⟩) = b ⟨i, ⟨(j0 : ℕ) + 1, hcond⟩⟩ := by
    rw [hJ.shift i j0, dite_eq_left hcond]
  rw [hT, LinearMap.zero_apply] at hval
  have hidx : (⟨i, ⟨(j0 : ℕ) + 1, hcond⟩⟩ : Σ i : ι, Fin (k i)) = ⟨i, ⟨1, hlt⟩⟩ := by
    congr 1
  have hcontra : b ⟨i, ⟨(j0 : ℕ) + 1, hcond⟩⟩ = 0 := hval.symm
  rw [hidx] at hcontra
  have hne : b ⟨i, ⟨1, hlt⟩⟩ ≠ 0 := by
    intro h0
    have hc := congrArg (fun v => b.repr v ⟨i, ⟨1, hlt⟩⟩) h0
    rw [Module.Basis.repr_self, Finsupp.single_eq_same, map_zero] at hc
    exact one_ne_zero hc
  exact hne hcontra

/-- Corollary `cor:truncated-modules`, zero-action-determined criterion: a
finite-dimensional `K[t]/(t^m)`-module (encoded by `T` with `T^m = 0`) is zero
action determined if and only if `T = 0`, i.e. `tV = 0`. -/
theorem isZAD_truncAction_iff [FiniteDimensional K V]
    {T : V →ₗ[K] V} {m : ℕ} (hm : 1 ≤ m) (hT : T ^ m = 0) :
    Zad.IsZAD (truncAction (K := K) m T) ↔ T = 0 := by
  constructor
  · -- If the module is zad, its defect vanishes; the defect is a sum of
    -- non-negative terms `binom(k_i, 2)`, so every block has length `1`.
    intro hZ
    have hdef0 : Zad.zadDefect (truncAction (K := K) m T) = 0 :=
      (Zad.zadDefect_eq_zero_iff (truncAction (K := K) m T)).mpr hZ
    obtain ⟨ι, hfin, k, b, hJ⟩ := exists_jordanBasis (K := K) T m hT
    letI : Fintype ι := hfin
    rw [zadDefect_truncAction_eq_sum_choose (K := K) (V := V) hJ hm hT] at hdef0
    have hterm : ∀ i ∈ (Finset.univ : Finset ι), Nat.choose (k i) 2 = 0 := by
      intro i hi
      have hnonneg : ∀ j ∈ (Finset.univ : Finset ι),
          (0 : ℤ) ≤ (Nat.choose (k j) 2 : ℤ) := by
        intro j _
        exact_mod_cast Nat.zero_le (Nat.choose (k j) 2)
      have hsumzero := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hdef0
      have hzi := hsumzero i hi
      exact_mod_cast hzi
    have hk1 : ∀ i : ι, k i = 1 := by
      intro i
      have hch := hterm i (Finset.mem_univ i)
      have hlt2 : k i < 2 := (Nat.choose_eq_zero_iff).mp hch
      have hle1 : k i ≤ 1 := Nat.lt_succ_iff.mp hlt2
      exact le_antisymm hle1 (hJ.pos i)
    -- All blocks have length one, so `T` kills every Jordan-basis vector.
    apply b.ext
    intro p
    rcases p with ⟨i, j⟩
    have hk := hk1 i
    have hj0 : (j : ℕ) = 0 := by
      have hlt : (j : ℕ) < k i := j.isLt
      have hle : k i ≤ 1 := le_of_eq hk
      exact Nat.lt_one_iff.mp (lt_of_lt_of_le hlt hle)
    have hnot : ¬ ((j : ℕ) + 1 < k i) := by
      intro hcon
      have hle : k i ≤ 1 := le_of_eq hk
      have hlt1 : (j : ℕ) + 1 < 1 := lt_of_lt_of_le hcon hle
      have hge1 : 1 ≤ (j : ℕ) + 1 := Nat.succ_le_succ (Nat.zero_le (j : ℕ))
      exact (Nat.not_lt_of_ge hge1) hlt1
    have hshift := hJ.shift i j
    rw [dite_eq_right hnot] at hshift
    rw [LinearMap.zero_apply]
    exact hshift
  · -- Conversely, when `T = 0` all blocks have length one and the defect is 0.
    intro hT0
    subst hT0
    have hzero_pow : (0 : V →ₗ[K] V) ^ m = 0 :=
      zero_pow (Nat.pos_iff_ne_zero.mp hm)
    obtain ⟨ι, hfin, k, b, hJ⟩ :=
      exists_jordanBasis (K := K) (0 : V →ₗ[K] V) 1 (pow_one 0)
    letI : Fintype ι := hfin
    have hk1 : ∀ i : ι, k i = 1 := fun i =>
      JordanBasis.length_eq_one_of_eq_zero hJ rfl i
    have hdef0 : Zad.zadDefect (truncAction (K := K) m (0 : V →ₗ[K] V)) = 0 := by
      rw [zadDefect_truncAction_eq_sum_choose (K := K) (V := V) hJ hm hzero_pow]
      apply Finset.sum_eq_zero
      intro i _
      rw [hk1 i]
      have hch : Nat.choose 1 2 = 0 := Nat.choose_eq_zero_of_lt (by norm_num)
      rw [hch]
      norm_num
    exact (Zad.zadDefect_eq_zero_iff (truncAction (K := K) m (0 : V →ₗ[K] V))).mp hdef0

/-- Existence of the Jordan-block decomposition: every finite-dimensional
endomorphism `T` over `K` with `T^m = 0` is equivalent to the product of the
Jordan shifts on blocks `J_{k_i}` with `1 ≤ k_i ≤ m`. -/
theorem exists_jordanDecomposition [FiniteDimensional K V]
    (T : V →ₗ[K] V) (m : ℕ) (hT : T ^ m = 0) :
    ∃ (ι : Type) (_ : Fintype ι) (k : ι → ℕ)
      (e : V ≃ₗ[K] (Π i : ι, JMod K (k i))),
      (∀ i, 1 ≤ k i) ∧ (∀ i, k i ≤ m) ∧
      (∀ v : V, e (T v) = prodJordanShift (K := K) k (e v)) := by
  obtain ⟨ι, hfin, k, b, hJ⟩ := exists_jordanBasis (K := K) T m hT
  letI : Fintype ι := hfin
  exact ⟨ι, hfin, k, jordanEquiv (K := K) b, hJ.pos,
    fun i => JordanBasis.length_le hJ hT i, fun v => jordanEquiv_commutes hJ v⟩

end JordanDefect


/-! ## Module-level form: actual modules over `TruncAlg K m` -/

section ModuleLevel

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- The action of `t = root` in `TruncAlg K m = K[t]/(t^m)` as a `K`-linear
endomorphism of an `A_m`-module `V`. -/
noncomputable def truncRootEnd (m : ℕ) [Module (TruncAlg K m) V]
    [IsScalarTower K (TruncAlg K m) V] : V →ₗ[K] V :=
  Zad.moduleAct K (TruncAlg K m) V
    (AdjoinRoot.root ((Polynomial.X : Polynomial K) ^ m))

/-- The `i`-th power of the root action is the action of `t^i`. -/
lemma truncRootEnd_pow_apply (m : ℕ) [Module (TruncAlg K m) V]
    [IsScalarTower K (TruncAlg K m) V] (i : ℕ) (v : V) :
    (truncRootEnd (K := K) (V := V) m ^ i) v =
      (AdjoinRoot.root ((Polynomial.X : Polynomial K) ^ m) ^ i) • v := by
  induction i with
  | zero =>
      rw [pow_zero, one_apply_eq_self, pow_zero, one_smul]
  | succ i ih =>
      rw [pow_succ', mul_apply_eq_comp, ih]
      rw [truncRootEnd, Zad.moduleAct_apply]
      rw [← mul_smul, pow_succ']

/-- The root action is nilpotent of order `m`. -/
lemma truncRootEnd_pow_eq_zero (m : ℕ) [Module (TruncAlg K m) V]
    [IsScalarTower K (TruncAlg K m) V] :
    truncRootEnd (K := K) (V := V) m ^ m = 0 := by
  apply LinearMap.ext
  intro v
  rw [truncRootEnd_pow_apply, root_pow_m, zero_smul]
  rfl

/-- The `A_m`-module action of an actual module `V` over `TruncAlg K m`
coincides with the operator action `truncAction m T` attached to its root
action `T`. -/
lemma moduleAct_eq_truncAction (m : ℕ) [Module (TruncAlg K m) V]
    [IsScalarTower K (TruncAlg K m) V] :
    Zad.moduleAct K (TruncAlg K m) V =
      truncAction (K := K) m (truncRootEnd (K := K) (V := V) m) := by
  ext a v
  rw [Zad.moduleAct_apply, truncAction_apply_expand]
  calc a • v =
        (∑ i : Fin m, truncCoeff m a i • truncBasis (K := K) m i) • v := by
          rw [trunc_sum_repr]
    _ = ∑ i : Fin m, (truncCoeff m a i • truncBasis (K := K) m i) • v := by
          rw [Finset.sum_smul]
    _ = ∑ i : Fin m, truncCoeff m a i • (truncBasis (K := K) m i • v) := by
          apply Finset.sum_congr rfl
          intro i _
          rw [smul_assoc]
    _ = ∑ i : Fin m,
          truncCoeff m a i •
            (truncRootEnd (K := K) (V := V) m ^ (i : ℕ)) v := by
          apply Finset.sum_congr rfl
          intro i _
          rw [truncBasis_apply, ← truncRootEnd_pow_apply (K := K) (V := V) m (i : ℕ) v]

/-- A `K`-linear equivalence coming from a Jordan-chain basis intertwines all
powers of `T` with the corresponding powers of the product Jordan shift. -/
lemma jordanEquiv_pow_apply {ι : Type*} [Fintype ι]
    {T : V →ₗ[K] V} {k : ι → ℕ}
    {b : Module.Basis (Σ i : ι, Fin (k i)) K V}
    (hJ : JordanBasis (K := K) T k b) (n : ℕ) (v : V) :
    jordanEquiv (K := K) b ((T ^ n) v) =
      (prodJordanShift (K := K) k ^ n) (jordanEquiv (K := K) b v) := by
  induction n with
  | zero =>
      rw [pow_zero, one_apply_eq_self, pow_zero, one_apply_eq_self]
  | succ n ih =>
      rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp]
      rw [jordanEquiv_commutes hJ, ih]

/-- A `K`-linear equivalence coming from a Jordan-chain basis intertwines the
truncated polynomial action of `T` with the action of the product Jordan
shift. -/
lemma jordanEquiv_truncAction {ι : Type*} [Fintype ι]
    {T : V →ₗ[K] V} {k : ι → ℕ}
    {b : Module.Basis (Σ i : ι, Fin (k i)) K V}
    (hJ : JordanBasis (K := K) T k b)
    (m : ℕ) (a : TruncAlg K m) (v : V) :
    jordanEquiv (K := K) b (truncAction (K := K) m T a v) =
      truncAction (K := K) m (prodJordanShift (K := K) k) a
        (jordanEquiv (K := K) b v) := by
  rw [truncAction_apply_expand, truncAction_apply_expand]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul, jordanEquiv_pow_apply hJ]

/-- Coordinate formula for powers of the product Jordan shift: on each block
it is the corresponding power of the standard Jordan shift. -/
lemma prodJordanShift_pow_apply {ι : Type*} [Fintype ι] (k : ι → ℕ) (n : ℕ)
    (w : Π i : ι, JMod K (k i)) (i : ι) :
    ((prodJordanShift (K := K) k ^ n) w) i =
      (jordanShift (K := K) (k i) ^ n) (w i) := by
  induction n with
  | zero =>
      rw [pow_zero, one_apply_eq_self, pow_zero, one_apply_eq_self]
  | succ n ih =>
      rw [pow_succ', mul_apply_eq_comp, pow_succ', mul_apply_eq_comp]
      rw [prodJordanShift_apply, ih]

/-- The truncated action on a product of Jordan blocks is the componentwise
truncated action `truncActionJ m (k i)` on each block `J_{k_i}`. -/
lemma truncAction_prodJordanShift_apply {ι : Type*} [Fintype ι] (k : ι → ℕ)
    (m : ℕ) (a : TruncAlg K m) (w : Π i : ι, JMod K (k i)) (i : ι) :
    truncAction (K := K) m (prodJordanShift (K := K) k) a w i =
      truncActionJ (K := K) m (k i) a (w i) := by
  rw [truncAction_apply_expand, truncActionJ, truncAction_apply_expand]
  rw [Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro n _
  rw [Pi.smul_apply, prodJordanShift_pow_apply]

/-- Module-level form of `cor:truncated-modules`: an actual finite-dimensional
module over `TruncAlg K m` is zero action determined iff its root action
vanishes (equivalently `tV = 0`). -/
theorem isZADModule_truncAlg_iff [FiniteDimensional K V] (m : ℕ) (hm : 1 ≤ m)
    [Module (TruncAlg K m) V] [IsScalarTower K (TruncAlg K m) V] :
    Zad.IsZADModule K (TruncAlg K m) V ↔
      truncRootEnd (K := K) (V := V) m = 0 := by
  show Zad.IsZAD (Zad.moduleAct K (TruncAlg K m) V) ↔ _
  rw [moduleAct_eq_truncAction]
  exact isZAD_truncAction_iff hm (truncRootEnd_pow_eq_zero m)

/-- Module-level defect formula: for an actual finite-dimensional
`TruncAlg K m`-module `V` with root action `T` and Jordan block lengths
`k_i`, `δ(A_m, V) = ∑ binom(k_i, 2)`. -/
theorem zadDefect_moduleAct_truncAlg_eq_sum_choose [FiniteDimensional K V]
    (m : ℕ) (hm : 1 ≤ m) [Module (TruncAlg K m) V]
    [IsScalarTower K (TruncAlg K m) V]
    {ι : Type*} [Fintype ι] {k : ι → ℕ}
    {b : Module.Basis (Σ i : ι, Fin (k i)) K V}
    (hJ : JordanBasis (K := K) (truncRootEnd (K := K) (V := V) m) k b) :
    Zad.zadDefect (Zad.moduleAct K (TruncAlg K m) V) =
      ∑ i : ι, (Nat.choose (k i) 2 : ℤ) := by
  rw [moduleAct_eq_truncAction]
  exact zadDefect_truncAction_eq_sum_choose hJ hm (truncRootEnd_pow_eq_zero m)

/-- Module-level Jordan decomposition: every finite-dimensional module `V`
over `A_m = TruncAlg K m` is equivalent, as a module, to a product of cyclic
Jordan blocks `J_{k_i}` with `1 ≤ k_i ≤ m`; the action on the `i`-th block is
the standard quotient action `truncActionJ m (k i)` on `J_{k_i}`. -/
theorem exists_jordanDecomposition_module [FiniteDimensional K V]
    (m : ℕ) [Module (TruncAlg K m) V] [IsScalarTower K (TruncAlg K m) V] :
    ∃ (ι : Type) (_ : Fintype ι) (k : ι → ℕ)
      (e : V ≃ₗ[K] (Π i : ι, JMod K (k i))),
      (∀ i, 1 ≤ k i) ∧ (∀ i, k i ≤ m) ∧
      (∀ a : TruncAlg K m, ∀ v : V, ∀ i : ι,
        e (a • v) i =
          truncActionJ (K := K) m (k i) a (e v i)) := by
  obtain ⟨ι, hfin, k, b, hJ⟩ :=
    exists_jordanBasis (K := K) (truncRootEnd (K := K) (V := V) m) m
      (truncRootEnd_pow_eq_zero m)
  letI : Fintype ι := hfin
  refine ⟨ι, hfin, k, jordanEquiv (K := K) b, hJ.pos,
    fun i => JordanBasis.length_le hJ (truncRootEnd_pow_eq_zero m) i, ?_⟩
  intro a v i
  rw [← Zad.moduleAct_apply (K := K) (A := TruncAlg K m) (V := V) a v,
    moduleAct_eq_truncAction]
  rw [jordanEquiv_truncAction hJ m a v]
  exact truncAction_prodJordanShift_apply (K := K) k m a
    (jordanEquiv (K := K) b v) i

end ModuleLevel

end ZadTruncated

namespace PaperZadModules

/-- Theorem `thm:truncated-modules`, general Jordan-block decomposition:
every finite-dimensional `K[t]/(t^m)`-module (encoded by its `t`-action `T`
with `T^m = 0`) is isomorphic to a direct sum of cyclic blocks `J_{k_i}` with
`1 ≤ k_i ≤ m`. -/
theorem paper_thm_truncated_modules_jordan_decomposition
    {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (T : V →ₗ[K] V) (m : ℕ) (hT : T ^ m = 0) :
    ∃ (ι : Type) (_ : Fintype ι) (k : ι → ℕ)
      (e : V ≃ₗ[K] (Π i : ι, ZadTruncated.JMod K (k i))),
      (∀ i, 1 ≤ k i) ∧ (∀ i, k i ≤ m) ∧
      (∀ v : V, e (T v) = ZadTruncated.prodJordanShift (K := K) k (e v)) :=
  ZadTruncated.exists_jordanDecomposition T m hT

/-- Corollary `cor:truncated-modules`, defect formula for a general
finite-dimensional `A_m`-module with Jordan block lengths `k_i`:
`δ(A_m, V) = ∑ binom(k_i, 2)`. -/
theorem paper_cor_truncated_modules_defect
    {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {ι : Type*} [Fintype ι] {T : V →ₗ[K] V} {k : ι → ℕ}
    {b : Module.Basis (Σ i : ι, Fin (k i)) K V}
    (hJ : ZadTruncated.JordanBasis (K := K) T k b) (m : ℕ) (hm : 1 ≤ m)
    (hT : T ^ m = 0) :
    Zad.zadDefect (ZadTruncated.truncAction (K := K) m T) =
      ∑ i : ι, (Nat.choose (k i) 2 : ℤ) :=
  ZadTruncated.zadDefect_truncAction_eq_sum_choose hJ hm hT

/-- Corollary `cor:truncated-modules`, zero-action-determined criterion for a
general finite-dimensional `A_m`-module (encoded by its `t`-action `T`):
it is zero action determined if and only if `T = 0`, i.e. `tV = 0`. -/
theorem paper_cor_truncated_modules_zad_iff
    {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (T : V →ₗ[K] V) (m : ℕ) (hm : 1 ≤ m) (hT : T ^ m = 0) :
    Zad.IsZAD (ZadTruncated.truncAction (K := K) m T) ↔ T = 0 :=
  ZadTruncated.isZAD_truncAction_iff hm hT


/-- Module-level form of Corollary `cor:truncated-modules`: a finite-dimensional
module over `TruncAlg K m` is zero action determined iff its root action is
zero. -/
theorem paper_cor_truncated_modules_zad_module_iff
    {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (m : ℕ) (hm : 1 ≤ m) [Module (ZadTruncated.TruncAlg K m) V]
    [IsScalarTower K (ZadTruncated.TruncAlg K m) V] :
    Zad.IsZADModule K (ZadTruncated.TruncAlg K m) V ↔
      ZadTruncated.truncRootEnd (K := K) (V := V) m = 0 :=
  ZadTruncated.isZADModule_truncAlg_iff m hm

/-- Module-level defect formula of Corollary `cor:truncated-modules`. -/
theorem paper_cor_truncated_modules_defect_module
    {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (m : ℕ) (hm : 1 ≤ m) [Module (ZadTruncated.TruncAlg K m) V]
    [IsScalarTower K (ZadTruncated.TruncAlg K m) V]
    {ι : Type*} [Fintype ι] {k : ι → ℕ}
    {b : Module.Basis (Σ i : ι, Fin (k i)) K V}
    (hJ : ZadTruncated.JordanBasis (K := K)
      (ZadTruncated.truncRootEnd (K := K) (V := V) m) k b) :
    Zad.zadDefect (Zad.moduleAct K (ZadTruncated.TruncAlg K m) V) =
      ∑ i : ι, (Nat.choose (k i) 2 : ℤ) :=
  ZadTruncated.zadDefect_moduleAct_truncAlg_eq_sum_choose m hm hJ

/-- Module-level Jordan-block decomposition of Theorem `thm:truncated-modules`:
every finite-dimensional module over `TruncAlg K m` is equivalent to a direct
sum of cyclic Jordan blocks `J_{k_i}` with `1 ≤ k_i ≤ m`. -/
theorem paper_thm_truncated_modules_jordan_decomposition_module
    {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (m : ℕ) [Module (ZadTruncated.TruncAlg K m) V]
    [IsScalarTower K (ZadTruncated.TruncAlg K m) V] :
    ∃ (ι : Type) (_ : Fintype ι) (k : ι → ℕ)
      (e : V ≃ₗ[K] (Π i : ι, ZadTruncated.JMod K (k i))),
      (∀ i, 1 ≤ k i) ∧ (∀ i, k i ≤ m) ∧
      (∀ a : ZadTruncated.TruncAlg K m, ∀ v : V, ∀ i : ι,
        e (a • v) i =
          ZadTruncated.truncActionJ (K := K) m (k i) a (e v i)) :=
  ZadTruncated.exists_jordanDecomposition_module m

end PaperZadModules
end Zpd