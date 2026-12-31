module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.stack_div
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.div_height_support
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.point_height_substack
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.stack_div_eq_nfd_of_anchor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_fiber_degree_off_generic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.cycle_basis_t0
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.cycle_pushforward_single_spec
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_pushforward_proper

@[expose] public section

open AlgebraicGeometry TauCeti.AlgebraicGeometry Order

namespace HodgeAtoms.Stack

universe u

/-- The principal divisor has finite support. -/
@[blueprint "stack_div_support_finite"]
theorem div_support_finite {K : Type u} [Field K]
    (X : StackOver (Spec (CommRingCat.of K)))
    (hX : IsDeligneMumford X.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack X ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (k : ℤ) (ξ : StackPoints X.X)
    (hξ : ∃ m : ℕ, @height _ (specializationPreorder (StackPoints X.X)) ξ = m ∧
      (m : ℤ) = k + 1)
    (f : (functionField X.X ξ)ˣ) :
    Set.Finite (Function.support (div X.X ξ f)) := by
  classical
  by_cases hk : 0 ≤ k
  · obtain ⟨W, U₀, t₀, hW, ht₀, hts₀, hξ_cl⟩ :=
      (pointHeight_iff_substackDimension X hX (k + 1) ξ).1 hξ
    let a := (coarseGenericFunctionField X W ξ ⟨U₀, t₀, ht₀, hts₀, hξ_cl⟩).exists.choose
    let g : (substackFunctionField X W)ˣ := Units.map a.symm.toMonoidHom f
    have hfg : Units.map a.toMonoidHom g = f := by
      ext
      simp [g]
    let ν := Classical.choice (IntegralSubstack.dmStackNormalization_exists K X W)
    let hS_stack : IsDeligneMumford ν.source.X ∧
        dmFiniteTypeProperStacks.IsSeparatedStack ν.source ∧
        dmFiniteTypeProperStacks.IsFiniteTypeStack ν.source :=
      ⟨ν.sourceWhole.isDeligneMumford, ν.sourceWhole.isSeparated, ν.sourceWhole.isFiniteType⟩
    let p : StackOver.Hom ν.source X :=
      (show ν.source.toOver ⟶ X.toOver from
        CategoryTheory.CategoryStruct.comp ν.nu (ClosedSubstack.inclusionOver X W.W))
    have hp : IsProperMorphismDMStacks hS_stack hX p :=
      normalization_pushforward_proper X W ν
    let z := IntegralSubstack.principalDivisor K X k W hW ν g
    have hD_fin : ∀ D : {W : IntegralSubstack.IntegralClosedSubstack ν.source //
        W.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k},
        Set.Finite {η : StackPoints X.X |
          ∃ (_hη : ∃ m : ℕ, @height _ (specializationPreorder (StackPoints X.X)) η = m ∧
              (m : ℤ) = k)
            (F : Type u) (hF : Field F)
            (r : StackInGroupoids.Hom (schemeStack (Spec (CommRingCat.of F))) X.X),
            StackPoints.ofScheme r (IsLocalRing.closedPoint F) = η ∧
            @finitePointFiberDegree F hF _ _
              ((ClosedSubstack.inclusionOver ν.source D.1.W).left.vcomp p.left) r ≠ 0} := by
      intro D
      obtain ⟨V, q, d, hq, hfac, hdense, -, -, -⟩ :=
        cyclePushforward_single_spec hS_stack hX p hp k D
      obtain ⟨U, t, ht, hts⟩ := V.etaleAtlas_exists
      refine Set.Subsingleton.finite ?_
      intro η₁ hη₁ η₂ hη₂
      rcases hη₁ with ⟨h1h, F₁, hF₁, r₁, hr₁, hdeg₁⟩
      rcases hη₂ with ⟨h2h, F₂, hF₂, r₂, hr₂, hdeg₂⟩
      let _ : Field F₁ := hF₁
      let _ : Field F₂ := hF₂
      have hc₁ : closure {η₁} =
          Set.range (StackPoints.ofScheme (t.vcomp (ClosedSubstack.inclusionOver X V.W).left)) := by
        by_contra hne
        exact hdeg₁ (finitePointFiberDegree_eq_zero_off_generic p D.1 V q hq hfac hdense k D.2
          U t ht hts F₁ r₁ (by rwa [hr₁]) (fun h => hne (by simpa [hr₁] using h.2)))
      have hc₂ : closure {η₂} =
          Set.range (StackPoints.ofScheme (t.vcomp (ClosedSubstack.inclusionOver X V.W).left)) := by
        by_contra hne
        exact hdeg₂ (finitePointFiberDegree_eq_zero_off_generic p D.1 V q hq hfac hdense k D.2
          U t ht hts F₂ r₂ (by rwa [hr₂]) (fun h => hne (by simpa [hr₂] using h.2)))
      exact rationalCycleBasisT0 X hX η₂ η₁ (hc₁.trans hc₂.symm)
    refine (z.support.finite_toSet.biUnion fun D _ => hD_fin D).subset ?_
    intro η hηne
    simp only [Function.mem_support, ne_eq] at hηne
    have hη := div_height_support X hX k ξ hξ f η hηne
    obtain ⟨F, hF, r₀, hr₀, hdiv⟩ :=
      stack_div_eq_nfd_of_anchor X hX k hk W hW U₀ t₀ ht₀ hts₀ ξ hξ_cl g η hη
    rw [hfg] at hdiv
    have hsum_ne : (∑ D ∈ z.support, (@finitePointFiberDegree F hF _ _
        ((ClosedSubstack.inclusionOver ν.source D.1.W).left.vcomp p.left) r₀ : ℚ) * z D) ≠ 0 := by
      rw [← hdiv]
      exact_mod_cast hηne
    obtain ⟨D, hDmem, hDne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum_ne
    refine Set.mem_iUnion₂.2 ⟨D, hDmem, hη, F, hF, r₀, hr₀, ?_⟩
    intro h0
    exact hDne (by simp [h0])
  · have hzero : Function.support (div X.X ξ f) = ∅ := by
      ext η
      simp only [Function.mem_support, ne_eq, Set.mem_empty_iff_false, iff_false, not_not]
      by_contra hne
      obtain ⟨m, -, hm⟩ := div_height_support X hX k ξ hξ f η hne
      omega
    rw [hzero]
    exact Set.finite_empty

end HodgeAtoms.Stack
