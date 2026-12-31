module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.rational_equivalence_subspace
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.closed_substack_open_complement
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks
public import HodgeAtoms.Nodes.«def».stack_layer.users.flat_pullback.native_flat_morphism_public.IsFlatMorphismDMStacks
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.pure_relative_dimension
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.localization_exact_surjective_exact
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends_public.cyclePushforward_preservesRationalEquivalence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.cycle_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.dimension_over_field
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.inverse_image_components_finite
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.preserves_rat_equiv

public noncomputable section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Abstract Chow localization glue for vanishing of fundamental classes: if every
integral closed substack of dimension `k` is rationally trivial on a closed substack
`Z` and on its open complement `U`, then the same holds on `X`. See the node sketch. -/
@[blueprint "vector_bundle_below_rank_cycle_trivial_bundle.localization.glue_abstract"]
theorem localizationGlueVanishingSingles
    {K : Type u} [Field K] (X : StackOver (Spec (CommRingCat.of K)))
    (Z₀ : ClosedSubstack X.X)
    (hX : IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧
        dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (hZ : IsDeligneMumford (Z₀.toStackOver X).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack (Z₀.toStackOver X) ∧
        dmFiniteTypeProperStacks.IsFiniteTypeStack (Z₀.toStackOver X))
    (hU : IsDeligneMumford (Z₀.openComplement X).1.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack (Z₀.openComplement X).1 ∧
        dmFiniteTypeProperStacks.IsFiniteTypeStack (Z₀.openComplement X).1)
    (hi : IsProperMorphismDMStacks hZ hX (Z₀.inclusionOver X))
    (hj : IsFlatMorphismDMStacks (Z₀.openComplement X).2.left)
    (hjdim : IsPureRelativeDimensionDMStacks (Z₀.openComplement X).2.left 0)
    (k : ℤ) (hk : 0 ≤ k)
    (hZvan : ∀ W : {W : IntegralSubstack.IntegralClosedSubstack (Z₀.toStackOver X) //
        W.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k},
      Finsupp.single W (1 : ℚ) ∈ rationalEquivalenceSubspace K (Z₀.toStackOver X) hZ k)
    (hUvan : ∀ W : {W : IntegralSubstack.IntegralClosedSubstack (Z₀.openComplement X).1 //
        W.dimension = WithBot.some (Int.toNat (k + ((0 : ℕ) : ℤ)) : ℕ∞) ∧
          0 ≤ k + ((0 : ℕ) : ℤ)},
      Finsupp.single W (1 : ℚ) ∈
        rationalEquivalenceSubspace K (Z₀.openComplement X).1 hU (k + ((0 : ℕ) : ℤ))) :
    ∀ W : {W : IntegralSubstack.IntegralClosedSubstack X //
        W.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k},
      Finsupp.single W (1 : ℚ) ∈ rationalEquivalenceSubspace K X hX k := by
  intro W
  have hdesc := cyclePushforward_preservesRationalEquivalence K k hZ hX
    (Z₀.inclusionOver X) hi
  -- the cycle-level restriction of `[W]` to `U` is rationally trivial on `U`
  have hUmem : flatPullbackCycleMap hU hX (Z₀.openComplement X).2 hj 0 hjdim
        (flat_pullback_dimension_over_field K hU hX (Z₀.openComplement X).2 hj 0 hjdim) k
        (Finsupp.single W 1) ∈
      rationalEquivalenceSubspace K (Z₀.openComplement X).1 hU (k + ((0 : ℕ) : ℤ)) := by
    rw [flatPullbackCycleMap_apply hU hX (Z₀.openComplement X).2 hj 0 hjdim
      (flat_pullback_dimension_over_field K hU hX (Z₀.openComplement X).2 hj 0 hjdim) k]
    simp only [Finsupp.linearCombination_single, one_smul]
    haveI := inverse_image_components_finite hU hX (Z₀.openComplement X).2 hj W.1
    haveI : Fintype {Z : IntegralSubstack.IntegralClosedSubstack (Z₀.openComplement X).1 //
        IsInverseImageComponent (Z₀.openComplement X).2 W.1 Z} := Fintype.ofFinite _
    rw [flatPullbackBasisCycle_apply hU hX (Z₀.openComplement X).2 hj 0 hjdim k W.1
      W.2.1 W.2.2 (flat_pullback_dimension_over_field K hU hX (Z₀.openComplement X).2 hj 0
        hjdim k W.1 W.2.1 W.2.2)]
    apply sum_mem
    intro Z _
    rw [← Finsupp.smul_single_one]
    exact Submodule.smul_mem _ _ (hUvan ⟨Z.1,
      flat_pullback_dimension_over_field K hU hX (Z₀.openComplement X).2 hj 0 hjdim k W.1
        W.2.1 W.2.2 Z.1 Z.2,
      by omega⟩)
  -- hence the class of `[W]` restricts to zero on `U`
  have hclass0 : FlatPullback K hU hX (Z₀.openComplement X).2 hj 0 hjdim k
      ((rationalEquivalenceSubspace K X hX k).mkQ (Finsupp.single W 1)) = 0 := by
    rw [FlatPullback_mkQ]
    have hq := LinearMap.congr_fun
      (Submodule.mapQ_mkQ (rationalEquivalenceSubspace K X hX k)
        (rationalEquivalenceSubspace K (Z₀.openComplement X).1 hU (k + ((0 : ℕ) : ℤ)))
        (flatPullbackCycleMap hU hX (Z₀.openComplement X).2 hj 0 hjdim
          (flat_pullback_dimension_over_field K hU hX (Z₀.openComplement X).2 hj 0 hjdim) k)
        (h := flat_pullback_preserves_rat_equiv K hU hX (Z₀.openComplement X).2 hj 0 hjdim k))
      (Finsupp.single W 1)
    rw [LinearMap.comp_apply, LinearMap.comp_apply] at hq
    rw [hq]
    have hmem : flatPullbackCycleMap hU hX (Z₀.openComplement X).2 hj 0 hjdim
          (flat_pullback_dimension_over_field K hU hX (Z₀.openComplement X).2 hj 0 hjdim) k
          (Finsupp.single W 1) ∈
        LinearMap.ker (rationalEquivalenceSubspace K (Z₀.openComplement X).1 hU
          (k + ((0 : ℕ) : ℤ))).mkQ := by
      rw [Submodule.ker_mkQ]
      exact hUmem
    exact LinearMap.mem_ker.mp hmem
  have hcast0 : ∀ (d d' : ℤ) (h : d = d')
      (F : (rationalCycleGroupDMStack X hX.1 hX.2.1 hX.2.2 k ⧸
          rationalEquivalenceSubspace K X hX k) →ₗ[ℚ]
        (rationalCycleGroupDMStack (Z₀.openComplement X).1 hU.1 hU.2.1 hU.2.2 d ⧸
          rationalEquivalenceSubspace K (Z₀.openComplement X).1 hU d))
      (y : rationalCycleGroupDMStack X hX.1 hX.2.1 hX.2.2 k ⧸
        rationalEquivalenceSubspace K X hX k),
      F y = 0 → cast (congrArg (fun e => (rationalCycleGroupDMStack X hX.1 hX.2.1 hX.2.2 k ⧸
          rationalEquivalenceSubspace K X hX k) →ₗ[ℚ]
        (rationalCycleGroupDMStack (Z₀.openComplement X).1 hU.1 hU.2.1 hU.2.2 e ⧸
          rationalEquivalenceSubspace K (Z₀.openComplement X).1 hU e)) h) F y = 0 := by
    intro d d' h F y hy
    cases h
    exact hy
  obtain ⟨aq, haq⟩ := chowLocalizationExactQuotient X Z₀ hX hZ hU hi hj hjdim k hdesc
    ((rationalEquivalenceSubspace K X hX k).mkQ (Finsupp.single W 1))
    (hcast0 (k + ((0 : ℕ) : ℤ)) k (Int.add_zero k) _ _ hclass0)
  obtain ⟨a, rfl⟩ := (rationalEquivalenceSubspace K (Z₀.toStackOver X) hZ k).mkQ_surjective aq
  -- `a` is a combination of dimension-`k` integral cycles on `Z`, hence rationally trivial
  have haR : a ∈ rationalEquivalenceSubspace K (Z₀.toStackOver X) hZ k := by
    have hsum : (∑ W' ∈ a.support, (a W') • Finsupp.single W' (1 : ℚ)) = a := by
      have h1 : (∑ W' ∈ a.support, (a W') • Finsupp.single W' (1 : ℚ)) =
          a.sum (fun W' c => Finsupp.single W' c) := by
        show (∑ W' ∈ a.support, (a W') • Finsupp.single W' (1 : ℚ)) =
          ∑ W' ∈ a.support, (fun W' c => Finsupp.single W' c) W' (a W')
        refine Finset.sum_congr rfl fun W' _ => ?_
        exact Finsupp.smul_single_one W' (a W')
      rw [h1]
      exact Finsupp.sum_single a
    rw [← hsum]
    apply sum_mem
    intro W' _
    exact Submodule.smul_mem _ _ (hZvan W')
  have hpushR : (cyclePushforward hZ hX (Z₀.inclusionOver X) hi k) a ∈
      rationalEquivalenceSubspace K X hX k :=
    hdesc (Submodule.mem_map_of_mem haR)
  have hdiffR : Finsupp.single W (1 : ℚ) -
        (cyclePushforward hZ hX (Z₀.inclusionOver X) hi k) a ∈
      rationalEquivalenceSubspace K X hX k := by
    have hmk : (rationalEquivalenceSubspace K X hX k).mkQ
        ((cyclePushforward hZ hX (Z₀.inclusionOver X) hi k) a) =
        (rationalEquivalenceSubspace K X hX k).mkQ (Finsupp.single W 1) := by
      have hpushval := LinearMap.congr_fun
        (Submodule.mapQ_mkQ (rationalEquivalenceSubspace K (Z₀.toStackOver X) hZ k)
          (rationalEquivalenceSubspace K X hX k)
          (cyclePushforward hZ hX (Z₀.inclusionOver X) hi k)
          (h := Submodule.map_le_iff_le_comap.mp hdesc)) a
      rw [LinearMap.comp_apply, LinearMap.comp_apply] at hpushval
      rw [← hpushval]
      exact haq
    have hmem : Finsupp.single W (1 : ℚ) -
          (cyclePushforward hZ hX (Z₀.inclusionOver X) hi k) a ∈
        LinearMap.ker (rationalEquivalenceSubspace K X hX k).mkQ := by
      rw [LinearMap.mem_ker, map_sub, hmk, sub_self]
    rwa [Submodule.ker_mkQ] at hmem
  have : Finsupp.single W (1 : ℚ) =
      (Finsupp.single W (1 : ℚ) - (cyclePushforward hZ hX (Z₀.inclusionOver X) hi k) a) +
        (cyclePushforward hZ hX (Z₀.inclusionOver X) hi k) a := (sub_add_cancel _ _).symm
  rw [this]
  exact add_mem hdiffR hpushR

end HodgeAtoms.Stack
