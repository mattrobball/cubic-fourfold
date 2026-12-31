module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.closed_substack_open_complement
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback
public import Mathlib.Algebra.Exact.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.localization_exact_surjective_exact
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.localization_exact_surjective_surj
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.localization_exact_surjective_zero

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Along a closed substack and its open complement, the rational cycle quotient maps
`A_k(Z) → A_k(X) → A_k(U)` are exact and the restriction is surjective. -/
@[blueprint "localization_exact_surjective"]
theorem chowLocalizationExactSurjective
    {K : Type u} [Field K] (X : StackOver (Spec (CommRingCat.of K))) (Z₀ : ClosedSubstack X.X)
    (hX : IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (hZ : IsDeligneMumford (Z₀.toStackOver X).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack (Z₀.toStackOver X) ∧
        dmFiniteTypeProperStacks.IsFiniteTypeStack (Z₀.toStackOver X))
    (hU : IsDeligneMumford (Z₀.openComplement X).1.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack (Z₀.openComplement X).1 ∧
        dmFiniteTypeProperStacks.IsFiniteTypeStack (Z₀.openComplement X).1)
    (hi : IsProperMorphismDMStacks hZ hX (Z₀.inclusionOver X))
    (hj : IsFlatMorphismDMStacks (Z₀.openComplement X).2.left)
    (hjdim : IsPureRelativeDimensionDMStacks (Z₀.openComplement X).2.left 0)
    (k : ℤ)
    (hdesc : Submodule.map (cyclePushforward hZ hX (Z₀.inclusionOver X) hi k)
        (rationalEquivalenceSubspace K (Z₀.toStackOver X) hZ k) ≤
          rationalEquivalenceSubspace K X hX k) :
    let push : (rationalCycleGroupDMStack (Z₀.toStackOver X) hZ.1 hZ.2.1 hZ.2.2 k ⧸
        rationalEquivalenceSubspace K (Z₀.toStackOver X) hZ k) →ₗ[ℚ]
      (rationalCycleGroupDMStack X hX.1 hX.2.1 hX.2.2 k ⧸
        rationalEquivalenceSubspace K X hX k) :=
      (rationalEquivalenceSubspace K (Z₀.toStackOver X) hZ k).mapQ
        (rationalEquivalenceSubspace K X hX k)
        (cyclePushforward hZ hX (Z₀.inclusionOver X) hi k)
        (Submodule.map_le_iff_le_comap.mp hdesc)
    let restrict : (rationalCycleGroupDMStack X hX.1 hX.2.1 hX.2.2 k ⧸
        rationalEquivalenceSubspace K X hX k) →ₗ[ℚ]
      (rationalCycleGroupDMStack (Z₀.openComplement X).1 hU.1 hU.2.1 hU.2.2 k ⧸
        rationalEquivalenceSubspace K (Z₀.openComplement X).1 hU k) :=
      cast (congrArg (fun d => (rationalCycleGroupDMStack X hX.1 hX.2.1 hX.2.2 k ⧸
          rationalEquivalenceSubspace K X hX k) →ₗ[ℚ]
        (rationalCycleGroupDMStack (Z₀.openComplement X).1 hU.1 hU.2.1 hU.2.2 d ⧸
          rationalEquivalenceSubspace K (Z₀.openComplement X).1 hU d)) (Int.add_zero k))
        (FlatPullback K hU hX (Z₀.openComplement X).2 hj 0 hjdim k)
    Function.Exact push restrict ∧ Function.Surjective restrict := by
  intro push restrict
  refine ⟨?_, chowLocalizationQuotientSurjective (K := K) X Z₀ hX hZ hU hi hj hjdim k⟩
  intro x
  constructor
  · exact chowLocalizationExactQuotient (K := K) X Z₀ hX hZ hU hi hj hjdim k hdesc x
  · rintro ⟨y, rfl⟩
    exact chowLocalizationPushRestrictZero (K := K) X Z₀ hX hZ hU hi hj hjdim k y

end HodgeAtoms.Stack
