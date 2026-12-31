module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.closed_substack_over
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.localization_closed_dm
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.localization_closed_separated
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.localization_closed_finite_type
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- A closed substack of a separated Deligne–Mumford stack of finite type over a field,
viewed as a stack over the field, is itself Deligne–Mumford, separated and of finite type
over the field. -/
@[blueprint "localization_closed_good"]
theorem chowLocalizationClosedGood
    {K : Type u} [Field K] (X : StackOver (Spec (CommRingCat.of K))) (Z₀ : ClosedSubstack X.X)
    (hX : IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack X) :
    IsDeligneMumford (Z₀.toStackOver X).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack (Z₀.toStackOver X) ∧
        dmFiniteTypeProperStacks.IsFiniteTypeStack (Z₀.toStackOver X) := by
  exact ⟨chowLocalizationClosedDM X Z₀ hX.1,
    chowLocalizationClosedSeparated X Z₀ hX.2.1,
    chowLocalizationClosedFiniteType X Z₀ hX.2.2⟩

end HodgeAtoms.Stack
