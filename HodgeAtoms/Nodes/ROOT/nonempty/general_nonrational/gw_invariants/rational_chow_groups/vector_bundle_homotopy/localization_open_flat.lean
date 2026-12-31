module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.representable_open_immersion
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.closed_substack_open_complement
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.pure_relative_dimension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.localization_open_complement_representable
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.representable_open_immersion_flat_pure_zero
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks
public import HodgeAtoms.Nodes.«def».stack_layer.users.flat_pullback.native_flat_morphism_public.IsFlatMorphismDMStacks

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- The complementary open substack inclusion of a closed substack of a separated
Deligne–Mumford stack of finite type over a field is a representable open immersion,
flat of pure relative dimension zero. -/
@[blueprint "localization_open_flat"]
theorem chowLocalizationOpenFlat
    {K : Type u} [Field K] (X : StackOver (Spec (CommRingCat.of K))) (Z₀ : ClosedSubstack X.X)
    (_hX : IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack X) :
    IsFlatMorphismDMStacks (Z₀.openComplement X).2.left ∧
      IsPureRelativeDimensionDMStacks (Z₀.openComplement X).2.left 0 ∧
        representableOpenImmersion X.X.toSchPseudofunctor
          (Z₀.openComplement X).1.X.toSchPseudofunctor (Z₀.openComplement X).2.left := by
  have hopen := chowLocalizationOpenComplementRepresentable X Z₀
  have hflatdim := representableOpenImmersion_flat_pure_zero
    (Z₀.openComplement X).2.left hopen
  exact ⟨hflatdim.1, hflatdim.2, hopen⟩

end HodgeAtoms.Stack
