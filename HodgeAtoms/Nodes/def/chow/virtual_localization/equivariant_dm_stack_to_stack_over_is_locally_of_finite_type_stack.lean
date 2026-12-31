module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.EquivariantDMStack
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.toStackOver
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks.api

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- The underlying stack over the base of a separated finite-type DM stack with a coherent
split-torus action is locally of finite type: transport the finite-type smooth atlas
along the two definition-bundle iffs. -/
theorem EquivariantDMStack.isLocallyOfFiniteTypeStack_toStackOver
    {B : Scheme.{u}} {G : {G : Grp (Over B) // IsSplitTorusOver G}}
    (X : EquivariantDMStack B G) :
    dmFiniteTypeProperStacks.IsLocallyOfFiniteTypeStack X.toStackOver := by
  have h := X.isDM.2.2
  rw [Stack.dmFiniteTypeProperStacks_isLocallyOfFiniteTypeStack_iff]
  obtain ⟨hAlg, A, -, hft⟩ :=
    (Stack.dmFiniteTypeProperStacks_isFiniteTypeStack_iff X.toStackOver).mp h
  exact ⟨hAlg, A, hft⟩

end HodgeAtoms.Stack
