module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.stack_regular_closed_immersion_codimension
public import HodgeAtoms.Nodes.«def».chow.stack_regular_closed_immersion_codimension.api
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks.of_closed_immersion

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- A morphism of separated finite-type Deligne–Mumford stacks over a scheme that is a
regular closed immersion of constant codimension is a proper morphism of
Deligne–Mumford stacks. -/
theorem isProperMorphismDMStacks_of_isStackRegularClosedImmersion
    {B : Scheme.{u}} {X Y : StackOver B}
    (hX : IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (p : StackOver.Hom X Y) (d : ℕ)
    (hp : IsStackRegularClosedImmersionOfCodimension d p.left) :
    IsProperMorphismDMStacks hX hY p := by
  rw [isStackRegularClosedImmersionOfCodimension_iff] at hp
  exact isProperMorphismDMStacks_of_isClosedImmersion hX hY p hp.1

end HodgeAtoms.Stack
