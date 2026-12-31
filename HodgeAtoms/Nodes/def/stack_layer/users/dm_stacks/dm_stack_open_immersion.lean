module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.representable_open_immersion
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks

/-!
# Representable open immersions of separated finite-type Deligne–Mumford stacks

New-layer restatement (stacks over any base scheme `B`, any universe `u`) of the old
`dmStackOpenImmersion` (stated there over `Spec ℂ`; nothing in it uses the complex numbers).
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- For stacks `X`, `Y` over a scheme `B` that are Deligne–Mumford, separated and of finite type
over `B`, a morphism `f : Y ⟶ X` over `B` is a representable open immersion when every base change
`Y ×_X h_T` by a scheme `T` is represented by a scheme `U` whose projection `U ⟶ T` is an open
immersion. -/
@[blueprint "def.stack_layer.users.dm_stacks.dm_stack_open_immersion"]
def dmStackOpenImmersion {B : Scheme.{u}} (X Y : StackOver B) (f : StackOver.Hom Y X) : Prop :=
  IsDeligneMumford X.X ∧ IsDeligneMumford Y.X ∧
    dmFiniteTypeProperStacks.IsSeparatedStack X ∧
    dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
    dmFiniteTypeProperStacks.IsFiniteTypeStack X ∧
    dmFiniteTypeProperStacks.IsFiniteTypeStack Y ∧
    representableOpenImmersion X.X.toSchPseudofunctor Y.X.toSchPseudofunctor f.left

end HodgeAtoms.Stack
