module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.vector_bundle_homotopy.two_fibre_product_snd_over
public import HodgeAtoms.Nodes.«def».stack_layer.users.vector_bundle_homotopy.product_finite_type
public import HodgeAtoms.Nodes.«def».stack_layer.users.vector_bundle_homotopy.product_separated_dm_stack
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks
import HodgeAtoms.Nodes.«def».stack_layer.users.vector_bundle_homotopy.pullback_proper_compact
import HodgeAtoms.Nodes.«def».stack_layer.users.vector_bundle_homotopy.pullback_proper_locally_of_finite_type
import HodgeAtoms.Nodes.«def».stack_layer.users.vector_bundle_homotopy.pullback_proper_diagonal
import HodgeAtoms.Nodes.«def».stack_layer.users.vector_bundle_homotopy.pullback_proper_closed

/-!
# Proper morphisms of Deligne–Mumford stacks are stable under base change

New-layer restatement (stacks over any base scheme `B`, any universe `u`) of the old
`…flat_proper_base_change.pullback_proper` (stated there over `Spec ℂ`; nothing in it uses the
complex numbers).
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Let `X`, `Y`, `Y'` be Deligne–Mumford stacks, separated and of finite type over `B`, let
`p : X ⟶ Y` be a proper morphism over `B` and `g : Y' ⟶ Y` a morphism over `B`. Then the second
projection `X ×_Y Y' ⟶ Y'` of the 2-fibre product is proper. -/
@[blueprint "def.stack_layer.users.vector_bundle_homotopy.pullback_proper"]
theorem pullback_proper {B : Scheme.{u}} {X Y Y' : StackOver B} (p : StackOver.Hom X Y)
    (g : StackOver.Hom Y' Y)
    (hX : IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (hY' : IsDeligneMumford Y'.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y' ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack Y')
    (hp : IsProperMorphismDMStacks hX hY p) :
    IsProperMorphismDMStacks
      ⟨(product_separated_dm_stack p g hX.2.2 hY.2.2 hY'.2.2
          hX.2.1 hY.2.1 hY'.2.1 hX.1 hY.1 hY'.1).2,
        (product_separated_dm_stack p g hX.2.2 hY.2.2 hY'.2.2
          hX.2.1 hY.2.1 hY'.2.1 hX.1 hY.1 hY'.1).1,
        twoFibreProduct_finiteType p g hX.1 hY.1 hY'.1
          hX.2.1 hY.2.1 hY'.2.1 hX.2.2 hY.2.2 hY'.2.2⟩
      hY' (StackOver.twoFibreProductSnd p g) := by
  refine ⟨pullback_proper_compact p g hX hY hY' hp,
    pullback_proper_locally_of_finite_type p g hX hY hY' hp,
    pullback_proper_diagonal p g hX hY hY' hp,
    pullback_proper_closed p g hX hY hY' hp⟩

end HodgeAtoms.Stack
