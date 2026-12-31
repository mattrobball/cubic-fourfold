module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.closed_substack_inclusion_over
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.factor_proper_quasi_compact
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.factor_proper_finite_type
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.factor_proper_separated
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.factor_proper_universally_closed
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack_public.IntegralClosedSubstack

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Let `p : X ⟶ Y` be a proper morphism of Deligne–Mumford stacks, separated and of finite type
over `B`, and `W`, `V` closed substacks of `X`, `Y`, also Deligne–Mumford, separated and of finite
type over `B`. A morphism `W ⟶ V` over `B` whose composite with `V ⟶ Y` is isomorphic to `W ⟶ X`
followed by `p` is proper. -/
@[blueprint "reduced_image.factor_proper"]
theorem isProperMorphismDMStacks_of_closedSubstacks {B : Scheme.{u}} {X Y : StackOver B}
    (hX : IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (p : StackOver.Hom X Y) (hp : IsProperMorphismDMStacks hX hY p)
    (W : ClosedSubstack X.X) (V : ClosedSubstack Y.X)
    (hW : IsDeligneMumford (W.toStackOver X).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack (W.toStackOver X) ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack (W.toStackOver X))
    (hV : IsDeligneMumford (V.toStackOver Y).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack (V.toStackOver Y) ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack (V.toStackOver Y))
    (factor : StackOver.Hom (W.toStackOver X) (V.toStackOver Y))
    (e : Nonempty (((show W.toStack.toSchPseudofunctor ⟶ V.toStack.toSchPseudofunctor from
          factor.left) ≫
          (show V.toStack.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor from
            (V.inclusionOver Y).left)) ≅
        (show W.toStack.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor from
          (W.inclusionOver X).left) ≫
          (show X.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor from p.left))) :
    IsProperMorphismDMStacks hW hV factor := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact isProperMorphismDMStacks_of_closedSubstacks_qc hX hY p hp W V hW hV factor e
  · exact isProperMorphismDMStacks_of_closedSubstacks_lft hX hY p hp W V hW hV factor e
  · exact isProperMorphismDMStacks_of_closedSubstacks_separated hX hY p hp W V hW hV factor e
  · exact isProperMorphismDMStacks_of_closedSubstacks_closed hX hY p hp W V hW hV factor e

end HodgeAtoms.Stack
