module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.IsContainedInInverseImage
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack_public.IntegralClosedSubstack
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_posets.order_public.instPartialOrder

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The reduced irreducible components of the scheme-theoretic inverse image are
the maximal integral closed substacks contained in it. -/
@[blueprint "HodgeAtoms.Stack.IsInverseImageComponent"]
def IsInverseImageComponent {B : Scheme.{u}} {X Y : StackOver B} (f : StackOver.Hom X Y)
    (V : IntegralClosedSubstack Y) (Z : IntegralClosedSubstack X) : Prop :=
  IsContainedInInverseImage f.left V.W Z.W ∧
    ∀ Z' : IntegralClosedSubstack X, IsContainedInInverseImage f.left V.W Z'.W →
      Z.W ≤ Z'.W → Z'.W ≤ Z.W

end HodgeAtoms.Stack
