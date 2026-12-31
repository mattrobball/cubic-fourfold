module

public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_posets.order_public.instPartialOrder

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack.ClosedSubstack

universe u


/-- Inclusion of closed substacks is implication on their object predicates. -/
theorem le_iff {Z : StackInGroupoids.{u}} {V W : ClosedSubstack Z} :
    V ≤ W ↔ ∀ (T : LocallyDiscrete Scheme.{u}ᵒᵖ) (x : Z.toSchPseudofunctor.obj T),
      V.objects.prop T x → W.objects.prop T x :=
  Iff.rfl

end HodgeAtoms.Stack.ClosedSubstack
