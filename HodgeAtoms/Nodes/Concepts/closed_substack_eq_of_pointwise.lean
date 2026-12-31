module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_posets.order
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_posets_public.ClosedSubstack
public import HodgeAtoms.Nodes.«def».stack_layer.deligne_mumford_stack

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

/-- Two closed substacks of a stack in groupoids with the same objects in every fibre are equal. -/
@[blueprint "closed_substack_eq_of_pointwise"]
theorem closedSubstack_eq_of_pointwise {Z : StackInGroupoids.{u}}
    (V W : ClosedSubstack Z)
    (h : ∀ (T : LocallyDiscrete Scheme.{u}ᵒᵖ) (x : Z.toSchPseudofunctor.obj T),
      V.objects.prop T x ↔ W.objects.prop T x) : V = W := by
  apply le_antisymm
  · rw [ClosedSubstack.le_iff]
    intro T x hx
    exact (h T x).mp hx
  · rw [ClosedSubstack.le_iff]
    intro T x hx
    exact (h T x).mpr hx

end HodgeAtoms.Stack
