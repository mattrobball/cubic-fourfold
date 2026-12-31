module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.map_mem_of_field_points
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_posets.order
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.closed_substack_inclusion_over
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.closed_substack_mem_of_points_eq

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- Let `Z` be an integral closed substack of a stack `X` over `B` and `V` a closed
substack of `X`. If every point of `X` coming from `Z.W` comes from `V`, then `Z.W`
is contained in `V`: membership of a field point in `V` depends only on its class
in the point space, and an integral source is determined by its field points. -/
theorem integralClosedSubstack_le_of_range_points_subset {B : Scheme.{u}} {X : StackOver B}
    (Z : IntegralClosedSubstack X) (V : ClosedSubstack X.X)
    (h : Set.range (ClosedSubstack.pointsMap Z.W) ⊆
      Set.range (ClosedSubstack.pointsMap V)) :
    Z.W ≤ V := by
  refine ClosedSubstack.le_iff.mpr fun T x hx => ?_
  refine IntegralClosedSubstack.map_mem_of_fieldPoints Z (Z.W.inclusionOver X).left V
    (fun a => ?_) T ⟨x, hx⟩
  obtain ⟨q, hq⟩ := h ⟨Quot.mk _ ⟨a.S, a.isSpecOfField, a.x⟩, rfl⟩
  induction q using Quot.ind with
  | mk b =>
    exact ClosedSubstack.mem_of_points_eq V ⟨a.S, a.isSpecOfField, a.x.obj⟩
      ⟨b.S, b.isSpecOfField, b.x.obj⟩ hq.symm b.x.property

end HodgeAtoms.Stack
