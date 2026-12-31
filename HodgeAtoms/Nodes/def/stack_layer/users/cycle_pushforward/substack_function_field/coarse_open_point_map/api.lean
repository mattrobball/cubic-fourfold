module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field.coarse_open_point_map
import all HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field.coarse_open_point_map

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- The map to coarse points on a point represented by a field object. -/
@[blueprint "coarse_open_point_map_mk"]
theorem coarseOpenPointMap_mk {F : StackInGroupoids.{u}} {M : SchemePresheaf.{u}}
    (π : F.toSchPseudofunctor.StrongTrans (Pseudofunctor.ofPresheaf.{u + 1} M))
    (a : StackFieldPoint F.toSchPseudofunctor) :
    coarseOpenPointMap π (StackPoints.mk a) = Points.mk
      ⟨a.S, a.isSpecOfField, Pseudofunctor.ofPresheaf.objEquiv (op a.S)
        ((π.app ⟨op a.S⟩).toFunctor.obj a.x)⟩ := by
  rw [coarseOpenPointMap, StackPoints.lift_mk]
  rfl

end HodgeAtoms.Stack
