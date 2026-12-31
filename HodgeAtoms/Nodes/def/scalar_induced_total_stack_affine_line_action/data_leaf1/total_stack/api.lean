module
public import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf1.total_stack
import all HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf1.total_stack

public section

open CategoryTheory Opposite

namespace HodgeAtoms.Stack

universe v₀ u₀ v u

variable {C : Type u₀} [Category.{v₀} C]
  {X : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v, u}}
  (P : Pseudofunctor (LocallyDiscrete X.CoGrothendieckᵒᵖ) Cat.{v, u})

/-- Restriction along a base arrow is the functor used by the total-stack pseudofunctor. -/
@[blueprint "total_stack_map_eq_restriction"]
theorem totalStack_map_eq_restriction {S' S : C} (g : S' ⟶ S) :
    (totalStack P).map g.op.toLoc = (totalStackMap P g).toCatHom := by
  rfl

end HodgeAtoms.Stack
