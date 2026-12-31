module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf1.total_stack_fibre
import all HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf1.total_stack_fibre

public section

open CategoryTheory Opposite Bicategory
open Pseudofunctor.CoGrothendieck (ι)

namespace HodgeAtoms.Stack

universe v₀ u₀ v u vP uP

variable {C : Type u₀} [Category.{v₀} C]
  {X : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v, u}}
  (P : Pseudofunctor (LocallyDiscrete X.CoGrothendieckᵒᵖ) Cat.{vP, uP})

@[blueprint "HodgeAtoms.Stack.totalStackMapHom_base"]
theorem totalStackMapHom_base {S' S : C} (g : S' ⟶ S)
    {e e' : Pseudofunctor.CoGrothendieck ((ι X S).op.toPseudofunctor.comp P)}
    (k : e ⟶ e') :
    (totalStackMapHom P g k).base = (X.map g.op.toLoc).toFunctor.map k.base := rfl

end HodgeAtoms.Stack
