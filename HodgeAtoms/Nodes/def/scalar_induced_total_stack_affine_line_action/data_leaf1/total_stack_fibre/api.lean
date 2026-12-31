module
public import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf1.total_stack_fibre
import all HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf1.total_stack_fibre

public section

open CategoryTheory Opposite
open Pseudofunctor.CoGrothendieck (ι cartesianLift)

namespace HodgeAtoms.Stack

universe v₀ u₀ v u vP uP

variable {C : Type u₀} [Category.{v₀} C]
  {X : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v, u}}
  (P : Pseudofunctor (LocallyDiscrete X.CoGrothendieckᵒᵖ) Cat.{vP, uP})

/-- The fibre component of restricting a total-category morphism along a base arrow. -/
@[blueprint "total_stack_map_hom_fiber"]
theorem totalStackMapHom_fiber {S' S : C} (g : S' ⟶ S)
    {e e' : Pseudofunctor.CoGrothendieck ((ι X S).op.toPseudofunctor.comp P)}
    (k : e ⟶ e') :
    (totalStackMapHom P g k).fiber =
      (P.map (cartesianLift (F := X) e.base g).op.toLoc).toFunctor.map k.fiber ≫
        (pbComp (cartesianLift (F := X) e.base g) ((ι X S).map k.base) e'.fiber).inv ≫
        pbEq (cartesianLift_comp_ι_map g k.base) e'.fiber ≫
        (pbComp ((ι X S').map ((X.map g.op.toLoc).toFunctor.map k.base))
          (cartesianLift (F := X) e'.base g) e'.fiber).hom := by
  rfl

end HodgeAtoms.Stack
