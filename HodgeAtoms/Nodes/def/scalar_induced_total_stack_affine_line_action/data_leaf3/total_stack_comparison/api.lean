module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf3.total_stack_comparison
public import HodgeAtoms.Nodes.def.stack_layer.cogrothendieck_precomp

import all HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf3.total_stack_comparison
import all HodgeAtoms.Nodes.def.stack_layer.cogrothendieck_precomp

public section

open CategoryTheory Opposite Pseudofunctor.CoGrothendieck

namespace HodgeAtoms.Stack

universe vc uc v u

set_option backward.isDefEq.respectTransparency false in
/-- The comparison functor factors each arrow through its vertical part and the chosen lift. -/
@[blueprint "total_stack_comparison_factor"]
theorem totalStackComparison_factor {C : Type uc} [Category.{vc} C]
    {X : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v, u}}
    (P : Pseudofunctor (LocallyDiscrete X.CoGrothendieckᵒᵖ) Cat.{v, u})
    {a b : (totalStack P).CoGrothendieck} (m : a ⟶ b) :
    (totalStackComparison P).map m =
      (coGrothendieckPrecomp (ι X a.base) P).map m.fiber ≫
        cartesianLift (F := P) b.fiber.fiber (cartesianLift b.fiber.base m.base) := by
  refine Hom.ext _ _ rfl ?_
  change m.fiber.fiber ≫ (pbComp ((ι X a.base).map m.fiber.base)
    (cartesianLift b.fiber.base m.base) b.fiber.fiber).inv = _
  simp only [categoryStruct_comp_fiber]
  change _ = (m.fiber.fiber ≫
    (P.map ((ι X a.base).map m.fiber.base).op.toLoc).toFunctor.map (𝟙 _) ≫
    (pbComp ((ι X a.base).map m.fiber.base)
      (cartesianLift b.fiber.base m.base) b.fiber.fiber).inv) ≫ eqToHom _
  simp
  exact congrArg (m.fiber.fiber ≫ ·) (Category.id_comp _).symm

end HodgeAtoms.Stack
