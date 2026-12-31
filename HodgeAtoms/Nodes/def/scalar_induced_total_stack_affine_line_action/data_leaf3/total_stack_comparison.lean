module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf3.total_stack_comparison_laws

@[expose] public noncomputable section

open CategoryTheory Opposite Bicategory
open scoped Pseudofunctor.StrongTrans
open Pseudofunctor.CoGrothendieck (ι cartesianLift forget map map_comp_eq)

namespace HodgeAtoms.Stack

universe vc uc v u

variable {C : Type uc} [Category.{vc} C]
  {X : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v, u}}
  (P : LocallyDiscrete X.CoGrothendieckᵒᵖ ⥤ᵖ Cat.{v, u})

/-- The canonical functor from the total test-object category to the total category over the
category of elements of the base. -/
@[blueprint "scalar_total_stack_comparison"]
def totalStackComparison : (totalStack P).CoGrothendieck ⥤ P.CoGrothendieck where
  obj := totalStackComparisonObj P
  map := totalStackComparisonHom P
  map_id := (totalStackComparison_laws P).1
  map_comp := (totalStackComparison_laws P).2

end HodgeAtoms.Stack
