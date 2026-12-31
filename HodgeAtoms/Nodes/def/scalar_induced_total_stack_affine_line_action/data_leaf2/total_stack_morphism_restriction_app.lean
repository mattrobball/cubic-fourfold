module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Pseudo
public import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf1.total_stack

@[expose] public noncomputable section

open CategoryTheory Bicategory Opposite Limits
open scoped Pseudofunctor.StrongTrans
open Pseudofunctor.CoGrothendieck (ι cartesianLift)

namespace HodgeAtoms.Stack

universe vc uc v u

variable {C : Type uc} [Category.{vc} C]
  {X : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v, u}}
  {P Q : Pseudofunctor (LocallyDiscrete X.CoGrothendieckᵒᵖ) Cat.{v, u}}
  (α : P ⟶ Q)

set_option quotPrecheck false

set_option backward.isDefEq.respectTransparency false in
/-- The restriction component uses the inclusion of the target `Q`-fibre over
the pulled-back object into the total Grothendieck category of `Q` restricted
to the source test fibre. -/
def totalStackMorphismRestrictionApp {T U : C} (f : U ⟶ T) (e : (totalStack P).obj ⟨op T⟩) :
    (totalStackMap P f ⋙ Pseudofunctor.CoGrothendieck.map ((ι X U).op.toPseudofunctor.whiskerLeft α)).obj e ≅
      (Pseudofunctor.CoGrothendieck.map ((ι X T).op.toPseudofunctor.whiskerLeft α) ⋙ totalStackMap Q f).obj e :=
  (ι ((ι X U).op.toPseudofunctor.comp Q) ((X.map f.op.toLoc).toFunctor.obj e.base)).mapIso
    ((Cat.Hom.toNatIso (α.naturality (cartesianLift (F := X) e.base f).op.toLoc)).app e.fiber)

end HodgeAtoms.Stack
