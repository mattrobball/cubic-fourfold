module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf3.slice_total_comparison_laws

@[expose] public noncomputable section

open CategoryTheory Opposite Bicategory
open scoped Pseudofunctor.StrongTrans
open Pseudofunctor.CoGrothendieck (ι cartesianLift forget map map_comp_eq)

namespace HodgeAtoms.Stack

universe v u w w'

variable {B : Type u} [Category.{v} B]
variable (F : LocallyDiscrete Bᵒᵖ ⥤ᵖ Cat.{w, w'}) (q : B)

set_option quotPrecheck false

local notation "res" q => (Over.forget q).op.toPseudofunctor

/-- Restricting a Grothendieck total category to the slice consists of adjoining an arrow to
the slice object to the base of each object. -/
@[blueprint "scalar_slice_total_comparison"]
def sliceTotalComparison :
    Pseudofunctor.CoGrothendieck ((res q).comp F) ⥤ CostructuredArrow (forget F) q where
  obj := sliceTotalObj F q
  map := sliceTotalHom F q
  map_id := (sliceTotalComparison_laws F q).1
  map_comp := (sliceTotalComparison_laws F q).2

end HodgeAtoms.Stack
