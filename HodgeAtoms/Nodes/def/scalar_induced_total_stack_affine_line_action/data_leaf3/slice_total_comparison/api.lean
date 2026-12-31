module

public import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf3.slice_total_comparison
import all HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf3.slice_total_comparison
public import HodgeAtoms.Nodes.«def».stack_layer.cogrothendieck_precomp
import all HodgeAtoms.Nodes.«def».stack_layer.cogrothendieck_precomp

public section

open CategoryTheory Opposite Bicategory
open Pseudofunctor.CoGrothendieck (ι forget)

namespace HodgeAtoms.Stack

variable {B : Type*} [Category* B]

/-- Equal endpoints and equal underlying arrows identify arrows with markings. -/
theorem costructuredArrow_hom_heq {A : Type*} [Category* A] {F : A ⥤ B} {q : B}
    {x y x' y' : CostructuredArrow F q} {f : x ⟶ y} {g : x' ⟶ y'}
    (hx : x = x') (hy : y = y') (h : HEq f.left g.left) : HEq f g := by
  subst x' y'
  exact heq_of_eq (CostructuredArrow.hom_ext _ _ (eq_of_heq h))

variable (P : LocallyDiscrete Bᵒᵖ ⥤ᵖ Cat) (q : B)

/-- The slice comparison preserves the marking. -/
theorem sliceTotalComparison_obj_hom
    (x : ((Over.forget q).op.toPseudofunctor.comp P).CoGrothendieck) :
    ((sliceTotalComparison P q).obj x).hom = x.base.hom := by
  rfl

/-- On underlying arrows the comparison is induced by forgetting the map to q. -/
theorem sliceTotalComparison_map_left
    {x y : ((Over.forget q).op.toPseudofunctor.comp P).CoGrothendieck} (f : x ⟶ y) :
    ((sliceTotalComparison P q).map f).left =
      (coGrothendieckPrecomp (Over.forget q) P).map f := by
  rfl

end HodgeAtoms.Stack
