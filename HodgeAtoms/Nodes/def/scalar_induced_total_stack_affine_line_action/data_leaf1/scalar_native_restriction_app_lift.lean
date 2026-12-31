module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf1.scalar_native_action_fibre
public import HodgeAtoms.Nodes.def.stack_layer.cogrothendieck_precomp
import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf2.total_stack_morphism_restriction_app_lift

@[expose] public noncomputable section

open CategoryTheory Bicategory Opposite Limits
open scoped Pseudofunctor.StrongTrans
open Pseudofunctor.CoGrothendieck (ι forget cartesianLift)

universe vc uc w

namespace HodgeAtoms.Stack

variable {C : Type uc} [Category.{vc} C]
  (R : Cᵒᵖ ⥤ CommRingCat.{w})
  (X : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{w, w + 1})

variable {R X}
  {P : Pseudofunctor (LocallyDiscrete X.CoGrothendieckᵒᵖ) Cat.{w, w + 1}}
  {J : GrothendieckTopology X.CoGrothendieck}
  {hR : Presheaf.IsSheaf J ((forget X).op ⋙ R)}
  (L : StructureSheafLinearPicardStack J ⟨(forget X).op ⋙ R, hR⟩ P)

set_option quotPrecheck false

set_option hygiene false in
local notation "D" => TauCeti.Stack.twoFiberProduct.{w+1, w, vc, uc} (scalarProdSnd R X) (totalStackProj P)

set_option backward.isDefEq.respectTransparency false in
/-- Transport of the native scalar restriction comparison to the total
Grothendieck category of `P` over the site: the fibre functor at the source
test applied to the restriction comparison, followed by the cartesian lift,
equals the functor induced by the scalar action on the site applied to the
cartesian lift in the scalar product pseudofunctor. -/
@[blueprint "scalar_native_restriction_app_lift"]
theorem nativeScalarRestrictionApp_lift {T T' : C} (f : T' ⟶ T) (e : (D).obj ⟨op T⟩) :
    (coGrothendieckPrecomp (ι X T') P).map (nativeScalarRestrictionApp L f e).hom ≫
      cartesianLift (F := P) ((nativeScalarActionApp L T).obj e).fiber
        (cartesianLift ((nativeScalarActionApp L T).obj e).base f) =
    (Pseudofunctor.CoGrothendieck.map
      (scalarActionOnSite.{max vc w, max uc (w + 1), w, w + 1, w} L)).map
      (cartesianLift (F := scalarProdPseudofunctor ((forget X).op ⋙ R) P)
        (scalarActionDomainObj T e).fiber
        (cartesianLift (scalarActionDomainObj T e).base f)) := by
  exact totalStackMorphism_restriction_app_lift
    (α := scalarActionOnSite.{max vc w, max uc (w + 1), w, w + 1, w} L)
    f (scalarActionDomainObj T e)

end HodgeAtoms.Stack
