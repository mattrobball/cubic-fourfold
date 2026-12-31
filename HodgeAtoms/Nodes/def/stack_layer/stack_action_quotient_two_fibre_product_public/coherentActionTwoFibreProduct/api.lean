module

public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_two_fibre_product_public.coherentActionTwoFibreProduct
import all HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_two_fibre_product_public.coherentActionTwoFibreProduct

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

universe u v w z r

namespace HodgeAtoms.Stack

/-- The defining equation for `coherentActionTwoFibreProduct`: it is the double-opposite
precomposition of the 2-fibre product of the double-unopposite whiskers. -/
theorem coherentActionTwoFibreProduct_eq {C : Type u} [Category.{v} C]
    (G : Cᵒᵖ ⥤ GrpCat.{r})
    {F₀ F₁ F₂ : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, max z w}}
    {A₀ : CoherentGroupPresheafAction G F₀} {A₁ : CoherentGroupPresheafAction G F₁}
    {A₂ : CoherentGroupPresheafAction G F₂}
    (f : A₁.action ⟶ A₀.action) (g : A₂.action ⟶ A₀.action) :
    coherentActionTwoFibreProduct G f g =
      (CategoryTheory.opOp
        (Grothendieck (G ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat))).toPseudofunctor.comp
        (TauCeti.Stack.twoFiberProduct.{z, w}
          ((CategoryTheory.unopUnop
            (Grothendieck (G ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat))).toPseudofunctor.whiskerLeft f)
          ((CategoryTheory.unopUnop
            (Grothendieck (G ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat))).toPseudofunctor.whiskerLeft g)) := by
  rfl

end HodgeAtoms.Stack
