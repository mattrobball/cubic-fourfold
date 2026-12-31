module

public import HodgeAtoms.Nodes.«def».stack_layer.coherent_action_restriction_public.restrictGroupHom
import all HodgeAtoms.Nodes.«def».stack_layer.coherent_action_restriction_public.restrictGroupHom

/-!
# Values of the restriction of an equivariant morphism
-/

public section

open CategoryTheory
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u v w z r

/-- The restriction of an equivariant morphism along a homomorphism of groups has the values of
the original morphism at the images of the labels. -/
theorem CoherentGroupPresheafAction.restrictGroupHom_app_obj {C : Type u} [Category.{v} C]
    {G H : Cᵒᵖ ⥤ GrpCat.{r}} (ρ : H ⟶ G)
    {F F' : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, z}}
    {A : CoherentGroupPresheafAction G F} {A' : CoherentGroupPresheafAction G F'}
    (f : A.action ⟶ A'.action) (j) (ξ : (A.restrictGroup ρ).action.obj j) :
    ((CoherentGroupPresheafAction.restrictGroupHom ρ (A := A) (A' := A') f).app j).toFunctor.obj ξ =
      (f.app ⟨(Grothendieck.map (Functor.whiskerRight ρ
        (forget₂ GrpCat MonCat ⋙ MonCat.toCat))).obj j.as⟩).toFunctor.obj ξ := by
  rfl

end HodgeAtoms
