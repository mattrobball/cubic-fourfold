module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.coherent_action_restriction_public.restrictGroupHom
import all HodgeAtoms.Nodes.«def».stack_layer.coherent_action_restriction_public.restrictGroupHom

public section

open CategoryTheory
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u v w z r

/-- The restriction of an equivariant morphism along a group homomorphism is whiskering by the
induced functor of Grothendieck constructions. -/
theorem CoherentGroupPresheafAction.restrictGroupHom_eq_whiskerLeft {C : Type u} [Category.{v} C]
    {G H : Cᵒᵖ ⥤ GrpCat.{r}} (ρ : H ⟶ G)
    {F F' : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, z}}
    {A : CoherentGroupPresheafAction G F} {A' : CoherentGroupPresheafAction G F'}
    (f : A.action ⟶ A'.action) :
    CoherentGroupPresheafAction.restrictGroupHom ρ (A := A) (A' := A') f =
      Pseudofunctor.whiskerLeft
        (CategoryTheory.Grothendieck.map
          (Functor.whiskerRight ρ (forget₂ GrpCat MonCat ⋙ MonCat.toCat))).toPseudofunctor f := by
  rfl

end HodgeAtoms

end
