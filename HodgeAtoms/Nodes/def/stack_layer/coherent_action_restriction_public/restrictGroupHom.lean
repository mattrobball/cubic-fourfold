module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Pseudo
public import HodgeAtoms.Nodes.«def».stack_layer.coherent_action_restriction

public section

open CategoryTheory
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u v w z r


/-- Restriction of an equivariant morphism by precomposition on the label category. -/
def CoherentGroupPresheafAction.restrictGroupHom {C : Type u} [Category.{v} C]
    {G H : Cᵒᵖ ⥤ GrpCat.{r}} (ρ : H ⟶ G)
    {F F' : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, z}}
    {A : CoherentGroupPresheafAction G F} {A' : CoherentGroupPresheafAction G F'}
    (f : A.action ⟶ A'.action) :
    (A.restrictGroup ρ).action ⟶ (A'.restrictGroup ρ).action :=
  Pseudofunctor.whiskerLeft
    (Grothendieck.map
      (Functor.whiskerRight ρ (forget₂ GrpCat MonCat ⋙ MonCat.toCat))).toPseudofunctor
    (F := A.action) (G := A'.action) f

end HodgeAtoms
