module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.coherent_group_presheaf_action
public import HodgeAtoms.Nodes.«def».stack_layer.stack_in_groupoids_on_site
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Pseudo

@[expose] public section

open CategoryTheory
open scoped Bicategory Pseudofunctor.StrongTrans

universe u v r w z

namespace HodgeAtoms

/-- A quotient of a coherent action in stacks, characterized by its bicategorical universal
property. -/
@[blueprint "coherent_stack_action_quotient"]
structure CoherentStackActionQuotient {C : Type u} [Category.{v} C]
    {J : GrothendieckTopology C} {G : Cᵒᵖ ⥤ GrpCat.{r}}
    {X : StackInGroupoidsOn.{u, v, w, z} J} (A : CoherentGroupPresheafAction G X.val) where
  stack : StackInGroupoidsOn.{u, v, w, z} J
  quotient : let p := (Grothendieck.forget (G ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat)).toPseudofunctor
    A.action ⟶ p.comp stack.val
  essSurj (Z : StackInGroupoidsOn.{u, v, w, z} J) :
    let p := (Grothendieck.forget (G ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat)).toPseudofunctor
    ∀ q : A.action ⟶ p.comp Z.val,
      ∃ f : stack.val ⟶ Z.val, Nonempty (quotient ≫ p.whiskerLeft f ≅ q)
  fullyFaithful (Z : StackInGroupoidsOn.{u, v, w, z} J) (f g : stack.val ⟶ Z.val) :
    let p := (Grothendieck.forget (G ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat)).toPseudofunctor
    ∀ μ : quotient ≫ p.whiskerLeft f ⟶ quotient ≫ p.whiskerLeft g,
      ∃! ν : f ⟶ g, ∀ a,
        μ.as.app a = quotient.app a ◁ ν.as.app (p.obj a)

end HodgeAtoms
