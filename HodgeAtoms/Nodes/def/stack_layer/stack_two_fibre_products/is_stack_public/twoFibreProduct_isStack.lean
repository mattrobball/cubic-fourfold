module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Sites.Descent.IsStack
public import TauCeti.CategoryTheory.Sites.Descent.TwoFiberProduct
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Pseudo
public import TauCeti.CategoryTheory.Sites.Descent.StrongTrans
import HodgeAtoms.Nodes.«def».stack_layer.stack_two_fibre_products.is_stack

@[expose] public section

open CategoryTheory Bicategory Limits Opposite
open CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat

universe v w v₁ u₁ v' u' t

namespace HodgeAtoms.Stack

open scoped Pseudofunctor.StrongTrans

/-! ### Strong transformations act on descent data -/

section Push





variable {C : Type u₁} [Category.{v₁} C] {F G : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'}}
  (η : F ⟶ G) {ι : Type t} {S : C} {X : ι → C} (p : ∀ i, X i ⟶ S)



end Push

/-! ### The 2-fibre product: components of its structure isomorphisms -/

section Components

variable {C : Type u₁} [Category.{v₁} C] {F G H : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v, max v w}}
  (f : F ⟶ G) (g : H ⟶ G)








end Components

/-! ### Two diagram lemmas in a category -/

section Diagram

variable {𝒞 : Type*} [Category 𝒞]




end Diagram

/-! ### Descent data of the 2-fibre product -/

section Descent

variable {C : Type u₁} [Category.{v₁} C] {F G H : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v, max v w}}
  (f : F ⟶ G) (g : H ⟶ G) {ι : Type t} {S : C} {X : ι → C} (p : ∀ i, X i ⟶ S)







end Descent

/-- For any site `(C, J)`, if `F`, `G` and `H` are stacks for `J`, then so is the 2-fibre product
`F ×_G H` of any two strong transformations `f : F ⟶ G` and `g : H ⟶ G`. -/
@[blueprint "def.stack_layer.stack_two_fibre_products.is_stack"]
theorem twoFibreProduct_isStack {C : Type u₁} [Category.{v₁} C] (J : GrothendieckTopology C)
    {F G H : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v, max v w}} (f : F ⟶ G) (g : H ⟶ G)
    [F.IsStack J] [G.IsStack J] [H.IsStack J] :
    (TauCeti.Stack.twoFiberProduct f g).IsStack J := by
  refine Pseudofunctor.IsStack.of_isStackFor (fun S R hR => ?_)
  rw [Pseudofunctor.isStackFor_iff]
  exact twoFibreProduct_isEquivalence_toDescentData f g _
    (F.isStackFor' R hR).isEquivalence (H.isStackFor' R hR).isEquivalence
    (G.isStackFor' R hR).isPrestackFor.fullyFaithful

end HodgeAtoms.Stack
