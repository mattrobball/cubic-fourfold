module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».stack_layer.stack_two_fibre_products
public import Mathlib.CategoryTheory.Sites.Descent.IsStack
public import TauCeti.CategoryTheory.Sites.Descent.TwoFiberProduct
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Pseudo
public import TauCeti.CategoryTheory.Sites.Descent.StrongTrans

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





lemma twoFibreProduct_map_obj_iso_hom {b₀ b₁ : Cᵒᵖ} (u : b₀ ⟶ b₁)
    (x : CategoricalPullback (f.app ⟨b₀⟩).toFunctor (g.app ⟨b₀⟩).toFunctor) :
    (((TauCeti.Stack.twoFiberProduct f g).map u.toLoc).toFunctor.obj x).iso.hom =
      (f.naturality u.toLoc).hom.toNatTrans.app x.fst ≫
        (G.map u.toLoc).toFunctor.map x.iso.hom ≫
          (g.naturality u.toLoc).inv.toNatTrans.app x.snd := by
  change ((TauCeti.Stack.twoFiberProduct.map f g u).obj x).iso.hom = _
  simp [TauCeti.Stack.twoFiberProduct.map, twoFibreProductCospan]



end Components

/-! ### Two diagram lemmas in a category -/

section Diagram





end Diagram

/-! ### Descent data of the 2-fibre product -/

section Descent








end Descent


end HodgeAtoms.Stack
