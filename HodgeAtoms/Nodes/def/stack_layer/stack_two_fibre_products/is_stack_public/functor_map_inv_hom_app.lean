module

public meta import HodgeAtoms.Blueprint.Attr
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

/-- A functor applied to the inverse and then the forward component of an isomorphism of
`Cat`-morphisms gives the identity. -/
@[reassoc (attr := simp)]
lemma functor_map_inv_hom_app {X Y : Cat.{v', u'}} {a b : X ⟶ Y} (e : a ≅ b) {Z : Type*}
    [Category Z] (Φ : Y ⥤ Z) (x : X) :
    Φ.map (e.inv.toNatTrans.app x) ≫ Φ.map (e.hom.toNatTrans.app x) = 𝟙 _ := by
  rw [← Φ.map_comp, Cat.Hom.inv_hom_id_toNatTrans_app, Φ.map_id]







end Push

/-! ### The 2-fibre product: components of its structure isomorphisms -/

section Components









end Components

/-! ### Two diagram lemmas in a category -/

section Diagram





end Diagram

/-! ### Descent data of the 2-fibre product -/

section Descent








end Descent


end HodgeAtoms.Stack
