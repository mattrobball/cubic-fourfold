module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct

public noncomputable section

open CategoryTheory Bicategory Limits Opposite

universe v w v₁ u₁

namespace HodgeAtoms.Stack

open scoped Pseudofunctor.StrongTrans
open CategoricalPullback

set_option backward.isDefEq.respectTransparency false in
/-- The canonical strong transformation `K ⟶ F ×_G H` into the 2-fibre product
`TauCeti.Stack.twoFiberProduct f g` induced by a cone `(A : K ⟶ F, B : K ⟶ H, θ : A ≫ f ≅ B ≫ g)`:
TauCeti's lift `TauCeti.Stack.twoFiberProduct.lift`. Over `b` it sends `k` to
`(A_b k, B_b k, θ_{b,k})`, and its naturality isomorphisms have components those of `A` and `B`. -/
@[expose, blueprint "def.stack_layer.users.normal_cone.stack_two_fibre_products.lift"]
def twoFibreProductLift {C : Type u₁} [Category.{v₁} C]
    {F G H K : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v, max v w}}
    (f : F ⟶ G) (g : H ⟶ G)
    (A : K ⟶ F) (B : K ⟶ H) (θ : A ≫ f ≅ B ≫ g) :
    K ⟶ TauCeti.Stack.twoFiberProduct.{w, v} f g :=
  TauCeti.Stack.twoFiberProduct.lift.{w, v} f g A B θ

end HodgeAtoms.Stack
