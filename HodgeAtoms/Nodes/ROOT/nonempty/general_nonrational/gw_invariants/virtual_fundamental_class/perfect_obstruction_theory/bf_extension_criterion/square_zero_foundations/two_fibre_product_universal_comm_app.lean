module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products_public.twoFibreProductComm
public import Mathlib.CategoryTheory.Category.Quiv

public section

open CategoryTheory Bicategory

universe v w v₁ u₁

namespace HodgeAtoms.Stack

open scoped Pseudofunctor.StrongTrans

variable {C : Type u₁} [Category.{v₁} C] {F G H : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v, max v w}}
  (f : F ⟶ G) (g : H ⟶ G)

set_option backward.isDefEq.respectTransparency false in
/-- Componentwise form of the compatibility in the 2-universal property of `F ×_G H`
(`twoFibreProduct_universal`, first part, its last equation). Let `L : K ⟶ F ×_G H`, with
invertible modifications `eA : L ≫ π_F ≅ A`, `eB : L ≫ π_H ≅ B`, and `θ : A ≫ f ≅ B ≫ g`
such that `(eA ▷ f) ≫ θ` equals the whiskered commutation modification of `F ×_G H`
followed by `eB ▷ g`. Then at every object `b` and every object `k` of `K(b)`:
`f_b(eA_{b,k}) ≫ θ_{b,k} = e_{L_b(k)} ≫ g_b(eB_{b,k})`, where `e_{L_b(k)}` is the structure
isomorphism of the point `L_b(k) = (x, y, e)` of the categorical pullback. -/
@[blueprint "two_fibre_product_universal_comm_app"]
theorem twoFibreProduct_universal_comm_app (K : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v, max v w})
    {A : K ⟶ F} {B : K ⟶ H} (θ : A ≫ f ≅ B ≫ g) (L : K ⟶ TauCeti.Stack.twoFiberProduct f g)
    (eA : L ≫ TauCeti.Stack.twoFiberProduct.fst f g ≅ A) (eB : L ≫ TauCeti.Stack.twoFiberProduct.snd f g ≅ B)
    (_h : eA.hom ▷ f ≫ θ.hom = (α_ L (TauCeti.Stack.twoFiberProduct.fst f g) f).hom ≫
      L ◁ (twoFibreProductComm f g).hom ≫ (α_ L (TauCeti.Stack.twoFiberProduct.snd f g) g).inv ≫
        eB.hom ▷ g)
    (b : LocallyDiscrete Cᵒᵖ) (k : K.obj b) :
    (f.app b).toFunctor.map ((eA.hom.as.app b).toNatTrans.app k) ≫
        (θ.hom.as.app b).toNatTrans.app k =
      ((L.app b).toFunctor.obj k).iso.hom ≫
        (g.app b).toFunctor.map ((eB.hom.as.app b).toNatTrans.app k) := by
  have := congrArg (fun t => (t.as.app b).toNatTrans.app k) _h
  simpa [twoFibreProductComm] using this

end HodgeAtoms.Stack
