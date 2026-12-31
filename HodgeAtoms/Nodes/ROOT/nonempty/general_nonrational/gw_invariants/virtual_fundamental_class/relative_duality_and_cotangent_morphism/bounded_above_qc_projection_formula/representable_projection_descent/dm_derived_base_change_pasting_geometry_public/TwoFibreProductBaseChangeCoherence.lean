module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products_public.twoFibreProductComm
public import Mathlib.Order.Lattice.Nat

public noncomputable section

open CategoryTheory Bicategory
open scoped Bicategory Pseudofunctor.StrongTrans

universe v w v₁ u

namespace HodgeAtoms.Stack

variable {C : Type u} [Category.{v₁} C]
variable {F G H J : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v, max v w}}

@[blueprint "dm_derived_base_change_pasting_geometry_data"]
structure TwoFibreProductBaseChangeCoherence
    (f : F ⟶ G) (g : H ⟶ G) (h : J ⟶ H) where
  equivalence : Bicategory.Equivalence
    (TauCeti.Stack.twoFiberProduct (TauCeti.Stack.twoFiberProduct.snd f g) h) (TauCeti.Stack.twoFiberProduct f (h ≫ g))
  secondProjection : @Iso _ (Pseudofunctor.StrongTrans.homCategory
    (F := TauCeti.Stack.twoFiberProduct (TauCeti.Stack.twoFiberProduct.snd f g) h) (G := J))
    (equivalence.hom ≫ TauCeti.Stack.twoFiberProduct.snd f (h ≫ g))
    (TauCeti.Stack.twoFiberProduct.snd (TauCeti.Stack.twoFiberProduct.snd f g) h)
  firstProjection : @Iso _ (Pseudofunctor.StrongTrans.homCategory
    (F := TauCeti.Stack.twoFiberProduct (TauCeti.Stack.twoFiberProduct.snd f g) h) (G := F))
    (equivalence.hom ≫ TauCeti.Stack.twoFiberProduct.fst f (h ≫ g))
    (TauCeti.Stack.twoFiberProduct.fst (TauCeti.Stack.twoFiberProduct.snd f g) h ≫ TauCeti.Stack.twoFiberProduct.fst f g)
  projectionPasting :
    ((α_ equivalence.hom (TauCeti.Stack.twoFiberProduct.fst f (h ≫ g)) f).hom ≫
      equivalence.hom ◁ (twoFibreProductComm f (h ≫ g)).hom ≫
      (α_ equivalence.hom (TauCeti.Stack.twoFiberProduct.snd f (h ≫ g)) (h ≫ g)).inv ≫
      secondProjection.hom ▷ (h ≫ g)) =
    (firstProjection.hom ▷ f ≫
      (α_ (TauCeti.Stack.twoFiberProduct.fst (TauCeti.Stack.twoFiberProduct.snd f g) h)
        (TauCeti.Stack.twoFiberProduct.fst f g) f).hom ≫
      TauCeti.Stack.twoFiberProduct.fst (TauCeti.Stack.twoFiberProduct.snd f g) h ◁ (twoFibreProductComm f g).hom ≫
      (α_ (TauCeti.Stack.twoFiberProduct.fst (TauCeti.Stack.twoFiberProduct.snd f g) h)
        (TauCeti.Stack.twoFiberProduct.snd f g) g).inv ≫
      (twoFibreProductComm (TauCeti.Stack.twoFiberProduct.snd f g) h).hom ▷ g ≫
      (α_ (TauCeti.Stack.twoFiberProduct.snd (TauCeti.Stack.twoFiberProduct.snd f g) h) h g).hom)


end HodgeAtoms.Stack
