module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct

/-! # Pulling back the structure isomorphism of a transported object of a 2-fibre product -/

public section

open CategoryTheory Bicategory Limits Opposite
open scoped Pseudofunctor.StrongTrans

universe u' v' v u

namespace HodgeAtoms.Stack

variable {C : Type u} [Category.{v} C]
  {F G H : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v', max u' v'}} (α : F ⟶ H) (β : G ⟶ H)

/-- Let `x` be an object of the 2-fibre product over `X`, and `e` an isomorphism from the pullback
along `f` of its second component to an object `y`. Pulling back along `g` the structure
isomorphism of `f^* x` transported along `e` gives the structure isomorphism of `(f g)^* x`
transported along `e` and the composition comparisons. -/
@[blueprint "two_fiber_product_naturality_map_iso"]
theorem twoFiberProduct_naturality_mapIso {X Y Z : Cᵒᵖ} (f : X ⟶ Y) (g : Y ⟶ Z)
    (x : TauCeti.Stack.twoFiberProduct.Fiber α β X) (y : G.obj ⟨Y⟩)
    (e : (G.map f.toLoc).toFunctor.obj x.snd ⟶ y) :
    (α.naturality g.toLoc).hom.toNatTrans.app ((F.map f.toLoc).toFunctor.obj x.fst) ≫
        (H.map g.toLoc).toFunctor.map
          ((TauCeti.Stack.twoFiberProduct.mapIso α β f x).hom ≫ (β.app ⟨Y⟩).toFunctor.map e) ≫
        (β.naturality g.toLoc).inv.toNatTrans.app y =
      (α.app ⟨Z⟩).toFunctor.map ((F.mapComp f.toLoc g.toLoc).inv.toNatTrans.app x.fst) ≫
        (TauCeti.Stack.twoFiberProduct.mapIso α β (f ≫ g) x).hom ≫
        (β.app ⟨Z⟩).toFunctor.map ((G.mapComp f.toLoc g.toLoc).hom.toNatTrans.app x.snd ≫
          (G.map g.toLoc).toFunctor.map e) := by
  have w := TauCeti.Stack.twoFiberProduct.mapComp_w α β f g (f ≫ g) rfl x
  have eF : F.mapComp' f.toLoc g.toLoc (f ≫ g).toLoc rfl = F.mapComp f.toLoc g.toLoc :=
    Pseudofunctor.mapComp'_eq_mapComp _ _ _
  have eG : G.mapComp' f.toLoc g.toLoc (f ≫ g).toLoc rfl = G.mapComp f.toLoc g.toLoc :=
    Pseudofunctor.mapComp'_eq_mapComp _ _ _
  rw [eF, eG] at w
  have n := (β.naturality g.toLoc).inv.toNatTrans.naturality e
  simp only [Cat.Hom.comp_toFunctor, CategoryTheory.Functor.comp_map] at n
  have w' : (α.naturality g.toLoc).hom.toNatTrans.app ((F.map f.toLoc).toFunctor.obj x.fst) ≫
        (H.map g.toLoc).toFunctor.map (TauCeti.Stack.twoFiberProduct.mapIso α β f x).hom ≫
        (β.naturality g.toLoc).inv.toNatTrans.app ((G.map f.toLoc).toFunctor.obj x.snd) =
      (TauCeti.Stack.twoFiberProduct.mapIso α β g
        ((TauCeti.Stack.twoFiberProduct.map α β f).obj x)).hom :=
    (TauCeti.Stack.twoFiberProduct.mapIso_hom α β g
      ((TauCeti.Stack.twoFiberProduct.map α β f).obj x)).symm
  have hF : (α.app ⟨Z⟩).toFunctor.map ((F.mapComp f.toLoc g.toLoc).inv.toNatTrans.app x.fst) ≫
        (α.app ⟨Z⟩).toFunctor.map ((F.mapComp f.toLoc g.toLoc).hom.toNatTrans.app x.fst) =
      𝟙 _ := by
    rw [← CategoryTheory.Functor.map_comp, Cat.Hom.inv_hom_id_toNatTrans_app]
    exact CategoryTheory.Functor.map_id _ _
  have w'' := congrArg (fun m => (α.app ⟨Z⟩).toFunctor.map
    ((F.mapComp f.toLoc g.toLoc).inv.toNatTrans.app x.fst) ≫ m) w
  erw [reassoc_of% hF] at w''
  rw [CategoryTheory.Functor.map_comp, Category.assoc]
  erw [n]
  erw [reassoc_of% w', w'']
  exact (Category.assoc _ _ _).trans (congrArg _ ((Category.assoc _ _ _).trans
    (congrArg _ (CategoryTheory.Functor.map_comp _ _ _).symm)))

end HodgeAtoms.Stack
