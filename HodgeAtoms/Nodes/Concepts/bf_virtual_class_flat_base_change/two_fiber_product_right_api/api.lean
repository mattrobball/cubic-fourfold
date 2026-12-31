module

public import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct.RightEquiv
import all TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct.RightEquiv
import all TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct

public section

open CategoryTheory Bicategory Limits Opposite
open scoped Pseudofunctor.StrongTrans

namespace TauCeti.Stack.twoFiberProduct

universe u' v' v u

/-- Unfolding equation for the comparison 2-cell of a right-leg change of 2-fibre product. -/
theorem mapRightSquareIso_eq {C : Type u} [Category.{v} C]
    {F G G' H : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v', max u' v'}}
    (α : F ⟶ H) {β' : G' ⟶ H} {β : G ⟶ H} (κ : G' ⟶ G) (e : β' ≅ κ ≫ β) :
    mapRightSquareIso α κ e =
      iso α β' ≪≫ whiskerLeftIso (snd α β') e ≪≫ (α_ _ _ _).symm := by
  rfl

/-- Component form of the unfolding equation for `mapRightSquareIso` on 2-cells. -/
theorem mapRightSquareIso_hom_eq {C : Type u} [Category.{v} C]
    {F G G' H : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v', max u' v'}}
    (α : F ⟶ H) {β' : G' ⟶ H} {β : G ⟶ H} (κ : G' ⟶ G) (e : β' ≅ κ ≫ β) :
    (mapRightSquareIso α κ e).hom =
      (iso α β' ≪≫ whiskerLeftIso (snd α β') e ≪≫ (α_ _ _ _).symm).hom := by
  rw [mapRightSquareIso_eq]

/-- Changing a leg of a two-fibre product preserves the lift of a square
when the triangle and the two comparison cells agree on components. -/
theorem coneSpecialization_chartRight {C : Type u} [Category.{v} C]
    {X Y S A U V : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v', max u' v'}}
    (f : X ⟶ S) (t : Y ⟶ S) (a : A ⟶ S) (g : Y ⟶ X) (e : g ≫ f ≅ t)
    (x : U ⟶ X) (y : V ⟶ Y) (p : U ⟶ A) (q : V ⟶ A) (k : V ⟶ U)
    (cx : p ≫ a ≅ x ≫ f) (cy : q ≫ a ≅ y ≫ t)
    (cs : k ≫ x ≅ y ≫ g) (d : q ≅ k ≫ p)
    (w : ∀ (W : LocallyDiscrete Cᵒᵖ) (z : V.obj W),
      (f.app W).toFunctor.map ((cs.hom.as.app W).toNatTrans.app z) ≫
        (e.hom.as.app W).toNatTrans.app ((y.app W).toFunctor.obj z) ≫
        (cy.inv.as.app W).toNatTrans.app z ≫
        (a.app W).toFunctor.map ((d.hom.as.app W).toNatTrans.app z) =
        (cx.inv.as.app W).toNatTrans.app ((k.app W).toFunctor.obj z)) :
    Nonempty ((((lift.{u',v'} t a y q cy.symm ≫ swap.{u',v'} t a) ≫
      lift.{u',v'} a f (fst.{u',v'} a t) (snd.{u',v'} a t ≫ g) (mapRightSquareIso.{u',v'} a g e.symm)) ≫ swap.{u',v'} a f) ≅ k ≫ lift.{u',v'} f a x p cx.symm) := by
  let l := lift.{u',v'} t a y q cy.symm
  let m := swap.{u',v'} t a
  let r := mapRight.{u',v'} a g e.symm
  let s := swap.{u',v'} a f
  let L := lift.{u',v'} f a x p cx.symm
  let b : (l ≫ m) ≫ snd.{u',v'} a t ≅ y :=
    α_ _ _ _ ≪≫ whiskerLeftIso l (swapCompSnd.{u',v'} t a) ≪≫ liftCompFst.{u',v'} t a y q cy.symm
  let c : (l ≫ m) ≫ fst.{u',v'} a t ≅ q :=
    α_ _ _ _ ≪≫ whiskerLeftIso l (swapCompFst.{u',v'} t a) ≪≫ liftCompSnd.{u',v'} t a y q cy.symm
  let by' : (((l ≫ m) ≫ r) ≫ s) ≫ fst.{u',v'} f a ≅ y ≫ g :=
    α_ _ _ _ ≪≫ whiskerLeftIso _ (swapCompFst.{u',v'} a f) ≪≫
    α_ _ _ _ ≪≫ whiskerLeftIso _ (mapRightCompSnd.{u',v'} a g e.symm) ≪≫
    (α_ _ _ _).symm ≪≫ whiskerRightIso b g
  let cq : (((l ≫ m) ≫ r) ≫ s) ≫ snd.{u',v'} f a ≅ q :=
    α_ _ _ _ ≪≫ whiskerLeftIso _ (swapCompSnd.{u',v'} a f) ≪≫
    α_ _ _ _ ≪≫ whiskerLeftIso _ (mapRightCompFst.{u',v'} a g e.symm) ≪≫ c
  let bx : (k ≫ L) ≫ fst.{u',v'} f a ≅ k ≫ x :=
    α_ _ _ _ ≪≫ whiskerLeftIso k (liftCompFst.{u',v'} f a x p cx.symm)
  let cp : (k ≫ L) ≫ snd.{u',v'} f a ≅ k ≫ p :=
    α_ _ _ _ ≪≫ whiskerLeftIso k (liftCompSnd.{u',v'} f a x p cx.symm)
  refine ⟨(isoMk.{u',v'} f a (bx ≪≫ cs ≪≫ by'.symm) (cp ≪≫ d.symm ≪≫ cq.symm) ?_).symm⟩
  ext W z
  have hw := w W z
  have hb : (by'.inv.as.app W).toNatTrans.app z = 𝟙 ((g.app W).toFunctor.obj ((y.app W).toFunctor.obj z)) := by
    change (((((g.app W).toFunctor.map ((𝟙 _ ≫ 𝟙 _) ≫ 𝟙 _) ≫ 𝟙 _) ≫ 𝟙 _) ≫ 𝟙 _) ≫ 𝟙 _) ≫ 𝟙 _ = _
    simp only [Category.comp_id, Functor.map_id]
  have hq : (cq.inv.as.app W).toNatTrans.app z = 𝟙 ((q.app W).toFunctor.obj z) := by
    change (((((𝟙 _ ≫ 𝟙 _) ≫ 𝟙 _) ≫ 𝟙 _) ≫ 𝟙 _) ≫ 𝟙 _) ≫ 𝟙 _ = _
    simp only [Category.comp_id]
  change (f.app W).toFunctor.map ((𝟙 _ ≫ 𝟙 _) ≫ (cs.hom.as.app W).toNatTrans.app z ≫
    (by'.inv.as.app W).toNatTrans.app z) ≫ 𝟙 _ ≫
    ((𝟙 _ ≫ (e.hom.as.app W).toNatTrans.app ((y.app W).toFunctor.obj z)) ≫
     (cy.inv.as.app W).toNatTrans.app z) ≫ 𝟙 _ =
    𝟙 _ ≫ (cx.inv.as.app W).toNatTrans.app ((k.app W).toFunctor.obj z) ≫ 𝟙 _ ≫
      (a.app W).toFunctor.map ((𝟙 _ ≫ 𝟙 _) ≫ (d.inv.as.app W).toNatTrans.app z ≫
        (cq.inv.as.app W).toNatTrans.app z)
  rw [hb, hq]
  simp only [Category.comp_id, Category.id_comp]
  erw [Category.comp_id ((cs.hom.as.app W).toNatTrans.app z),
    Category.comp_id ((d.inv.as.app W).toNatTrans.app z)]
  have hd : (d.hom.as.app W).toNatTrans.app z ≫ (d.inv.as.app W).toNatTrans.app z = 𝟙 _ :=
    congrArg (fun v => (v.as.app W).toNatTrans.app z) d.hom_inv_id
  rw [← hw]
  erw [Category.assoc, Category.assoc, Category.assoc, Category.assoc, Category.id_comp, Category.id_comp]
  erw [← Functor.map_comp, hd]
  erw [(a.app W).toFunctor.map_id _, Category.comp_id]
  rfl

end TauCeti.Stack.twoFiberProduct
