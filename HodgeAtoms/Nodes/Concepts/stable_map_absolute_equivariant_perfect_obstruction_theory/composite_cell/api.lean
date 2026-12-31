module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
public import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct.RightEquiv
import all TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct
import all TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct.RightEquiv

public noncomputable section
open CategoryTheory Bicategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack

universe u
set_option backward.isDefEq.respectTransparency false
open TauCeti.Stack.twoFiberProduct

/-- The iterated pullback comparison agrees with the composite of the chart lift
and the source map whenever the two squares agree on objects. -/
theorem chartComparison_iso_of_pointwise
    {X B S A D U V : SchPseudofunctor.{u}}
    (g : X ⟶ B) (h : B ⟶ S) (a : A ⟶ S) (b : D ⟶ B)
    (x : U ⟶ X) (y : V ⟶ X) (p : U ⟶ A) (q : V ⟶ D)
    (k : V ⟶ U) (l : D ⟶ A)
    (cx : p ≫ a ≅ x ≫ g ≫ h) (cy : q ≫ b ≅ y ≫ g)
    (cs : k ≫ x ≅ y ≫ 𝟙 X) (cb : l ≫ a ≅ b ≫ h)
    (d : q ≫ l ≅ k ≫ p)
    (w : ∀ (W : LocallyDiscrete Scheme.{u}ᵒᵖ) (v : V.obj W),
      (h.app W).toFunctor.map ((g.app W).toFunctor.map ((cs.hom.as.app W).toNatTrans.app v)) ≫
        (h.app W).toFunctor.map ((cy.inv.as.app W).toNatTrans.app v) ≫
        (cb.inv.as.app W).toNatTrans.app ((q.app W).toFunctor.obj v) ≫
        (a.app W).toFunctor.map ((d.hom.as.app W).toNatTrans.app v) =
        (cx.inv.as.app W).toNatTrans.app ((k.app W).toFunctor.obj v)) :
    let z := lift.{u+1,u} g b y q cy.symm
    let m := lift.{u+1,u} h a b l cb.symm
    let e := (liftCompFst.{u+1,u} h a b l cb.symm).symm
    let r := mapRight.{u+1,u} g m e
    let t := pullbackRightPullbackFst.{u+1,u} h a g
    Nonempty (((z ≫ r) ≫ t) ≅ k ≫ lift.{u+1,u} (g ≫ h) a x p cx.symm) := by
  intro z m e r t
  let u₀ := lift.{u+1,u} (g ≫ h) a x p cx.symm
  let F := fst.{u+1,u} (g ≫ h) a
  let G := snd.{u+1,u} (g ≫ h) a
  let f := fst.{u+1,u} g (fst.{u+1,u} h a)
  let s := snd.{u+1,u} g (fst.{u+1,u} h a)
  let j := snd.{u+1,u} h a
  let t₁ : t ≫ F ≅ f := liftCompFst.{u+1,u} (g ≫ h) a f (s ≫ j)
    (pullbackRightPullbackFstSquareIso.{u+1,u} h a g)
  let t₂ : t ≫ G ≅ s ≫ j := liftCompSnd.{u+1,u} (g ≫ h) a f (s ≫ j)
    (pullbackRightPullbackFstSquareIso.{u+1,u} h a g)
  let ez : ((z ≫ r) ≫ t) ≫ F ≅ y :=
    associator _ _ _ ≪≫ whiskerLeftIso _ t₁ ≪≫
    associator _ _ _ ≪≫ whiskerLeftIso z (mapRightCompFst.{u+1,u} g m e) ≪≫
    liftCompFst.{u+1,u} g b y q cy.symm
  let er : r ≫ s ≫ j ≅ snd.{u+1,u} g b ≫ l :=
    (associator _ _ _).symm ≪≫ whiskerRightIso (mapRightCompSnd.{u+1,u} g m e) j ≪≫
    associator _ _ _ ≪≫ whiskerLeftIso _ (liftCompSnd.{u+1,u} h a b l cb.symm)
  let eq : ((z ≫ r) ≫ t) ≫ G ≅ q ≫ l :=
    associator _ _ _ ≪≫ whiskerLeftIso _ t₂ ≪≫
    associator _ _ _ ≪≫ whiskerLeftIso z er ≪≫
    (associator _ _ _).symm ≪≫ whiskerRightIso (liftCompSnd.{u+1,u} g b y q cy.symm) l
  let ex : (k ≫ u₀) ≫ F ≅ k ≫ x :=
    associator _ _ _ ≪≫ whiskerLeftIso k (liftCompFst.{u+1,u} (g ≫ h) a x p cx.symm)
  let ep : (k ≫ u₀) ≫ G ≅ k ≫ p :=
    associator _ _ _ ≪≫ whiskerLeftIso k (liftCompSnd.{u+1,u} (g ≫ h) a x p cx.symm)
  refine ⟨TauCeti.Stack.twoFiberProduct.isoMk.{u+1,u} (g ≫ h) a
    (ex ≪≫ cs ≪≫ rightUnitor y ≪≫ ez.symm) (ep ≪≫ d.symm ≪≫ eq.symm) ?_ |>.symm⟩
  ext W v
  have hw := w W v
  let v₁ := (q.app W).toFunctor.obj v
  let v₂ := (k.app W).toFunctor.obj v
  have hz : (ez.inv.as.app W).toNatTrans.app v = 𝟙 ((y.app W).toFunctor.obj v) := by
    change (((𝟙 _ ≫ 𝟙 _) ≫ 𝟙 _) ≫ 𝟙 _) ≫ 𝟙 _ = _
    simp only [Category.comp_id]
  have hq : (eq.inv.as.app W).toNatTrans.app v = 𝟙 ((l.app W).toFunctor.obj v₁) := by
    change (((((l.app W).toFunctor.map (𝟙 v₁) ≫ 𝟙 _) ≫
      (((𝟙 _ ≫ 𝟙 _) ≫ 𝟙 _) ≫ 𝟙 _)) ≫ 𝟙 _) ≫ 𝟙 _) ≫ 𝟙 _ = _
    simp only [Category.comp_id, CategoryTheory.Functor.map_id]
  have hp : ((((z ≫ r) ≫ t).app W).toFunctor.obj v).iso.hom =
      (h.app W).toFunctor.map ((cy.inv.as.app W).toNatTrans.app v) ≫
        (cb.inv.as.app W).toNatTrans.app v₁ := by
    change 𝟙 _ ≫ (h.app W).toFunctor.map
      ((cy.inv.as.app W).toNatTrans.app v ≫ 𝟙 _ ≫ 𝟙 _) ≫ 𝟙 _ ≫
      (cb.inv.as.app W).toNatTrans.app v₁ ≫ 𝟙 _ = _
    simp only [Category.id_comp, Category.comp_id]
  change (h.app W).toFunctor.map ((g.app W).toFunctor.map
    ((𝟙 _ ≫ 𝟙 _) ≫ (cs.hom.as.app W).toNatTrans.app v ≫ 𝟙 _ ≫
      (ez.inv.as.app W).toNatTrans.app v)) ≫
      𝟙 _ ≫ ((((z ≫ r) ≫ t).app W).toFunctor.obj v).iso.hom ≫ 𝟙 _ =
    𝟙 _ ≫ (cx.inv.as.app W).toNatTrans.app v₂ ≫ 𝟙 _ ≫
      (a.app W).toFunctor.map ((𝟙 _ ≫ 𝟙 _) ≫
        (d.inv.as.app W).toNatTrans.app v ≫ (eq.inv.as.app W).toNatTrans.app v)
  rw [hz, hq, hp]
  simp only [Category.comp_id, Category.id_comp]
  erw [Category.comp_id ((cs.hom.as.app W).toNatTrans.app v),
    Category.comp_id ((d.inv.as.app W).toNatTrans.app v)]
  have hd : (d.hom.as.app W).toNatTrans.app v ≫ (d.inv.as.app W).toNatTrans.app v = 𝟙 _ :=
    congrArg (fun t => (t.as.app W).toNatTrans.app v) d.hom_inv_id
  dsimp only [v₁, v₂]
  rw [← hw]
  simp only [Category.assoc]
  rw [← CategoryTheory.Functor.map_comp, hd]
  erw [(a.app W).toFunctor.map_id _, Category.comp_id]

end HodgeAtoms.Stack
