module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.is_mixed_stable_map_target_map
public import HodgeAtoms.Nodes.Concepts.virtual_class_equivalence_transport.cube_map
import HodgeAtoms.Nodes.Concepts.virtual_class_equivalence_transport.cube_map.obj
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat

public section

open CategoryTheory Limits Opposite Bicategory AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

variable {M₁ M₂ C₁ C₂ B₁ B₂ : SchPseudofunctor.{0}}

/-- Paste the comparison on families with the forgetful square. -/
theorem mixedForgetful_paste (m : M₂ ⟶ M₁) (f : C₂ ⟶ C₁) (g : B₂ ⟶ B₁)
    (u : M₂ ⟶ C₂) (v : M₁ ⟶ C₁) (p : C₂ ⟶ B₂) (q : C₁ ⟶ B₁)
    (l : m ≫ v ≅ u ≫ f) (r : f ≫ q ≅ p ≫ g) :
    ∃ e : m ≫ v ≫ q ≅ (u ≫ p) ≫ g, ∀ T (x : M₂.obj T),
      (e.hom.as.app T).toNatTrans.app x =
        (q.app T).toFunctor.map ((l.hom.as.app T).toNatTrans.app x) ≫
          (r.hom.as.app T).toNatTrans.app ((u.app T).toFunctor.obj x) := by
  refine ⟨(α_ m v q).symm ≪≫ whiskerRightIso l q ≪≫ (α_ u f q) ≪≫
    whiskerLeftIso u r ≪≫ (α_ u p g).symm, ?_⟩
  intro T x
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Pseudofunctor.StrongTrans.homCategory_comp_as_app,
    Pseudofunctor.StrongTrans.whiskerLeft_as_app,
    Pseudofunctor.StrongTrans.whiskerRight_as_app,
    Pseudofunctor.StrongTrans.associator_hom_as_app,
    Pseudofunctor.StrongTrans.associator_inv_as_app, Cat.Hom₂.comp_app,
    Cat.whiskerLeft_app, Cat.whiskerRight_app,
    Cat.associator_hom_toNatTrans, Cat.associator_inv_toNatTrans,
    Functor.associator_hom_app, Functor.associator_inv_app]
  erw [Category.id_comp, Category.id_comp, Category.comp_id]

/-- Values in a scheme are unchanged by transport of the second object
of the categorical pullback along a compatible isomorphism. -/
theorem twoFiberProductCubeMap_object_eq
    (p₁ : M₁ ⟶ B₁) (q₁ : C₁ ⟶ B₁) (p₂ : M₂ ⟶ B₂) (q₂ : C₂ ⟶ B₂)
    (m : M₂ ⟶ M₁) (c : C₂ ⟶ C₁) (b : B₂ ⟶ B₁)
    (e : m ≫ p₁ ≅ p₂ ≫ b) (d : c ≫ q₁ ≅ q₂ ≫ b)
    {Y : Scheme.{0}} (F : twoFiberProduct p₁ q₁ ⟶ (schemeStack Y).toSchPseudofunctor)
    (T : Scheme.{0}) (x : (twoFiberProduct p₂ q₂).obj ⟨op T⟩)
    (y : C₁.obj ⟨op T⟩)
    (i : (p₁.app ⟨op T⟩).toFunctor.obj ((m.app ⟨op T⟩).toFunctor.obj x.fst) ≅
      (q₁.app ⟨op T⟩).toFunctor.obj y)
    (j : (c.app ⟨op T⟩).toFunctor.obj x.snd ≅ y)
    (h : (e.hom.as.app ⟨op T⟩).toNatTrans.app x.fst ≫
      (b.app ⟨op T⟩).toFunctor.map x.iso.hom ≫
      (d.inv.as.app ⟨op T⟩).toNatTrans.app x.snd ≫
      (q₁.app ⟨op T⟩).toFunctor.map j.hom = i.hom) :
    (((twoFiberProductCubeMap p₁ q₁ p₂ q₂ m c b e d ≫ F).app ⟨op T⟩).toFunctor.obj x).down.as =
      ((F.app ⟨op T⟩).toFunctor.obj ⟨(m.app ⟨op T⟩).toFunctor.obj x.fst, y, i⟩).down.as := by
  simp only [Pseudofunctor.StrongTrans.comp_app, Cat.Hom.comp_toFunctor, Functor.comp_obj,
    twoFiberProductCubeMap_obj]
  refine Discrete.eq_of_hom ((F.app ⟨op T⟩).toFunctor.map (X := _) (Y := _) ?_)
  refine ⟨𝟙 _, j.hom, ?_⟩
  simp only [CategoryTheory.Functor.map_id, Category.id_comp, Iso.trans_hom, Iso.symm_hom,
    Iso.app_hom, Iso.app_inv, Cat.Hom.toNatIso_hom, Cat.Hom.toNatIso_inv,
    Pseudofunctor.StrongTrans.isoApp_hom, Pseudofunctor.StrongTrans.isoApp_inv,
    Functor.mapIso_hom, Category.assoc]
  exact h.symm

end HodgeAtoms.Stack
