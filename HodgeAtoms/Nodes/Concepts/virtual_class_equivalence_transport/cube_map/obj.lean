module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.virtual_class_equivalence_transport.cube_map
import HodgeAtoms.Nodes.Concepts.virtual_class_equivalence_transport.cube_map.api

public section

open CategoryTheory Bicategory TauCeti.Stack
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

variable {D : Type*} [Category* D]
  {M₁ M₂ C₁ C₂ B₁ B₂ : LocallyDiscrete Dᵒᵖ ⥤ᵖ Cat.{0, 1}}

/-- The value of `twoFiberProductCubeMap` at a point `(x, y, i)` is `(m x, c y, j)`, where `j` is
the composite of `e` at `x`, the image of `i` under `b`, and the inverse of `d` at `y`. -/
theorem twoFiberProductCubeMap_obj (p₁ : M₁ ⟶ B₁) (q₁ : C₁ ⟶ B₁) (p₂ : M₂ ⟶ B₂) (q₂ : C₂ ⟶ B₂)
    (m : M₂ ⟶ M₁) (c : C₂ ⟶ C₁) (b : B₂ ⟶ B₁) (e : m ≫ p₁ ≅ p₂ ≫ b) (d : c ≫ q₁ ≅ q₂ ≫ b)
    (T : LocallyDiscrete Dᵒᵖ) (x : (twoFiberProduct p₂ q₂).obj T) :
    ((twoFiberProductCubeMap p₁ q₁ p₂ q₂ m c b e d).app T).toFunctor.obj x =
      ⟨(m.app T).toFunctor.obj x.fst, (c.app T).toFunctor.obj x.snd,
        (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp e T)).app x.fst ≪≫
          (b.app T).toFunctor.mapIso x.iso ≪≫
          ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp d T)).app x.snd).symm⟩ := by
  have hcell (y : Limits.CategoricalPullback (p₂.app T).toFunctor (q₂.app T).toFunctor) :
      ((twoFiberProductCubeCell p₁ q₁ p₂ q₂ m c b e d).hom.as.app T).toNatTrans.app y =
        (e.hom.as.app T).toNatTrans.app (((twoFiberProduct.fst p₂ q₂).app T).toFunctor.obj y) ≫
          (b.app T).toFunctor.map y.iso.hom ≫
            (d.inv.as.app T).toNatTrans.app
              (((twoFiberProduct.snd p₂ q₂).app T).toFunctor.obj y) := by
    rw [twoFiberProductCubeCell_def]
    repeat erw [Cat.Hom₂.comp_app]
    rw [Bicategory.whiskerLeftIso_hom, Bicategory.whiskerLeftIso_hom]
    rw [Bicategory.whiskerRightIso_hom]
    rw [Iso.symm_hom, Iso.symm_hom, Iso.symm_hom]
    rw [Pseudofunctor.StrongTrans.whiskerLeft_as_app,
      Pseudofunctor.StrongTrans.whiskerLeft_as_app,
      Pseudofunctor.StrongTrans.whiskerRight_as_app]
    rw [Pseudofunctor.StrongTrans.associator_hom_as_app,
      Pseudofunctor.StrongTrans.associator_hom_as_app,
      Pseudofunctor.StrongTrans.associator_inv_as_app,
      Pseudofunctor.StrongTrans.associator_inv_as_app]
    erw [Cat.whiskerLeft_app]
    rw [show ((twoFiberProduct.snd p₂ q₂).app T ◁ d.inv.as.app T).toNatTrans.app y =
          (d.inv.as.app T).toNatTrans.app (((twoFiberProduct.snd p₂ q₂).app T).toFunctor.obj y) from
        Cat.whiskerLeft_app _ _ _]
    erw [Cat.whiskerRight_app]
    erw [Cat.associator_hom_app, Cat.associator_hom_app, Cat.associator_inv_app,
      Cat.associator_inv_app]
    erw [TauCeti.Stack.twoFiberProduct.iso_hom_as_app_toNatTrans_app]
    change 𝟙 _ ≫ (e.hom.as.app T).toNatTrans.app
            (((twoFiberProduct.fst p₂ q₂).app T).toFunctor.obj y) ≫
        𝟙 _ ≫ (b.app T).toFunctor.map y.iso.hom ≫
          𝟙 _ ≫ (d.inv.as.app T).toNatTrans.app
              (((twoFiberProduct.snd p₂ q₂).app T).toFunctor.obj y) ≫
            𝟙 _ =
        (e.hom.as.app T).toNatTrans.app (((twoFiberProduct.fst p₂ q₂).app T).toFunctor.obj y) ≫
          (b.app T).toFunctor.map y.iso.hom ≫
            (d.inv.as.app T).toNatTrans.app
              (((twoFiberProduct.snd p₂ q₂).app T).toFunctor.obj y)
    simp only [Category.id_comp]
    erw [Category.comp_id]
  rw [twoFiberProductCubeMap_def, TauCeti.Stack.twoFiberProduct.lift_app_toFunctor]
  have h : (twoFiberProduct.liftApp p₁ q₁ (twoFiberProduct.fst p₂ q₂ ≫ m)
      (twoFiberProduct.snd p₂ q₂ ≫ c) (twoFiberProductCubeCell p₁ q₁ p₂ q₂ m c b e d) T).obj x =
      ⟨(m.app T).toFunctor.obj x.fst, (c.app T).toFunctor.obj x.snd,
        twoFiberProduct.liftIso p₁ q₁ (twoFiberProduct.fst p₂ q₂ ≫ m) (twoFiberProduct.snd p₂ q₂ ≫ c)
          (twoFiberProductCubeCell p₁ q₁ p₂ q₂ m c b e d) T x⟩ := rfl
  rw [h]
  have h3 : twoFiberProduct.liftIso p₁ q₁ (twoFiberProduct.fst p₂ q₂ ≫ m)
      (twoFiberProduct.snd p₂ q₂ ≫ c) (twoFiberProductCubeCell p₁ q₁ p₂ q₂ m c b e d) T x =
      (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp e T)).app x.fst ≪≫
        (b.app T).toFunctor.mapIso x.iso ≪≫
          ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp d T)).app x.snd).symm := by
    have w : (twoFiberProduct.liftIso p₁ q₁ (twoFiberProduct.fst p₂ q₂ ≫ m)
        (twoFiberProduct.snd p₂ q₂ ≫ c) (twoFiberProductCubeCell p₁ q₁ p₂ q₂ m c b e d) T x).hom =
        ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp e T)).app x.fst ≪≫
          (b.app T).toFunctor.mapIso x.iso ≪≫
            ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp d T)).app x.snd).symm).hom := by
      change ((twoFiberProductCubeCell p₁ q₁ p₂ q₂ m c b e d).hom.as.app T |>.toNatTrans.app x) =
        (((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp e T)).app x.fst ≪≫
          (b.app T).toFunctor.mapIso x.iso ≪≫
            ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp d T)).app x.snd).symm).hom)
      rw [hcell x]
      erw [Iso.trans_hom, Iso.trans_hom, Iso.app_hom, Cat.Hom.toNatIso_hom,
        Pseudofunctor.StrongTrans.isoApp_hom, Functor.mapIso_hom, Iso.symm_hom, Iso.app_inv,
        Cat.Hom.toNatIso_inv, Pseudofunctor.StrongTrans.isoApp_inv]
      rfl
    exact Iso.ext w
  rw [h3]
  rfl

end HodgeAtoms.Stack
