module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.virtual_class_equivalence_transport.cube_map
import HodgeAtoms.Nodes.Concepts.virtual_class_equivalence_transport.cube_map.api

public section

open CategoryTheory Bicategory TauCeti.Stack
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

/-- Two maps of 2-fibre products of the form `twoFiberProductCubeMap` compose to the one for the
composite maps and the pasted cells. -/
theorem twoFiberProductCubeMap_comp_iso {D : Type*} [Category* D]
    {M₁ M₂ M₃ C₁ C₂ C₃ B₁ B₂ B₃ : LocallyDiscrete Dᵒᵖ ⥤ᵖ Cat.{0, 1}}
    (p₁ : M₁ ⟶ B₁) (q₁ : C₁ ⟶ B₁) (p₂ : M₂ ⟶ B₂) (q₂ : C₂ ⟶ B₂) (p₃ : M₃ ⟶ B₃) (q₃ : C₃ ⟶ B₃)
    (m : M₂ ⟶ M₁) (c : C₂ ⟶ C₁) (b : B₂ ⟶ B₁) (e : m ≫ p₁ ≅ p₂ ≫ b) (d : c ≫ q₁ ≅ q₂ ≫ b)
    (m' : M₃ ⟶ M₂) (c' : C₃ ⟶ C₂) (b' : B₃ ⟶ B₂) (e' : m' ≫ p₂ ≅ p₃ ≫ b')
    (d' : c' ≫ q₂ ≅ q₃ ≫ b') :
    Nonempty (twoFiberProductCubeMap p₂ q₂ p₃ q₃ m' c' b' e' d' ≫
        twoFiberProductCubeMap p₁ q₁ p₂ q₂ m c b e d ≅
      twoFiberProductCubeMap p₁ q₁ p₃ q₃ (m' ≫ m) (c' ≫ c) (b' ≫ b)
        ((α_ m' m p₁) ≪≫ whiskerLeftIso m' e ≪≫ (α_ m' p₂ b).symm ≪≫ whiskerRightIso e' b ≪≫
          (α_ p₃ b' b))
        ((α_ c' c q₁) ≪≫ whiskerLeftIso c' d ≪≫ (α_ c' q₂ b).symm ≪≫ whiskerRightIso d' b ≪≫
          (α_ q₃ b' b))) := by
  set E := (α_ m' m p₁) ≪≫ whiskerLeftIso m' e ≪≫ (α_ m' p₂ b).symm ≪≫ whiskerRightIso e' b ≪≫
    (α_ p₃ b' b) with hE
  set D' := (α_ c' c q₁) ≪≫ whiskerLeftIso c' d ≪≫ (α_ c' q₂ b).symm ≪≫ whiskerRightIso d' b ≪≫
    (α_ q₃ b' b) with hD
  rw [twoFiberProductCubeMap_def p₂ q₂ p₃ q₃ m' c' b' e' d',
    twoFiberProductCubeMap_def p₁ q₁ p₂ q₂ m c b e d,
    twoFiberProductCubeMap_def p₁ q₁ p₃ q₃ (m' ≫ m) (c' ≫ c) (b' ≫ b) _ _]
  set s := twoFiberProduct.liftCompFst p₁ q₁ (twoFiberProduct.fst p₂ q₂ ≫ m)
    (twoFiberProduct.snd p₂ q₂ ≫ c)
    (twoFiberProductCubeCell p₁ q₁ p₂ q₂ m c b e d) with hs
  set s' := twoFiberProduct.liftCompFst p₂ q₂ (twoFiberProduct.fst p₃ q₃ ≫ m')
    (twoFiberProduct.snd p₃ q₃ ≫ c')
    (twoFiberProductCubeCell p₂ q₂ p₃ q₃ m' c' b' e' d') with hs'
  set s'' := twoFiberProduct.liftCompFst p₁ q₁ (twoFiberProduct.fst p₃ q₃ ≫ (m' ≫ m))
    (twoFiberProduct.snd p₃ q₃ ≫ (c' ≫ c))
    (twoFiberProductCubeCell p₁ q₁ p₃ q₃ (m' ≫ m) (c' ≫ c) (b' ≫ b) E D') with hs''
  set r := twoFiberProduct.liftCompSnd p₁ q₁ (twoFiberProduct.fst p₂ q₂ ≫ m)
    (twoFiberProduct.snd p₂ q₂ ≫ c)
    (twoFiberProductCubeCell p₁ q₁ p₂ q₂ m c b e d) with hr
  set r' := twoFiberProduct.liftCompSnd p₂ q₂ (twoFiberProduct.fst p₃ q₃ ≫ m')
    (twoFiberProduct.snd p₃ q₃ ≫ c')
    (twoFiberProductCubeCell p₂ q₂ p₃ q₃ m' c' b' e' d') with hr'
  set r'' := twoFiberProduct.liftCompSnd p₁ q₁ (twoFiberProduct.fst p₃ q₃ ≫ (m' ≫ m))
    (twoFiberProduct.snd p₃ q₃ ≫ (c' ≫ c))
    (twoFiberProductCubeCell p₁ q₁ p₃ q₃ (m' ≫ m) (c' ≫ c) (b' ≫ b) E D') with hr''
  set e1 : (((twoFiberProduct.lift p₂ q₂ (twoFiberProduct.fst p₃ q₃ ≫ m') (twoFiberProduct.snd p₃ q₃ ≫ c') (twoFiberProductCubeCell p₂ q₂ p₃ q₃ m' c' b' e' d')) ≫ (twoFiberProduct.lift p₁ q₁ (twoFiberProduct.fst p₂ q₂ ≫ m) (twoFiberProduct.snd p₂ q₂ ≫ c) (twoFiberProductCubeCell p₁ q₁ p₂ q₂ m c b e d))) ≫ twoFiberProduct.fst p₁ q₁) ≅ ((twoFiberProduct.lift p₁ q₁ (twoFiberProduct.fst p₃ q₃ ≫ (m' ≫ m)) (twoFiberProduct.snd p₃ q₃ ≫ (c' ≫ c)) (twoFiberProductCubeCell p₁ q₁ p₃ q₃ (m' ≫ m) (c' ≫ c) (b' ≫ b) E D')) ≫ twoFiberProduct.fst p₁ q₁) :=
    (α_ (twoFiberProduct.lift p₂ q₂ (twoFiberProduct.fst p₃ q₃ ≫ m') (twoFiberProduct.snd p₃ q₃ ≫ c') (twoFiberProductCubeCell p₂ q₂ p₃ q₃ m' c' b' e' d')) (twoFiberProduct.lift p₁ q₁ (twoFiberProduct.fst p₂ q₂ ≫ m) (twoFiberProduct.snd p₂ q₂ ≫ c) (twoFiberProductCubeCell p₁ q₁ p₂ q₂ m c b e d)) (twoFiberProduct.fst p₁ q₁)) ≪≫ whiskerLeftIso (twoFiberProduct.lift p₂ q₂ (twoFiberProduct.fst p₃ q₃ ≫ m') (twoFiberProduct.snd p₃ q₃ ≫ c') (twoFiberProductCubeCell p₂ q₂ p₃ q₃ m' c' b' e' d')) s ≪≫
      (α_ (twoFiberProduct.lift p₂ q₂ (twoFiberProduct.fst p₃ q₃ ≫ m') (twoFiberProduct.snd p₃ q₃ ≫ c') (twoFiberProductCubeCell p₂ q₂ p₃ q₃ m' c' b' e' d')) (twoFiberProduct.fst p₂ q₂) m).symm ≪≫ whiskerRightIso s' m ≪≫
      (α_ (twoFiberProduct.fst p₃ q₃) m' m) ≪≫ s''.symm with he1
  set e2 : (((twoFiberProduct.lift p₂ q₂ (twoFiberProduct.fst p₃ q₃ ≫ m') (twoFiberProduct.snd p₃ q₃ ≫ c') (twoFiberProductCubeCell p₂ q₂ p₃ q₃ m' c' b' e' d')) ≫ (twoFiberProduct.lift p₁ q₁ (twoFiberProduct.fst p₂ q₂ ≫ m) (twoFiberProduct.snd p₂ q₂ ≫ c) (twoFiberProductCubeCell p₁ q₁ p₂ q₂ m c b e d))) ≫ twoFiberProduct.snd p₁ q₁) ≅ ((twoFiberProduct.lift p₁ q₁ (twoFiberProduct.fst p₃ q₃ ≫ (m' ≫ m)) (twoFiberProduct.snd p₃ q₃ ≫ (c' ≫ c)) (twoFiberProductCubeCell p₁ q₁ p₃ q₃ (m' ≫ m) (c' ≫ c) (b' ≫ b) E D')) ≫ twoFiberProduct.snd p₁ q₁) :=
    (α_ (twoFiberProduct.lift p₂ q₂ (twoFiberProduct.fst p₃ q₃ ≫ m') (twoFiberProduct.snd p₃ q₃ ≫ c') (twoFiberProductCubeCell p₂ q₂ p₃ q₃ m' c' b' e' d')) (twoFiberProduct.lift p₁ q₁ (twoFiberProduct.fst p₂ q₂ ≫ m) (twoFiberProduct.snd p₂ q₂ ≫ c) (twoFiberProductCubeCell p₁ q₁ p₂ q₂ m c b e d)) (twoFiberProduct.snd p₁ q₁)) ≪≫ whiskerLeftIso (twoFiberProduct.lift p₂ q₂ (twoFiberProduct.fst p₃ q₃ ≫ m') (twoFiberProduct.snd p₃ q₃ ≫ c') (twoFiberProductCubeCell p₂ q₂ p₃ q₃ m' c' b' e' d')) r ≪≫
      (α_ (twoFiberProduct.lift p₂ q₂ (twoFiberProduct.fst p₃ q₃ ≫ m') (twoFiberProduct.snd p₃ q₃ ≫ c') (twoFiberProductCubeCell p₂ q₂ p₃ q₃ m' c' b' e' d')) (twoFiberProduct.snd p₂ q₂) c).symm ≪≫ whiskerRightIso r' c ≪≫
      (α_ (twoFiberProduct.snd p₃ q₃) c' c) ≪≫ r''.symm with he2
  have liftCompFst_hom_app {F G H K : Pseudofunctor (LocallyDiscrete Dᵒᵖ) Cat.{0, 1}}
      (α : F ⟶ H) (β : G ⟶ H) (c₁ : K ⟶ F) (d₁ : K ⟶ G) (e₁ : c₁ ≫ α ≅ d₁ ≫ β)
      (X : LocallyDiscrete Dᵒᵖ) (k : K.obj X) :
      ((twoFiberProduct.liftCompFst α β c₁ d₁ e₁).hom.as.app X).toNatTrans.app k = 𝟙 _ := rfl
  have liftCompFst_inv_app {F G H K : Pseudofunctor (LocallyDiscrete Dᵒᵖ) Cat.{0, 1}}
      (α : F ⟶ H) (β : G ⟶ H) (c₁ : K ⟶ F) (d₁ : K ⟶ G) (e₁ : c₁ ≫ α ≅ d₁ ≫ β)
      (X : LocallyDiscrete Dᵒᵖ) (k : K.obj X) :
      ((twoFiberProduct.liftCompFst α β c₁ d₁ e₁).inv.as.app X).toNatTrans.app k = 𝟙 _ := rfl
  have liftCompSnd_hom_app {F G H K : Pseudofunctor (LocallyDiscrete Dᵒᵖ) Cat.{0, 1}}
      (α : F ⟶ H) (β : G ⟶ H) (c₁ : K ⟶ F) (d₁ : K ⟶ G) (e₁ : c₁ ≫ α ≅ d₁ ≫ β)
      (X : LocallyDiscrete Dᵒᵖ) (k : K.obj X) :
      ((twoFiberProduct.liftCompSnd α β c₁ d₁ e₁).hom.as.app X).toNatTrans.app k = 𝟙 _ := rfl
  have liftCompSnd_inv_app {F G H K : Pseudofunctor (LocallyDiscrete Dᵒᵖ) Cat.{0, 1}}
      (α : F ⟶ H) (β : G ⟶ H) (c₁ : K ⟶ F) (d₁ : K ⟶ G) (e₁ : c₁ ≫ α ≅ d₁ ≫ β)
      (X : LocallyDiscrete Dᵒᵖ) (k : K.obj X) :
      ((twoFiberProduct.liftCompSnd α β c₁ d₁ e₁).inv.as.app X).toNatTrans.app k = 𝟙 _ := rfl
  have he1_app (X : LocallyDiscrete Dᵒᵖ) (x : (twoFiberProduct p₃ q₃).obj X) :
      (e1.hom.as.app X).toNatTrans.app x = 𝟙 _ := by
    rw [he1, hs, hs', hs'']
    simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
      Pseudofunctor.StrongTrans.homCategory_comp_as_app,
      Pseudofunctor.StrongTrans.whiskerLeft_as_app,
      Pseudofunctor.StrongTrans.whiskerRight_as_app,
      Pseudofunctor.StrongTrans.associator_hom_as_app,
      Pseudofunctor.StrongTrans.associator_inv_as_app]
    repeat erw [Cat.Hom₂.comp_app]
    erw [Cat.whiskerLeft_app]
    erw [Cat.whiskerRight_app]
    erw [Cat.associator_hom_toNatTrans]
    erw [CategoryTheory.Functor.associator_hom_app]
    repeat erw [liftCompFst_hom_app]
    erw [CategoryTheory.Functor.map_id]
    repeat erw [Category.id_comp]
    rfl
  have he2_app (X : LocallyDiscrete Dᵒᵖ) (x : (twoFiberProduct p₃ q₃).obj X) :
      (e2.hom.as.app X).toNatTrans.app x = 𝟙 _ := by
    rw [he2, hr, hr', hr'']
    simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
      Pseudofunctor.StrongTrans.homCategory_comp_as_app,
      Pseudofunctor.StrongTrans.whiskerLeft_as_app,
      Pseudofunctor.StrongTrans.whiskerRight_as_app,
      Pseudofunctor.StrongTrans.associator_hom_as_app,
      Pseudofunctor.StrongTrans.associator_inv_as_app]
    repeat erw [Cat.Hom₂.comp_app]
    erw [Cat.whiskerLeft_app]
    erw [Cat.whiskerRight_app]
    erw [Cat.associator_hom_toNatTrans]
    erw [CategoryTheory.Functor.associator_hom_app]
    repeat erw [liftCompSnd_hom_app]
    erw [CategoryTheory.Functor.map_id]
    repeat erw [Category.id_comp]
    rfl
  have w : e1.hom ▷ p₁ ≫ (α_ (twoFiberProduct.lift p₁ q₁ (twoFiberProduct.fst p₃ q₃ ≫ (m' ≫ m)) (twoFiberProduct.snd p₃ q₃ ≫ (c' ≫ c)) (twoFiberProductCubeCell p₁ q₁ p₃ q₃ (m' ≫ m) (c' ≫ c) (b' ≫ b) E D')) (twoFiberProduct.fst p₁ q₁) p₁).hom ≫
        (twoFiberProduct.lift p₁ q₁ (twoFiberProduct.fst p₃ q₃ ≫ (m' ≫ m)) (twoFiberProduct.snd p₃ q₃ ≫ (c' ≫ c)) (twoFiberProductCubeCell p₁ q₁ p₃ q₃ (m' ≫ m) (c' ≫ c) (b' ≫ b) E D')) ◁ (twoFiberProduct.iso p₁ q₁).hom ≫ (α_ (twoFiberProduct.lift p₁ q₁ (twoFiberProduct.fst p₃ q₃ ≫ (m' ≫ m)) (twoFiberProduct.snd p₃ q₃ ≫ (c' ≫ c)) (twoFiberProductCubeCell p₁ q₁ p₃ q₃ (m' ≫ m) (c' ≫ c) (b' ≫ b) E D')) (twoFiberProduct.snd p₁ q₁) q₁).inv =
      (α_ ((twoFiberProduct.lift p₂ q₂ (twoFiberProduct.fst p₃ q₃ ≫ m') (twoFiberProduct.snd p₃ q₃ ≫ c') (twoFiberProductCubeCell p₂ q₂ p₃ q₃ m' c' b' e' d')) ≫ (twoFiberProduct.lift p₁ q₁ (twoFiberProduct.fst p₂ q₂ ≫ m) (twoFiberProduct.snd p₂ q₂ ≫ c) (twoFiberProductCubeCell p₁ q₁ p₂ q₂ m c b e d))) (twoFiberProduct.fst p₁ q₁) p₁).hom ≫ ((twoFiberProduct.lift p₂ q₂ (twoFiberProduct.fst p₃ q₃ ≫ m') (twoFiberProduct.snd p₃ q₃ ≫ c') (twoFiberProductCubeCell p₂ q₂ p₃ q₃ m' c' b' e' d')) ≫ (twoFiberProduct.lift p₁ q₁ (twoFiberProduct.fst p₂ q₂ ≫ m) (twoFiberProduct.snd p₂ q₂ ≫ c) (twoFiberProductCubeCell p₁ q₁ p₂ q₂ m c b e d))) ◁
        (twoFiberProduct.iso p₁ q₁).hom ≫ (α_ ((twoFiberProduct.lift p₂ q₂ (twoFiberProduct.fst p₃ q₃ ≫ m') (twoFiberProduct.snd p₃ q₃ ≫ c') (twoFiberProductCubeCell p₂ q₂ p₃ q₃ m' c' b' e' d')) ≫ (twoFiberProduct.lift p₁ q₁ (twoFiberProduct.fst p₂ q₂ ≫ m) (twoFiberProduct.snd p₂ q₂ ≫ c) (twoFiberProductCubeCell p₁ q₁ p₂ q₂ m c b e d))) (twoFiberProduct.snd p₁ q₁) q₁).inv ≫
      e2.hom ▷ q₁ := by
    rw [hE, hD]
    ext T x
    simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom,
      whiskerRightIso_hom,
      Bicategory.comp_whiskerLeft, Bicategory.whiskerLeft_comp,
      Bicategory.comp_whiskerRight, Bicategory.whiskerRight_comp,
      Pseudofunctor.StrongTrans.homCategory_comp_as_app,
      Pseudofunctor.StrongTrans.whiskerLeft_as_app,
      Pseudofunctor.StrongTrans.whiskerRight_as_app,
      Pseudofunctor.StrongTrans.associator_hom_as_app,
      Pseudofunctor.StrongTrans.associator_inv_as_app,
      Pseudofunctor.StrongTrans.isoMk_hom_as_app,
      Pseudofunctor.StrongTrans.comp_app,
      twoFiberProduct.whiskerLeft_lift_iso_hom,
      twoFiberProductCubeCell_def,
      CategoryTheory.Cat.Hom.comp_obj, CategoryTheory.Cat.Hom.comp_map,
      CategoryTheory.Functor.map_id, CategoryTheory.Functor.comp_obj,
      CategoryTheory.Functor.comp_map, CategoryTheory.Functor.map_comp,
      Category.id_comp, Category.comp_id, Category.assoc,
      Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app,
      Cat.associator_hom_toNatTrans, Cat.associator_inv_toNatTrans,
      CategoryTheory.Functor.associator_hom_app, CategoryTheory.Functor.associator_inv_app,
      twoFiberProduct.fst_app_toFunctor, twoFiberProduct.snd_app_toFunctor,
      twoFiberProduct.lift_app_toFunctor,
      twoFiberProduct.liftApp_obj_fst, twoFiberProduct.liftApp_obj_snd,
      twoFiberProduct.liftApp_obj_iso,
      twoFiberProduct.map_obj_fst', twoFiberProduct.map_obj_snd',
      twoFiberProduct.iso_hom_as_app_toNatTrans_app,
      Iso.refl_hom, Cat.Hom₂.id_app,
      he1_app, he2_app]
    repeat erw [Bicategory.whiskerRightIso_inv, Bicategory.whiskerLeftIso_inv]
    repeat erw [Pseudofunctor.StrongTrans.whiskerRight_as_app,
      Pseudofunctor.StrongTrans.whiskerLeft_as_app]
    repeat erw [Cat.whiskerRight_app, Cat.whiskerLeft_app]
    erw [he1_app, he2_app]
    simp only [liftCompFst_hom_app, liftCompFst_inv_app,
      liftCompSnd_hom_app, liftCompSnd_inv_app]
    repeat erw [CategoryTheory.Functor.map_id]
    repeat erw [Category.id_comp]
    repeat erw [twoFiberProduct.lift_app_toFunctor]
    repeat erw [CategoryTheory.Limits.CategoricalPullback.π₁_obj,
      CategoryTheory.Limits.CategoricalPullback.π₂_obj,
      twoFiberProduct.fst_app_toFunctor, twoFiberProduct.snd_app_toFunctor]
    repeat erw [twoFiberProduct.liftApp_obj_fst, twoFiberProduct.liftApp_obj_snd,
      twoFiberProduct.liftApp_obj_iso]
    repeat erw [Pseudofunctor.StrongTrans.comp_app,
      CategoryTheory.Cat.Hom.comp_obj, CategoryTheory.Cat.Hom.comp_map]
    simp only [twoFiberProduct.iso_hom_as_app_toNatTrans_app,
      twoFiberProduct.liftIso_hom]
    repeat erw [twoFiberProductCubeCell_def]
    repeat erw [Pseudofunctor.StrongTrans.whiskerRightIso_hom,
      Pseudofunctor.StrongTrans.whiskerLeftIso_hom]
    repeat erw [Pseudofunctor.StrongTrans.whiskerRight_as_app,
      Pseudofunctor.StrongTrans.whiskerLeft_as_app]
    repeat erw [Cat.whiskerRight_app, Cat.whiskerLeft_app]
    repeat erw [CategoryTheory.Functor.associator_hom_app,
      CategoryTheory.Functor.associator_inv_app]
    repeat erw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_id]
    repeat erw [Category.id_comp]
    simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom,
      whiskerRightIso_hom, Pseudofunctor.StrongTrans.homCategory_comp_as_app,
      Pseudofunctor.StrongTrans.whiskerLeft_as_app,
      Pseudofunctor.StrongTrans.whiskerRight_as_app,
      Pseudofunctor.StrongTrans.associator_hom_as_app,
      Pseudofunctor.StrongTrans.associator_inv_as_app,
      Pseudofunctor.StrongTrans.comp_app,
      CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_id,
      CategoryTheory.Functor.comp_obj, CategoryTheory.Functor.comp_map,
      CategoryTheory.Cat.Hom.comp_obj, CategoryTheory.Cat.Hom.comp_map,
      Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app,
      Cat.associator_hom_toNatTrans, Cat.associator_inv_toNatTrans,
      CategoryTheory.Functor.associator_hom_app, CategoryTheory.Functor.associator_inv_app,
      twoFiberProduct.fst_app_toFunctor, twoFiberProduct.snd_app_toFunctor,
      twoFiberProduct.lift_app_toFunctor, twoFiberProduct.liftApp_obj_fst,
      twoFiberProduct.liftApp_obj_snd, twoFiberProduct.liftApp_obj_iso,
      twoFiberProduct.map_obj_fst', twoFiberProduct.map_obj_snd',
      twoFiberProduct.iso_hom_as_app_toNatTrans_app, twoFiberProduct.liftIso_hom,
      Category.id_comp, Category.comp_id, Category.assoc]
    erw [Cat.whiskerLeft_app ((twoFiberProduct.fst p₃ q₃).app T) (e'.hom.as.app T) x,
      Cat.whiskerLeft_app ((twoFiberProduct.snd p₃ q₃).app T) (d'.inv.as.app T) x,
      Cat.whiskerRight_app (b'.app T) ((twoFiberProduct.iso p₃ q₃).hom.as.app T) x,
      twoFiberProduct.iso_hom_as_app_toNatTrans_app p₃ q₃ T x]
    erw [Cat.whiskerLeft_app (c'.app T) (d.inv.as.app T) (((twoFiberProduct.snd p₃ q₃).app T).toFunctor.obj x),
      Cat.whiskerLeft_app ((twoFiberProduct.snd p₂ q₂).app T) (d.inv.as.app T)
        (((twoFiberProduct.lift p₂ q₂ (twoFiberProduct.fst p₃ q₃ ≫ m') (twoFiberProduct.snd p₃ q₃ ≫ c')
          (twoFiberProductCubeCell p₂ q₂ p₃ q₃ m' c' b' e' d')).app T).toFunctor.obj x)]
    repeat erw [CategoryTheory.Functor.map_comp]
    repeat erw [CategoryTheory.Functor.map_id]
    repeat erw [Category.id_comp]
    repeat erw [Category.comp_id]
    congr 1
    exact ((Category.assoc _ _ _).trans (congrArg _ (Category.assoc _ _ _))).symm
  exact ⟨twoFiberProduct.isoMk p₁ q₁ e1 e2 w⟩

end HodgeAtoms.Stack
