module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf1.scalar_zero_section_naturality
import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf1.scalar_zero_section_naturality.api
import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf1.total_stack_restriction.api

public noncomputable section

open CategoryTheory Bicategory Opposite Limits
open scoped Pseudofunctor.StrongTrans
open Pseudofunctor.CoGrothendieck (ι forget cartesianLift)

universe vc uc v u w

namespace HodgeAtoms.Stack

variable {C : Type uc} [Category.{vc} C]
  (R : Cᵒᵖ ⥤ CommRingCat.{w})
  (X : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v, u})

variable {R X}
  {P : Pseudofunctor (LocallyDiscrete X.CoGrothendieckᵒᵖ) Cat.{v, u}}
  {J : GrothendieckTopology X.CoGrothendieck}
  {hR : Presheaf.IsSheaf J ((forget X).op ⋙ R)}
  (L : StructureSheafLinearPicardStack J ⟨(forget X).op ⋙ R, hR⟩ P)

set_option quotPrecheck false

set_option backward.isDefEq.respectTransparency false in
@[blueprint "scalar_zero_section_coherence_identity_fiber"]
theorem scalarZeroRestriction_identity_fiber
    (a : LocallyDiscrete Cᵒᵖ) (x : X.obj ⟨op (unop a.as)⟩)
    (hbase :
      (((Cat.Hom.isoMk (scalarZeroRestriction L (𝟙 a.as.unop))).hom ≫
        (scalarZeroApp L a.as.unop).toCatHom ◁ ((totalStack P).mapId a).hom).toNatTrans.app x).base =
      (((X.mapId a).hom ▷ (scalarZeroApp L a.as.unop).toCatHom ≫
        (λ_ ((scalarZeroApp L a.as.unop).toCatHom)).hom ≫
          (ρ_ ((scalarZeroApp L a.as.unop).toCatHom)).inv).toNatTrans.app x).base) :
    (((Cat.Hom.isoMk (scalarZeroRestriction L (𝟙 a.as.unop))).hom ≫
        (scalarZeroApp L a.as.unop).toCatHom ◁ ((totalStack P).mapId a).hom).toNatTrans.app x).fiber =
      ((((X.mapId a).hom ▷ (scalarZeroApp L a.as.unop).toCatHom ≫
        (λ_ ((scalarZeroApp L a.as.unop).toCatHom)).hom ≫
          (ρ_ ((scalarZeroApp L a.as.unop).toCatHom)).inv).toNatTrans.app x).fiber ≫
        eqToHom (hbase ▸ rfl)) := by
  have hHom :
      ((Cat.Hom.isoMk (scalarZeroRestriction L (𝟙 a.as.unop))).hom ≫
          (scalarZeroApp L a.as.unop).toCatHom ◁ ((totalStack P).mapId a).hom).toNatTrans.app x =
        ((X.mapId a).hom ▷ (scalarZeroApp L a.as.unop).toCatHom ≫
          (λ_ ((scalarZeroApp L a.as.unop).toCatHom)).hom ≫
            (ρ_ ((scalarZeroApp L a.as.unop).toCatHom)).inv).toNatTrans.app x := by
    simp only [Cat.Hom₂.comp_app]
    simp only [Cat.Hom.isoMk_hom, NatTrans.toCatHom₂, scalarZeroRestriction_hom_app]
    simp only [Cat.whiskerLeft_app, Cat.whiskerRight_app,
      Cat.leftUnitor_hom_app, Cat.rightUnitor_inv_app]
    simp only [eqToHom_refl, Category.comp_id]
    letI := L.monoidal
    letI := (L.restrictionMonoidal : ∀ {c d : LocallyDiscrete X.CoGrothendieckᵒᵖ} (f : c ⟶ d),
      (P.map f).toFunctor.Monoidal)
    have h1 : (scalarZeroRestrictionApp L (𝟙 (unop a.as)) x).hom.base = 𝟙 _ := rfl
    have hB : (((totalStack P).mapId a).hom.toNatTrans.app
        ((scalarZeroApp L (unop a.as)).toCatHom.toFunctor.obj x)).base =
        (X.mapId a).hom.toNatTrans.app x := rfl
    have hQmapComp : ∀ {x y z : X.obj ⟨op (unop a.as)⟩} (f : x ⟶ y) (g : y ⟶ z)
        (p : P.obj ⟨op ⟨unop a.as, z⟩⟩),
        (((ι X (unop a.as)).op.toPseudofunctor.comp P).mapComp g.op.toLoc f.op.toLoc).inv.toNatTrans.app p =
          (pbComp ((ι X (unop a.as)).map f) ((ι X (unop a.as)).map g) p).inv ≫
            pbEq (CategoryTheory.Functor.map_comp (ι X (unop a.as)) f g).symm p := by
      intro x y z f g p
      rw [Pseudofunctor.comp_mapComp]
      simp only [Iso.trans_inv, Cat.Hom₂.comp_app]
      change (pbComp ((ι X (unop a.as)).map f) ((ι X (unop a.as)).map g) p).inv ≫
          (P.map₂ (((ι X (unop a.as)).op.toPseudofunctor.mapComp g.op.toLoc f.op.toLoc).inv)).toNatTrans.app p = _
      congr 1
      have hmap : ((ι X (unop a.as)).op.toPseudofunctor.mapComp g.op.toLoc f.op.toLoc).inv =
          eqToHom (by
            change ((ι X (unop a.as)).map f ≫ (ι X (unop a.as)).map g).op.toLoc =
              ((ι X (unop a.as)).map (f ≫ g)).op.toLoc
            rw [CategoryTheory.Functor.map_comp]) := by
        apply Subsingleton.elim
      rw [hmap, PrelaxFunctor.map₂_eqToHom]
      simp [pbEq]
    have hεgen : ∀ {u v : (ι X (unop a.as)).obj ((X.map (𝟙 (unop a.as)).op.toLoc).toFunctor.obj x) ⟶
        (ι X (unop a.as)).obj x} (h : u = v),
        (letI := L.restrictionMonoidal u.op.toLoc;
          Functor.LaxMonoidal.ε (P.map u.op.toLoc).toFunctor) ≫
          eqToHom (congrArg (fun f => (P.map f.op.toLoc).toFunctor.obj
            (MonoidalCategoryStruct.tensorUnit _)) h) =
        (letI := L.restrictionMonoidal v.op.toLoc;
          Functor.LaxMonoidal.ε (P.map v.op.toLoc).toFunctor) := by
      intro u v h
      subst h
      simp
    have hpbInv : ∀ {u v w : X.CoGrothendieck} (α : u ⟶ v) {β β' : v ⟶ w} (hβ : β = β')
        (p : P.obj ⟨op w⟩),
        (P.map α.op.toLoc).toFunctor.map (pbEq hβ p) ≫ (pbComp α β' p).inv =
          (pbComp α β p).inv ≫ pbEq (congrArg (α ≫ ·) hβ) p := by
      intro u v w α β β' hβ p
      subst hβ
      simp [pbEq]
    have hmid : ∀ {α : (ι X (unop a.as)).obj ((X.map (𝟙 (unop a.as)).op.toLoc).toFunctor.obj x) ⟶
        (ι X (unop a.as)).obj ((X.map (𝟙 (unop a.as)).op.toLoc).toFunctor.obj x)}
      {β0 : (ι X (unop a.as)).obj ((X.map (𝟙 (unop a.as)).op.toLoc).toFunctor.obj x) ⟶
        (ι X (unop a.as)).obj x} (hα : α = 𝟙 _) (p : P.obj ⟨op ((ι X (unop a.as)).obj x)⟩),
        (P.mapId (((ι X (unop a.as)).op.toPseudofunctor.obj
          ⟨op ((X.map (𝟙 (unop a.as)).op.toLoc).toFunctor.obj x)⟩))).inv.toNatTrans.app
          ((P.map β0.op.toLoc).toFunctor.obj p) ≫
        eqToHom (congrArg (fun f => (P.map f.op.toLoc).toFunctor.obj
          ((P.map β0.op.toLoc).toFunctor.obj p)) hα.symm) ≫
        (pbComp α β0 p).inv =
        eqToHom (by rw [hα]; simp) := by
      intro α β0 hα p
      subst hα
      change (P.mapId ⟨op ((ι X (unop a.as)).obj
        ((X.map (𝟙 (unop a.as)).op.toLoc).toFunctor.obj x))⟩).inv.toNatTrans.app
          ((P.map β0.op.toLoc).toFunctor.obj p) ≫ _ = _
      simp [pbComp, Pseudofunctor.mapComp_id_right_inv_app, PrelaxFunctor.map₂_eqToHom,
        Strict.rightUnitor_eqToIso]
    have hfiberClean :
        (Functor.LaxMonoidal.ε (P.map (cartesianLift (F := X) x (𝟙 (unop a.as))).op.toLoc).toFunctor ≫
          (((ι X (unop a.as)).op.toPseudofunctor.comp P).mapId
            ⟨op ((X.map (𝟙 (unop a.as)).op.toLoc).toFunctor.obj x)⟩).inv.toNatTrans.app
            ((P.map (cartesianLift (F := X) x (𝟙 (unop a.as))).op.toLoc).toFunctor.obj
              (MonoidalCategoryStruct.tensorUnit _))) ≫
        (((ι X (unop a.as)).op.toPseudofunctor.comp P).map
            (𝟙 ((X.map (𝟙 (unop a.as)).op.toLoc).toFunctor.obj x)).op.toLoc).toFunctor.map
          (pbEq (cart_id (unop a.as) x) (MonoidalCategoryStruct.tensorUnit _)) ≫
        (((ι X (unop a.as)).op.toPseudofunctor.comp P).mapComp
            ((X.mapId a).hom.toNatTrans.app x).op.toLoc
            (𝟙 ((X.map (𝟙 (unop a.as)).op.toLoc).toFunctor.obj x)).op.toLoc).inv.toNatTrans.app
          (MonoidalCategoryStruct.tensorUnit (P.obj ⟨op ⟨unop a.as, x⟩⟩)) =
        Functor.LaxMonoidal.ε
            (P.map ((ι X (unop a.as)).map ((X.mapId a).hom.toNatTrans.app x)).op.toLoc).toFunctor ≫
          eqToHom (by
            change (P.map ((ι X (unop a.as)).map ((X.mapId a).hom.toNatTrans.app x)).op.toLoc).toFunctor.obj
                (MonoidalCategoryStruct.tensorUnit _) =
              (P.map ((ι X (unop a.as)).map
                ((𝟙 ((X.map (𝟙 (unop a.as)).op.toLoc).toFunctor.obj x)) ≫
                  ((X.mapId a).hom.toNatTrans.app x))).op.toLoc).toFunctor.obj
                (MonoidalCategoryStruct.tensorUnit _)
            rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_id, Category.id_comp]) := by
      simp only [hQmapComp, Pseudofunctor.comp_mapId, Iso.trans_inv, Cat.Hom₂.comp_app]
      have hmapfactor :
          (((ι X (unop a.as)).op.toPseudofunctor.comp P).map
              (𝟙 ((X.map (𝟙 (unop a.as)).op.toLoc).toFunctor.obj x)).op.toLoc).toFunctor.map
            (pbEq (cart_id (unop a.as) x) (MonoidalCategoryStruct.tensorUnit _)) =
          (P.map ((ι X (unop a.as)).map
            (𝟙 ((X.map (𝟙 (unop a.as)).op.toLoc).toFunctor.obj x))).op.toLoc).toFunctor.map
            (pbEq (cart_id (unop a.as) x) (MonoidalCategoryStruct.tensorUnit _)) := rfl
      rw [hmapfactor]
      erw [reassoc_of% hpbInv ((ι X (unop a.as)).map
        (𝟙 ((X.map (𝟙 (unop a.as)).op.toLoc).toFunctor.obj x))) (cart_id (unop a.as) x)
        (MonoidalCategoryStruct.tensorUnit _)]
      have hB2 :
          (P.map₂Iso (((ι X (unop a.as)).op.toPseudofunctor.mapId
            ⟨op ((X.map (𝟙 (unop a.as)).op.toLoc).toFunctor.obj x)⟩))).inv.toNatTrans.app
            ((P.map (cartesianLift (F := X) x (𝟙 (unop a.as))).op.toLoc).toFunctor.obj
              (MonoidalCategoryStruct.tensorUnit _)) =
          eqToHom (congrArg (fun f => (P.map f.op.toLoc).toFunctor.obj
            ((P.map (cartesianLift (F := X) x (𝟙 (unop a.as))).op.toLoc).toFunctor.obj
              (MonoidalCategoryStruct.tensorUnit _)))
            ((CategoryTheory.Functor.map_id (ι X (unop a.as))
              ((X.map (𝟙 (unop a.as)).op.toLoc).toFunctor.obj x)).symm)) := by
        simp [PrelaxFunctor.map₂Iso, PrelaxFunctor.map₂_eqToHom]
      rw [hB2]
      simp only [Category.assoc]
      erw [reassoc_of% (@hmid _ (cartesianLift (F := X) x (𝟙 (unop a.as)))
        (CategoryTheory.Functor.map_id (ι X (unop a.as))
          ((X.map (𝟙 (unop a.as)).op.toLoc).toFunctor.obj x))
        (MonoidalCategoryStruct.tensorUnit (P.obj ⟨op ⟨unop a.as, x⟩⟩)))]
      simp only [pbEq, eqToHom_trans]
      have hε := hεgen (cart_id (unop a.as) x)
      have htarget : (P.map ((ι X (unop a.as)).map ((X.mapId a).hom.toNatTrans.app x)).op.toLoc).toFunctor.obj
            (MonoidalCategoryStruct.tensorUnit _) =
          (((ι X (unop a.as)).op.toPseudofunctor.comp P).map
            ((𝟙 ((X.map (𝟙 (unop a.as)).op.toLoc).toFunctor.obj x)) ≫
              ((X.mapId a).hom.toNatTrans.app x)).op.toLoc).toFunctor.obj
            (MonoidalCategoryStruct.tensorUnit (P.obj ⟨op ⟨unop a.as, x⟩⟩)) := by
        change (P.map ((ι X (unop a.as)).map ((X.mapId a).hom.toNatTrans.app x)).op.toLoc).toFunctor.obj
            (MonoidalCategoryStruct.tensorUnit _) =
          (P.map ((ι X (unop a.as)).map
            ((𝟙 ((X.map (𝟙 (unop a.as)).op.toLoc).toFunctor.obj x)) ≫
              ((X.mapId a).hom.toNatTrans.app x))).op.toLoc).toFunctor.obj
            (MonoidalCategoryStruct.tensorUnit _)
        rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_id, Category.id_comp]
      refine Eq.trans ?_ (congrArg (· ≫ eqToHom htarget) hε)
      rw [Category.assoc, eqToHom_trans]
    refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ ?_ ?_
    · rw [Pseudofunctor.CoGrothendieck.categoryStruct_comp_base]
      have hC : ((scalarZeroApp L (unop a.as)).toCatHom.toFunctor.map
          ((X.mapId a).hom.toNatTrans.app x)).base =
          (X.mapId a).hom.toNatTrans.app x := rfl
      simp only [h1, hB, hC]
      exact Category.id_comp _
    · exact hfiberClean
  have hfiber := Pseudofunctor.CoGrothendieck.Hom.congr hHom
  exact hfiber

end HodgeAtoms.Stack
