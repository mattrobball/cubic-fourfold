module

public meta import HodgeAtoms.Blueprint.Attr
public import Hironaka.Scheme.ProjectiveBundle.Defs
public import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Pullback

public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle_public.stackProjectiveBundleProj
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle_public.stackProjectiveBundleSections
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_chart_yoneda_rep
import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack.api

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open CategoryTheory.Bicategory
open HodgeAtoms.SchemeEtaleZariski
open TauCeti.AlgebraicGeometry.Spaces
open scoped Pseudofunctor.StrongTrans

attribute [local instance] CategoryTheory.uliftCategory

namespace HodgeAtoms.Stack

universe u

variable {S : Scheme.{u}} (Y : StackOver S) (hY : IsDeligneMumford Y.X)
  (F : SheafOfModules.{u + 1} (structureSheaf Y.X.toSchPseudofunctor))
  {r : ℕ} (hF : EtaleModuleHasRank F r)

set_option backward.isDefEq.respectTransparency.types false in
@[blueprint "stack_projective_bundle_yoneda_unit_formula"]
theorem stackProjectiveBundleYonedaUnitFormula {T : Scheme.{u}}
    (x : StackInGroupoids.Hom (schemeStack T) Y.X) :
    let X := Y.X.toSchPseudofunctor
    let E := CategoryTheory.Pseudofunctor.yonedaEquiv.{u + 1} X T
    ∀ {c : Scheme.{u}ᵒᵖ} (s : (schemeStack T).toSchPseudofunctor.obj ⟨c⟩),
      ((E.unitIso.hom.app x).as.app ⟨c⟩).toNatTrans.app s =
        (x.app ⟨c⟩).toFunctor.map
          (eqToHom (Pseudofunctor.eq_map_obj_ofPresheaf_objEquiv_symm_id T s)) ≫
            (x.naturality (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T) c s).op.toLoc).hom.toNatTrans.app
              ((Pseudofunctor.ofPresheaf.objEquiv.{u + 1} (P := yoneda.obj T) (op T)).symm (𝟙 T)) := by
  dsimp only
  intro c s
  have htri : (Pseudofunctor.yonedaUnitApp Y.X.toSchPseudofunctor T x ⟨op T⟩).hom.toNatTrans.app
        ((Pseudofunctor.ofPresheaf.objEquiv.{u + 1} (P := yoneda.obj T) (op T)).symm (𝟙 T)) ≫
      (Y.X.toSchPseudofunctor.mapId ⟨op T⟩).hom.toNatTrans.app
        ((x.app ⟨op T⟩).toFunctor.obj
          ((Pseudofunctor.ofPresheaf.objEquiv.{u + 1} (P := yoneda.obj T) (op T)).symm (𝟙 T))) = 𝟙 _ := by
    have hnat : (x.naturality
          ((Pseudofunctor.ofPresheaf.objEquiv.{u + 1} (P := yoneda.obj T) (op T)
            ((Pseudofunctor.ofPresheaf.objEquiv.{u + 1} (P := yoneda.obj T) (op T)).symm (𝟙 T))).op.toLoc)).hom.toNatTrans.app
          ((Pseudofunctor.ofPresheaf.objEquiv.{u + 1} (P := yoneda.obj T) (op T)).symm (𝟙 T)) =
        (x.app ⟨op T⟩).toFunctor.map
          (((Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj T)).mapId ⟨op T⟩).hom.toNatTrans.app
            ((Pseudofunctor.ofPresheaf.objEquiv.{u + 1} (P := yoneda.obj T) (op T)).symm (𝟙 T))) ≫
          (Y.X.toSchPseudofunctor.mapId ⟨op T⟩).inv.toNatTrans.app
            ((x.app ⟨op T⟩).toFunctor.obj
              ((Pseudofunctor.ofPresheaf.objEquiv.{u + 1} (P := yoneda.obj T) (op T)).symm (𝟙 T))) :=
      Pseudofunctor.StrongTrans.naturality_id_hom_app x ⟨op T⟩ _
    have hdisc : eqToHom (Pseudofunctor.eq_map_obj_ofPresheaf_objEquiv_symm_id T
          ((Pseudofunctor.ofPresheaf.objEquiv.{u + 1} (P := yoneda.obj T) (op T)).symm (𝟙 T))) ≫
        (((Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj T)).mapId ⟨op T⟩).hom.toNatTrans.app
          ((Pseudofunctor.ofPresheaf.objEquiv.{u + 1} (P := yoneda.obj T) (op T)).symm (𝟙 T))) = 𝟙 _ :=
      Subsingleton.elim _ _
    have hdisc2 : (x.app ⟨op T⟩).toFunctor.map
          (eqToHom (Pseudofunctor.eq_map_obj_ofPresheaf_objEquiv_symm_id T
            ((Pseudofunctor.ofPresheaf.objEquiv.{u + 1} (P := yoneda.obj T) (op T)).symm (𝟙 T)))) ≫
        (x.app ⟨op T⟩).toFunctor.map
          (((Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj T)).mapId ⟨op T⟩).hom.toNatTrans.app
            ((Pseudofunctor.ofPresheaf.objEquiv.{u + 1} (P := yoneda.obj T) (op T)).symm (𝟙 T))) = 𝟙 _ := by
      rw [← (x.app ⟨op T⟩).toFunctor.map_comp
        (eqToHom (Pseudofunctor.eq_map_obj_ofPresheaf_objEquiv_symm_id T
          ((Pseudofunctor.ofPresheaf.objEquiv.{u + 1} (P := yoneda.obj T) (op T)).symm (𝟙 T))))
        (((Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj T)).mapId ⟨op T⟩).hom.toNatTrans.app
          ((Pseudofunctor.ofPresheaf.objEquiv.{u + 1} (P := yoneda.obj T) (op T)).symm (𝟙 T)))]
      exact (congrArg (x.app ⟨op T⟩).toFunctor.map hdisc).trans
        (CategoryTheory.Functor.map_id _ _)
    calc
      (Pseudofunctor.yonedaUnitApp Y.X.toSchPseudofunctor T x ⟨op T⟩).hom.toNatTrans.app
          ((Pseudofunctor.ofPresheaf.objEquiv.{u + 1} (P := yoneda.obj T) (op T)).symm (𝟙 T)) ≫
        (Y.X.toSchPseudofunctor.mapId ⟨op T⟩).hom.toNatTrans.app
          ((x.app ⟨op T⟩).toFunctor.obj
            ((Pseudofunctor.ofPresheaf.objEquiv.{u + 1} (P := yoneda.obj T) (op T)).symm (𝟙 T))) =
      ((x.app ⟨op T⟩).toFunctor.map
          (eqToHom (Pseudofunctor.eq_map_obj_ofPresheaf_objEquiv_symm_id T
            ((Pseudofunctor.ofPresheaf.objEquiv.{u + 1} (P := yoneda.obj T) (op T)).symm (𝟙 T)))) ≫
        (x.naturality
          ((Pseudofunctor.ofPresheaf.objEquiv.{u + 1} (P := yoneda.obj T) (op T)
            ((Pseudofunctor.ofPresheaf.objEquiv.{u + 1} (P := yoneda.obj T) (op T)).symm (𝟙 T))).op.toLoc)).hom.toNatTrans.app
          ((Pseudofunctor.ofPresheaf.objEquiv.{u + 1} (P := yoneda.obj T) (op T)).symm (𝟙 T))) ≫
        (Y.X.toSchPseudofunctor.mapId ⟨op T⟩).hom.toNatTrans.app
          ((x.app ⟨op T⟩).toFunctor.obj
            ((Pseudofunctor.ofPresheaf.objEquiv.{u + 1} (P := yoneda.obj T) (op T)).symm (𝟙 T))) :=
      congrArg (·≫ (Y.X.toSchPseudofunctor.mapId ⟨op T⟩).hom.toNatTrans.app
          ((x.app ⟨op T⟩).toFunctor.obj
            ((Pseudofunctor.ofPresheaf.objEquiv.{u + 1} (P := yoneda.obj T) (op T)).symm (𝟙 T))))
        (Pseudofunctor.yonedaUnitApp_hom_toNatTrans_app
          Y.X.toSchPseudofunctor T x ⟨op T⟩
          ((Pseudofunctor.ofPresheaf.objEquiv.{u + 1} (P := yoneda.obj T) (op T)).symm (𝟙 T)))
      _ = ((x.app ⟨op T⟩).toFunctor.map
            (eqToHom (Pseudofunctor.eq_map_obj_ofPresheaf_objEquiv_symm_id T
              ((Pseudofunctor.ofPresheaf.objEquiv.{u + 1} (P := yoneda.obj T) (op T)).symm (𝟙 T)))) ≫
          ((x.app ⟨op T⟩).toFunctor.map
              (((Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj T)).mapId ⟨op T⟩).hom.toNatTrans.app
                ((Pseudofunctor.ofPresheaf.objEquiv.{u + 1} (P := yoneda.obj T) (op T)).symm (𝟙 T))) ≫
            (Y.X.toSchPseudofunctor.mapId ⟨op T⟩).inv.toNatTrans.app
              ((x.app ⟨op T⟩).toFunctor.obj
                ((Pseudofunctor.ofPresheaf.objEquiv.{u + 1} (P := yoneda.obj T) (op T)).symm (𝟙 T))))) ≫
          (Y.X.toSchPseudofunctor.mapId ⟨op T⟩).hom.toNatTrans.app
            ((x.app ⟨op T⟩).toFunctor.obj
              ((Pseudofunctor.ofPresheaf.objEquiv.{u + 1} (P := yoneda.obj T) (op T)).symm (𝟙 T))) :=
      congrArg (fun w => ((x.app ⟨op T⟩).toFunctor.map
            (eqToHom (Pseudofunctor.eq_map_obj_ofPresheaf_objEquiv_symm_id T
              ((Pseudofunctor.ofPresheaf.objEquiv.{u + 1} (P := yoneda.obj T) (op T)).symm (𝟙 T)))) ≫ w) ≫
          (Y.X.toSchPseudofunctor.mapId ⟨op T⟩).hom.toNatTrans.app
            ((x.app ⟨op T⟩).toFunctor.obj
              ((Pseudofunctor.ofPresheaf.objEquiv.{u + 1} (P := yoneda.obj T) (op T)).symm (𝟙 T)))) hnat
      _ = (((x.app ⟨op T⟩).toFunctor.map
            (eqToHom (Pseudofunctor.eq_map_obj_ofPresheaf_objEquiv_symm_id T
              ((Pseudofunctor.ofPresheaf.objEquiv.{u + 1} (P := yoneda.obj T) (op T)).symm (𝟙 T)))) ≫
          (x.app ⟨op T⟩).toFunctor.map
            (((Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj T)).mapId ⟨op T⟩).hom.toNatTrans.app
              ((Pseudofunctor.ofPresheaf.objEquiv.{u + 1} (P := yoneda.obj T) (op T)).symm (𝟙 T)))) ≫
          (Y.X.toSchPseudofunctor.mapId ⟨op T⟩).inv.toNatTrans.app
            ((x.app ⟨op T⟩).toFunctor.obj
              ((Pseudofunctor.ofPresheaf.objEquiv.{u + 1} (P := yoneda.obj T) (op T)).symm (𝟙 T)))) ≫
          (Y.X.toSchPseudofunctor.mapId ⟨op T⟩).hom.toNatTrans.app
            ((x.app ⟨op T⟩).toFunctor.obj
              ((Pseudofunctor.ofPresheaf.objEquiv.{u + 1} (P := yoneda.obj T) (op T)).symm (𝟙 T))) := by
        simp [Category.assoc]
      _ = (𝟙 ((x.app ⟨op T⟩).toFunctor.obj
              ((Pseudofunctor.ofPresheaf.objEquiv.{u + 1} (P := yoneda.obj T) (op T)).symm (𝟙 T))) ≫
            (Y.X.toSchPseudofunctor.mapId ⟨op T⟩).inv.toNatTrans.app
              ((x.app ⟨op T⟩).toFunctor.obj
                ((Pseudofunctor.ofPresheaf.objEquiv.{u + 1} (P := yoneda.obj T) (op T)).symm (𝟙 T)))) ≫
          (Y.X.toSchPseudofunctor.mapId ⟨op T⟩).hom.toNatTrans.app
            ((x.app ⟨op T⟩).toFunctor.obj
              ((Pseudofunctor.ofPresheaf.objEquiv.{u + 1} (P := yoneda.obj T) (op T)).symm (𝟙 T))) :=
      congrArg (fun w => (w ≫ (Y.X.toSchPseudofunctor.mapId ⟨op T⟩).inv.toNatTrans.app
              ((x.app ⟨op T⟩).toFunctor.obj
                ((Pseudofunctor.ofPresheaf.objEquiv.{u + 1} (P := yoneda.obj T) (op T)).symm (𝟙 T)))) ≫
            (Y.X.toSchPseudofunctor.mapId ⟨op T⟩).hom.toNatTrans.app
              ((x.app ⟨op T⟩).toFunctor.obj
                ((Pseudofunctor.ofPresheaf.objEquiv.{u + 1} (P := yoneda.obj T) (op T)).symm (𝟙 T)))) hdisc2
      _ = 𝟙 ((x.app ⟨op T⟩).toFunctor.obj
            ((Pseudofunctor.ofPresheaf.objEquiv.{u + 1} (P := yoneda.obj T) (op T)).symm (𝟙 T))) := by
        simp [Cat.Hom.inv_hom_id_toNatTrans_app]
  have hinv : (Y.X.toSchPseudofunctor.mapId ⟨op T⟩).hom.toNatTrans.app
        ((x.app ⟨op T⟩).toFunctor.obj
          ((Pseudofunctor.ofPresheaf.objEquiv.{u + 1} (P := yoneda.obj T) (op T)).symm (𝟙 T))) =
      (Pseudofunctor.yonedaUnitApp Y.X.toSchPseudofunctor T x ⟨op T⟩).inv.toNatTrans.app
        ((Pseudofunctor.ofPresheaf.objEquiv.{u + 1} (P := yoneda.obj T) (op T)).symm (𝟙 T)) := by
    calc
      (Y.X.toSchPseudofunctor.mapId ⟨op T⟩).hom.toNatTrans.app
          ((x.app ⟨op T⟩).toFunctor.obj
            ((Pseudofunctor.ofPresheaf.objEquiv.{u + 1} (P := yoneda.obj T) (op T)).symm (𝟙 T))) =
        ((Pseudofunctor.yonedaUnitApp Y.X.toSchPseudofunctor T x ⟨op T⟩).inv.toNatTrans.app
            ((Pseudofunctor.ofPresheaf.objEquiv.{u + 1} (P := yoneda.obj T) (op T)).symm (𝟙 T)) ≫
          (Pseudofunctor.yonedaUnitApp Y.X.toSchPseudofunctor T x ⟨op T⟩).hom.toNatTrans.app
            ((Pseudofunctor.ofPresheaf.objEquiv.{u + 1} (P := yoneda.obj T) (op T)).symm (𝟙 T))) ≫
          (Y.X.toSchPseudofunctor.mapId ⟨op T⟩).hom.toNatTrans.app
            ((x.app ⟨op T⟩).toFunctor.obj
              ((Pseudofunctor.ofPresheaf.objEquiv.{u + 1} (P := yoneda.obj T) (op T)).symm (𝟙 T))) := by
        rw [Cat.Hom.inv_hom_id_toNatTrans_app, Category.id_comp]
      _ = (Pseudofunctor.yonedaUnitApp Y.X.toSchPseudofunctor T x ⟨op T⟩).inv.toNatTrans.app
            ((Pseudofunctor.ofPresheaf.objEquiv.{u + 1} (P := yoneda.obj T) (op T)).symm (𝟙 T)) ≫
          ((Pseudofunctor.yonedaUnitApp Y.X.toSchPseudofunctor T x ⟨op T⟩).hom.toNatTrans.app
              ((Pseudofunctor.ofPresheaf.objEquiv.{u + 1} (P := yoneda.obj T) (op T)).symm (𝟙 T)) ≫
            (Y.X.toSchPseudofunctor.mapId ⟨op T⟩).hom.toNatTrans.app
              ((x.app ⟨op T⟩).toFunctor.obj
                ((Pseudofunctor.ofPresheaf.objEquiv.{u + 1} (P := yoneda.obj T) (op T)).symm (𝟙 T)))) :=
        Category.assoc _ _ _
      _ = (Pseudofunctor.yonedaUnitApp Y.X.toSchPseudofunctor T x ⟨op T⟩).inv.toNatTrans.app
            ((Pseudofunctor.ofPresheaf.objEquiv.{u + 1} (P := yoneda.obj T) (op T)).symm (𝟙 T)) := by
        rw [htri, Category.comp_id]
  have htail : ((Y.X.toSchPseudofunctor.mapId ⟨op T⟩).inv.toNatTrans.app
          ((x.app ⟨op T⟩).toFunctor.obj
            ((Pseudofunctor.ofPresheaf.objEquiv.{u + 1} (P := yoneda.obj T) (op T)).symm (𝟙 T))) ≫
        ((x.naturality
            ((Pseudofunctor.ofPresheaf.objEquiv.{u + 1} (P := yoneda.obj T) (op T)
              ((Pseudofunctor.ofPresheaf.objEquiv.{u + 1} (P := yoneda.obj T) (op T)).symm (𝟙 T))).op.toLoc)).inv.toNatTrans.app
          ((Pseudofunctor.ofPresheaf.objEquiv.{u + 1} (P := yoneda.obj T) (op T)).symm (𝟙 T)))) ≫
      (x.app ⟨op T⟩).toFunctor.map
        (eqToHom (Pseudofunctor.eq_map_obj_ofPresheaf_objEquiv_symm_id T
          ((Pseudofunctor.ofPresheaf.objEquiv.{u + 1} (P := yoneda.obj T) (op T)).symm (𝟙 T))).symm) = 𝟙 _ := by
    rw [Category.assoc]
    show (Y.X.toSchPseudofunctor.mapId ⟨op T⟩).inv.toNatTrans.app
          ((x.app ⟨op T⟩).toFunctor.obj
            ((Pseudofunctor.ofPresheaf.objEquiv.{u + 1} (P := yoneda.obj T) (op T)).symm (𝟙 T))) ≫
        (Pseudofunctor.yonedaUnitApp Y.X.toSchPseudofunctor T x ⟨op T⟩).inv.toNatTrans.app
          ((Pseudofunctor.ofPresheaf.objEquiv.{u + 1} (P := yoneda.obj T) (op T)).symm (𝟙 T)) = 𝟙 _
    rw [← hinv, Cat.Hom.inv_hom_id_toNatTrans_app]
  refine Eq.trans ?_ (Pseudofunctor.yonedaUnitApp_hom_toNatTrans_app
    Y.X.toSchPseudofunctor T x ⟨c⟩ s)
  have hE : (Pseudofunctor.yonedaEquiv.{u + 1} Y.X.toSchPseudofunctor T).unitIso =
      Equivalence.adjointifyη (Pseudofunctor.yonedaUnitIso.{u + 1} Y.X.toSchPseudofunctor T)
        (Pseudofunctor.yonedaCounitIso.{u + 1} Y.X.toSchPseudofunctor T) := rfl
  rw [hE]
  simp [Equivalence.adjointifyη]
  rw [← Functor.map_comp, ← Functor.map_comp]
  refine Eq.trans ?_ (Category.comp_id
    ((x.app ⟨c⟩).toFunctor.map
        (eqToHom (Pseudofunctor.eq_map_obj_ofPresheaf_objEquiv_symm_id T s)) ≫
      (x.naturality ((Pseudofunctor.ofPresheaf.objEquiv c s).op.toLoc)).hom.toNatTrans.app
        ((Pseudofunctor.ofPresheaf.objEquiv.{u + 1} (P := yoneda.obj T) (op T)).symm (𝟙 T))))
  simp only [← Category.assoc]
  congr 1
  exact (congrArg _ htail).trans (CategoryTheory.Functor.map_id _ _)

end HodgeAtoms.Stack
