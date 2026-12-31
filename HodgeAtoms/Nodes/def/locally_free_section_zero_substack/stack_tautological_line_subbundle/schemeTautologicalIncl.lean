module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.schemeDegreeOneQuotient
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.schemeTautologicalLine
import Mathlib.CategoryTheory.Bicategory.Grothendieck
public import TauCeti.CategoryTheory.Sites.CommRingCat

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open Pseudofunctor.CoGrothendieck
open scoped MonoidalCategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

section SchemeTautological

variable {T : Scheme.{u}}

/-- The canonical tautological inclusion `𝒪(-1) ⟶ π^* E` on `P(E) = Proj_T(Sym E^∨)`,
obtained by dualizing `schemeDegreeOneQuotient` and identifying `(π^* E^∨)^∨ ≅ π^* E`. -/
def schemeTautologicalIncl (E : FiniteLocallyFreeSheaf T) :
    (schemeTautologicalLine (dualQuasicoherent E)).obj ⟶
      (Scheme.Modules.pullback
        (Scheme.Modules.projectiveBundleπ ((dualQuasicoherent E).obj : T.Modules))).obj E.obj := by
  let D := dualQuasicoherent E
  let P := Scheme.Modules.projectiveBundle (D.obj : T.Modules)
  let π := Scheme.Modules.projectiveBundleπ (D.obj : T.Modules)
  let Eπ := (FiniteLocallyFreeSheaf.pullback π).obj E
  let ePull := FiniteLocallyFreeSheaf.pullbackDualIso π E
  let eEval := FiniteLocallyFreeSheaf.evalIso Eπ
  have hPullObj :
      ((FiniteLocallyFreeSheaf.pullback π).obj E.dual).obj =
        (Scheme.Modules.pullback π).obj D.obj := by
    rw [FiniteLocallyFreeSheaf.pullback_obj_obj]
    rfl
  exact eqToHom (InvertibleSheaf.dual_obj (schemeTautologicalO1 (dualQuasicoherent E))) ≫
    (MonoidalClosed.pre (schemeDegreeOneQuotient E)).app (𝟙_ P.Modules) ≫
    eqToHom (congrArg (fun M : P.Modules => SheafOfModules.dual.{u} M) hPullObj.symm) ≫
    (MonoidalClosed.pre ePull.inv.hom).app (𝟙_ P.Modules) ≫
    eEval.inv.hom ≫
    eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj π E)

private def schemeTautologicalQuotientFLF (E : FiniteLocallyFreeSheaf T) :
    (FiniteLocallyFreeSheaf.pullback
      (@Scheme.Modules.projectiveBundleπ T (dualQuasicoherent E).obj
        (dualQuasicoherent E).property)).obj E.dual ⟶
      ((InvertibleSheaf.toFiniteLocallyFree _).obj
        (schemeTautologicalO1 (dualQuasicoherent E))) :=
  ObjectProperty.homMk (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj
      (@Scheme.Modules.projectiveBundleπ T (dualQuasicoherent E).obj
        (dualQuasicoherent E).property) E.dual) ≫ schemeDegreeOneQuotient E)

private def schemeTautologicalSourceIsoFLF (E : FiniteLocallyFreeSheaf T) :
    ((InvertibleSheaf.toFiniteLocallyFree _).obj
        (schemeTautologicalLine (dualQuasicoherent E))) ≅
      FiniteLocallyFreeSheaf.dual
        ((InvertibleSheaf.toFiniteLocallyFree _).obj
          (schemeTautologicalO1 (dualQuasicoherent E))) :=
  ObjectProperty.isoMk _
    (eqToIso (InvertibleSheaf.dual_obj (schemeTautologicalO1 (dualQuasicoherent E))))

private def schemeTautologicalTargetIsoFLF (E : FiniteLocallyFreeSheaf T) :
    FiniteLocallyFreeSheaf.dual
        ((FiniteLocallyFreeSheaf.pullback
          (@Scheme.Modules.projectiveBundleπ T (dualQuasicoherent E).obj
            (dualQuasicoherent E).property)).obj E.dual) ≅
      (FiniteLocallyFreeSheaf.pullback
        (@Scheme.Modules.projectiveBundleπ T (dualQuasicoherent E).obj
          (dualQuasicoherent E).property)).obj E :=
  (FiniteLocallyFreeSheaf.dualIsoOfIso (FiniteLocallyFreeSheaf.pullbackDualIso
      (@Scheme.Modules.projectiveBundleπ T (dualQuasicoherent E).obj
        (dualQuasicoherent E).property) E)).symm ≪≫
    (FiniteLocallyFreeSheaf.evalIso ((FiniteLocallyFreeSheaf.pullback
      (@Scheme.Modules.projectiveBundleπ T (dualQuasicoherent E).obj
        (dualQuasicoherent E).property)).obj E)).symm

private def schemeTautologicalInclFLF (E : FiniteLocallyFreeSheaf T) :
    ((InvertibleSheaf.toFiniteLocallyFree _).obj
        (schemeTautologicalLine (dualQuasicoherent E))) ⟶
      (FiniteLocallyFreeSheaf.pullback
        (@Scheme.Modules.projectiveBundleπ T (dualQuasicoherent E).obj
          (dualQuasicoherent E).property)).obj E :=
  (schemeTautologicalSourceIsoFLF E).hom ≫
    ObjectProperty.homMk ((MonoidalClosed.pre
      (schemeTautologicalQuotientFLF E).hom).app (𝟙_ _)) ≫
    (schemeTautologicalTargetIsoFLF E).hom

private def schemeTautologicalCodIsoFLF (E : FiniteLocallyFreeSheaf T) :
    FiniteLocallyFreeSheaf.dual
        ((InvertibleSheaf.toFiniteLocallyFree _).obj
          (schemeTautologicalLine (dualQuasicoherent E))) ≅
      ((InvertibleSheaf.toFiniteLocallyFree _).obj
        (schemeTautologicalO1 (dualQuasicoherent E))) :=
  (FiniteLocallyFreeSheaf.dualIsoOfIso (schemeTautologicalSourceIsoFLF E)).symm ≪≫
    (FiniteLocallyFreeSheaf.evalIso
      ((InvertibleSheaf.toFiniteLocallyFree _).obj
        (schemeTautologicalO1 (dualQuasicoherent E)))).symm

private theorem schemeTautologicalQuotientFLF_hom (E : FiniteLocallyFreeSheaf T) :
    eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj
        (@Scheme.Modules.projectiveBundleπ T (dualQuasicoherent E).obj
          (dualQuasicoherent E).property) E.dual).symm ≫
      (schemeTautologicalQuotientFLF E).hom =
      schemeDegreeOneQuotient E := by
  simp [schemeTautologicalQuotientFLF]

private theorem schemeTautologicalInclFLF_hom (E : FiniteLocallyFreeSheaf T) :
    (schemeTautologicalInclFLF E).hom ≫ eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj
        (@Scheme.Modules.projectiveBundleπ T (dualQuasicoherent E).obj
          (dualQuasicoherent E).property) E) =
      schemeTautologicalIncl E := by
  simp [schemeTautologicalInclFLF, schemeTautologicalIncl, schemeTautologicalSourceIsoFLF,
    schemeTautologicalTargetIsoFLF, schemeTautologicalQuotientFLF,
    MonoidalClosed.pre_map,
    MonoidalClosed.pre_eqToHom_app, ObjectProperty.FullSubcategory.comp_hom]
  rfl

private theorem dualFunctor_map_eq_homMk {S : Scheme.{u}} {X Y : FiniteLocallyFreeSheaf S}
    (f : X ⟶ Y) :
    (ObjectProperty.homMk ((MonoidalClosed.pre f.hom).app (𝟙_ _)) :
      FiniteLocallyFreeSheaf.dual Y ⟶ FiniteLocallyFreeSheaf.dual X) =
      FiniteLocallyFreeSheaf.dualFunctor.map f.op := by
  apply ObjectProperty.hom_ext
  simp only [ObjectProperty.homMk_hom, FiniteLocallyFreeSheaf.dualFunctor_map_hom]
  rfl

private theorem dualFunctor_map_evalIso_inv_hom {S : Scheme.{u}} (X : FiniteLocallyFreeSheaf S) :
    (ObjectProperty.homMk ((MonoidalClosed.pre
        (FiniteLocallyFreeSheaf.evalIso X).inv.hom).app (𝟙_ _)) :
      FiniteLocallyFreeSheaf.dual X ⟶
        FiniteLocallyFreeSheaf.dual (FiniteLocallyFreeSheaf.dual
          (FiniteLocallyFreeSheaf.dual X))) =
      (FiniteLocallyFreeSheaf.evalIso (FiniteLocallyFreeSheaf.dual X)).hom := by
  apply ObjectProperty.hom_ext
  simp only [ObjectProperty.homMk_hom, FiniteLocallyFreeSheaf.evalIso_hom_hom,
    FiniteLocallyFreeSheaf.dual_obj]
  have hInvHom : (FiniteLocallyFreeSheaf.evalIso X).inv.hom ≫
      (FiniteLocallyFreeSheaf.evalIso X).hom.hom =
      𝟙 (FiniteLocallyFreeSheaf.dual (FiniteLocallyFreeSheaf.dual X)).obj := by
    have h := congrArg
      (fun f : FiniteLocallyFreeSheaf.dual (FiniteLocallyFreeSheaf.dual X) ⟶
        FiniteLocallyFreeSheaf.dual (FiniteLocallyFreeSheaf.dual X) => f.hom)
      (Iso.inv_hom_id (FiniteLocallyFreeSheaf.evalIso X))
    simp only [ObjectProperty.FullSubcategory.comp_hom] at h
    exact h
  have hHomInv : (FiniteLocallyFreeSheaf.evalIso X).hom.hom ≫
      (FiniteLocallyFreeSheaf.evalIso X).inv.hom = 𝟙 X.obj := by
    have h := congrArg (fun f : X ⟶ X => f.hom)
      (Iso.hom_inv_id (FiniteLocallyFreeSheaf.evalIso X))
    simp only [ObjectProperty.FullSubcategory.comp_hom] at h
    exact h
  rw [FiniteLocallyFreeSheaf.evalIso_hom_hom] at hInvHom hHomInv
  have hPreInv : (MonoidalClosed.pre (FiniteLocallyFreeSheaf.evalIso X).inv.hom).app (𝟙_ _) ≫
      (MonoidalClosed.pre (TauCeti.doubleDualMap X.obj)).app (𝟙_ _) = 𝟙 _ := by
    rw [← NatTrans.comp_app, ← MonoidalClosed.pre_map, hHomInv]
    simp
  have hPreHom : (MonoidalClosed.pre (TauCeti.doubleDualMap X.obj)).app (𝟙_ _) ≫
      (MonoidalClosed.pre (FiniteLocallyFreeSheaf.evalIso X).inv.hom).app (𝟙_ _) = 𝟙 _ := by
    rw [← NatTrans.comp_app, ← MonoidalClosed.pre_map, hInvHom]
    simp
  have hTri := TauCeti.doubleDualMap_comp_pre_doubleDualMap X.obj
  calc (MonoidalClosed.pre (FiniteLocallyFreeSheaf.evalIso X).inv.hom).app (𝟙_ _)
      = 𝟙 _ ≫ (MonoidalClosed.pre (FiniteLocallyFreeSheaf.evalIso X).inv.hom).app (𝟙_ _) :=
        (Category.id_comp _).symm
    _ = (TauCeti.doubleDualMap ((ihom X.obj).obj (𝟙_ _)) ≫
          (MonoidalClosed.pre (TauCeti.doubleDualMap X.obj)).app (𝟙_ _)) ≫
          (MonoidalClosed.pre (FiniteLocallyFreeSheaf.evalIso X).inv.hom).app (𝟙_ _) := by
          rw [hTri]
    _ = TauCeti.doubleDualMap ((ihom X.obj).obj (𝟙_ _)) ≫
          ((MonoidalClosed.pre (TauCeti.doubleDualMap X.obj)).app (𝟙_ _) ≫
            (MonoidalClosed.pre (FiniteLocallyFreeSheaf.evalIso X).inv.hom).app (𝟙_ _)) :=
          Category.assoc _ _ _
    _ = TauCeti.doubleDualMap ((ihom X.obj).obj (𝟙_ _)) := by
          rw [hPreHom, Category.comp_id]

private theorem schemeTautologicalQuotientFLF_dualMk (E : FiniteLocallyFreeSheaf T) :
    (ObjectProperty.homMk ((MonoidalClosed.pre
        (schemeTautologicalQuotientFLF E).hom).app (𝟙_ _)) :
      FiniteLocallyFreeSheaf.dual
          ((InvertibleSheaf.toFiniteLocallyFree _).obj
            (schemeTautologicalO1 (dualQuasicoherent E))) ⟶
        FiniteLocallyFreeSheaf.dual
          ((FiniteLocallyFreeSheaf.pullback
            (@Scheme.Modules.projectiveBundleπ T (dualQuasicoherent E).obj
              (dualQuasicoherent E).property)).obj E.dual)) =
      FiniteLocallyFreeSheaf.dualFunctor.map (schemeTautologicalQuotientFLF E).op := by
  apply ObjectProperty.hom_ext
  simp only [ObjectProperty.homMk_hom, FiniteLocallyFreeSheaf.dualFunctor_map_hom]
  rfl

private theorem flfIso_inv_hom_hom_comp {S : Scheme.{u}} {X Y : FiniteLocallyFreeSheaf S}
    (i : X ≅ Y) : i.inv.hom ≫ i.hom.hom = 𝟙 Y.obj := by
  have h := congrArg (fun f : Y ⟶ Y => f.hom) (Iso.inv_hom_id i)
  simp only [ObjectProperty.FullSubcategory.comp_hom] at h
  exact h

private theorem flfIso_hom_hom_inv_comp {S : Scheme.{u}} {X Y : FiniteLocallyFreeSheaf S}
    (i : X ≅ Y) : i.hom.hom ≫ i.inv.hom = 𝟙 X.obj := by
  have h := congrArg (fun f : X ⟶ X => f.hom) (Iso.hom_inv_id i)
  simp only [ObjectProperty.FullSubcategory.comp_hom] at h
  exact h

private theorem modules_dual_core {C : Type u} [CategoryTheory.Category C]
    [CategoryTheory.MonoidalCategory C] [CategoryTheory.BraidedCategory C]
    [CategoryTheory.MonoidalClosed C]
    {Y₀ Z W S : C}
    {eₕ : Y₀ ⟶ (CategoryTheory.ihom Z).obj (CategoryTheory.MonoidalCategoryStruct.tensorUnit C)}
    {eᵢ : (CategoryTheory.ihom Z).obj (CategoryTheory.MonoidalCategoryStruct.tensorUnit C) ⟶ Y₀}
    (he : eₕ ≫ eᵢ = 𝟙 Y₀)
    {q : Y₀ ⟶ W}
    {sₕ : S ⟶ (CategoryTheory.ihom W).obj (CategoryTheory.MonoidalCategoryStruct.tensorUnit C)}
    {sᵢ : (CategoryTheory.ihom W).obj (CategoryTheory.MonoidalCategoryStruct.tensorUnit C) ⟶ S}
    (hs : sᵢ ≫ sₕ =
      𝟙 ((CategoryTheory.ihom W).obj (CategoryTheory.MonoidalCategoryStruct.tensorUnit C)))
    {evalInv : (CategoryTheory.ihom
        ((CategoryTheory.ihom W).obj (CategoryTheory.MonoidalCategoryStruct.tensorUnit C))).obj
        (CategoryTheory.MonoidalCategoryStruct.tensorUnit C) ⟶ W}
    (heval : TauCeti.doubleDualMap W ≫ evalInv = 𝟙 W) :
    eₕ ≫ TauCeti.doubleDualMap
        ((CategoryTheory.ihom Z).obj (CategoryTheory.MonoidalCategoryStruct.tensorUnit C)) ≫
      (MonoidalClosed.pre ((MonoidalClosed.pre eᵢ).app
        (CategoryTheory.MonoidalCategoryStruct.tensorUnit C))).app
        (CategoryTheory.MonoidalCategoryStruct.tensorUnit C) ≫
      (MonoidalClosed.pre ((MonoidalClosed.pre q).app
        (CategoryTheory.MonoidalCategoryStruct.tensorUnit C))).app
        (CategoryTheory.MonoidalCategoryStruct.tensorUnit C) ≫
      (MonoidalClosed.pre sₕ).app (CategoryTheory.MonoidalCategoryStruct.tensorUnit C) ≫
      (MonoidalClosed.pre sᵢ).app (CategoryTheory.MonoidalCategoryStruct.tensorUnit C) ≫
      evalInv = q := by
  have hNatAssoc : ∀ {Y Y' : C} [CategoryTheory.Closed Y]
      [CategoryTheory.Closed ((CategoryTheory.ihom Y).obj
        (CategoryTheory.MonoidalCategoryStruct.tensorUnit C))]
      [CategoryTheory.Closed Y']
      [CategoryTheory.Closed ((CategoryTheory.ihom Y').obj
        (CategoryTheory.MonoidalCategoryStruct.tensorUnit C))]
      (f : Y ⟶ Y') {Z : C}
      (h : ((CategoryTheory.ihom ((CategoryTheory.ihom Y').obj
        (CategoryTheory.MonoidalCategoryStruct.tensorUnit C))).obj
        (CategoryTheory.MonoidalCategoryStruct.tensorUnit C)) ⟶ Z),
      f ≫ TauCeti.doubleDualMap Y' ≫ h =
        TauCeti.doubleDualMap Y ≫
          (MonoidalClosed.pre ((MonoidalClosed.pre f).app
            (CategoryTheory.MonoidalCategoryStruct.tensorUnit C))).app
            (CategoryTheory.MonoidalCategoryStruct.tensorUnit C) ≫ h := by
    intro Y Y' _ _ _ _ f Z h
    rw [← CategoryTheory.Category.assoc, TauCeti.doubleDualMap_naturality,
      CategoryTheory.Category.assoc]
  have hDDcancel : ∀ {Y Y' : C} {a : Y ⟶ Y'} {b : Y' ⟶ Y}, a ≫ b = 𝟙 Y →
      ∀ {Z : C}
        (h : ((CategoryTheory.ihom ((CategoryTheory.ihom Y).obj
          (CategoryTheory.MonoidalCategoryStruct.tensorUnit C))).obj
          (CategoryTheory.MonoidalCategoryStruct.tensorUnit C)) ⟶ Z),
        (MonoidalClosed.pre ((MonoidalClosed.pre a).app
            (CategoryTheory.MonoidalCategoryStruct.tensorUnit C))).app
            (CategoryTheory.MonoidalCategoryStruct.tensorUnit C) ≫
          (MonoidalClosed.pre ((MonoidalClosed.pre b).app
            (CategoryTheory.MonoidalCategoryStruct.tensorUnit C))).app
            (CategoryTheory.MonoidalCategoryStruct.tensorUnit C) ≫ h = h := by
    intro Y Y' a b hab Z h
    rw [← CategoryTheory.Category.assoc]
    simp only [← NatTrans.comp_app, ← MonoidalClosed.pre_map, hab, MonoidalClosed.pre_id,
      NatTrans.id_app, CategoryTheory.Category.id_comp]
  have hPreCancel : ∀ {Y Y' : C} {a : Y ⟶ Y'} {b : Y' ⟶ Y}, b ≫ a = 𝟙 Y' →
      ∀ {Z : C}
        (h : ((CategoryTheory.ihom Y').obj
          (CategoryTheory.MonoidalCategoryStruct.tensorUnit C)) ⟶ Z),
        (MonoidalClosed.pre a).app (CategoryTheory.MonoidalCategoryStruct.tensorUnit C) ≫
          (MonoidalClosed.pre b).app (CategoryTheory.MonoidalCategoryStruct.tensorUnit C) ≫
          h = h := by
    intro Y Y' a b hab Z h
    rw [← CategoryTheory.Category.assoc]
    simp only [← NatTrans.comp_app, ← MonoidalClosed.pre_map, hab, MonoidalClosed.pre_id,
      NatTrans.id_app, CategoryTheory.Category.id_comp]
  simp only [hNatAssoc]
  simp only [hDDcancel he]
  simp only [← hNatAssoc]
  simp only [hPreCancel hs]
  simp only [heval, CategoryTheory.Category.comp_id]

private theorem schemeTautologicalInclFLF_dual_modules (E : FiniteLocallyFreeSheaf T) :
    (FiniteLocallyFreeSheaf.pullbackDualIso
        (@Scheme.Modules.projectiveBundleπ T (dualQuasicoherent E).obj
          (dualQuasicoherent E).property) E).hom.hom ≫
      TauCeti.doubleDualMap
        (((FiniteLocallyFreeSheaf.pullback
          (@Scheme.Modules.projectiveBundleπ T (dualQuasicoherent E).obj
            (dualQuasicoherent E).property)).obj E).dual.obj) ≫
      (MonoidalClosed.pre ((MonoidalClosed.pre
        (FiniteLocallyFreeSheaf.pullbackDualIso
          (@Scheme.Modules.projectiveBundleπ T (dualQuasicoherent E).obj
            (dualQuasicoherent E).property) E).inv.hom).app (𝟙_ _))).app (𝟙_ _) ≫
      (MonoidalClosed.pre ((MonoidalClosed.pre
        (schemeTautologicalQuotientFLF E).hom).app (𝟙_ _))).app (𝟙_ _) ≫
      (MonoidalClosed.pre (schemeTautologicalSourceIsoFLF E).hom.hom).app (𝟙_ _) ≫
      (MonoidalClosed.pre (schemeTautologicalSourceIsoFLF E).inv.hom).app (𝟙_ _) ≫
      (FiniteLocallyFreeSheaf.evalIso
        ((InvertibleSheaf.toFiniteLocallyFree _).obj
          (schemeTautologicalO1 (dualQuasicoherent E)))).inv.hom =
    (schemeTautologicalQuotientFLF E).hom := by
  have heInv := flfIso_hom_hom_inv_comp (FiniteLocallyFreeSheaf.pullbackDualIso
    (@Scheme.Modules.projectiveBundleπ T (dualQuasicoherent E).obj
      (dualQuasicoherent E).property) E)
  have hsrcInv := flfIso_inv_hom_hom_comp (schemeTautologicalSourceIsoFLF E)
  have hevalInv : TauCeti.doubleDualMap
        (((InvertibleSheaf.toFiniteLocallyFree _).obj
          (schemeTautologicalO1 (dualQuasicoherent E))).obj) ≫
      (FiniteLocallyFreeSheaf.evalIso
        ((InvertibleSheaf.toFiniteLocallyFree _).obj
          (schemeTautologicalO1 (dualQuasicoherent E)))).inv.hom = 𝟙 _ := by
    have h := flfIso_hom_hom_inv_comp (FiniteLocallyFreeSheaf.evalIso
      ((InvertibleSheaf.toFiniteLocallyFree _).obj
        (schemeTautologicalO1 (dualQuasicoherent E))))
    rwa [FiniteLocallyFreeSheaf.evalIso_hom_hom] at h
  exact modules_dual_core heInv hsrcInv hevalInv


private theorem involutiveDual_composite {K : Type u} [Category K] (F : Kᵒᵖ ⥤ K)
    (η : ∀ X : K, X ≅ F.obj (op (F.obj (op X))))
    {A B C D : K} (e : A ≅ F.obj (op B))
    (s : C ≅ F.obj (op D)) (q : A ⟶ D)
    (ht : F.map (η B).inv.op = (η (F.obj (op B))).hom)
    (he : (η (F.obj (op B))).hom ≫ F.map (F.map e.inv.op).op =
      e.inv ≫ (η A).hom)
    (hq : (η A).hom ≫ F.map (F.map q.op).op = q ≫ (η D).hom) :
    e.hom ≫ F.map
      (s.hom ≫ F.map q.op ≫ F.map e.inv.op ≫ (η B).inv).op ≫
      F.map s.inv.op ≫ (η D).inv = q := by
  have he' {Z : K} (h : F.obj (op (F.obj (op A))) ⟶ Z) :
      (η (F.obj (op B))).hom ≫ (F.map (F.map e.inv.op).op ≫ h) =
        e.inv ≫ ((η A).hom ≫ h) := by
    rw [← Category.assoc, he, Category.assoc]
  have hq' {Z : K} (h : F.obj (op (F.obj (op D))) ⟶ Z) :
      (η A).hom ≫ (F.map (F.map q.op).op ≫ h) =
        q ≫ ((η D).hom ≫ h) := by
    rw [← Category.assoc, hq, Category.assoc]
  simp only [CategoryTheory.op_comp, Functor.map_comp, Category.assoc, ht, he',
    Iso.hom_inv_id_assoc, hq']
  have hs : F.map s.hom.op ≫ F.map s.inv.op = 𝟙 (F.obj (op (F.obj (op D)))) := by
    rw [← Functor.map_comp, ← CategoryTheory.op_comp, Iso.inv_hom_id, op_id, CategoryTheory.Functor.map_id]
  have hs' {Z : K} (h : F.obj (op (F.obj (op D))) ⟶ Z) :
      F.map s.hom.op ≫ (F.map s.inv.op ≫ h) = h := by
    rw [← Category.assoc, hs, Category.id_comp]
  simp only [hs', Iso.hom_inv_id, Category.comp_id]


private theorem flfDual_composite {S : Scheme.{u}} {A B C D : FiniteLocallyFreeSheaf S}
    (e : A ≅ FiniteLocallyFreeSheaf.dual B)
    (s : C ≅ FiniteLocallyFreeSheaf.dual D) (q : A ⟶ D) :
    e.hom ≫ FiniteLocallyFreeSheaf.dualFunctor.map
      (s.hom ≫ ObjectProperty.homMk ((MonoidalClosed.pre q.hom).app (𝟙_ _)) ≫
        ((FiniteLocallyFreeSheaf.dualIsoOfIso e).symm ≪≫
          (FiniteLocallyFreeSheaf.evalIso B).symm).hom).op ≫
      ((FiniteLocallyFreeSheaf.dualIsoOfIso s).symm ≪≫
        (FiniteLocallyFreeSheaf.evalIso D).symm).hom = q := by
  have ht : FiniteLocallyFreeSheaf.dualFunctor.map (FiniteLocallyFreeSheaf.evalIso B).inv.op =
      (FiniteLocallyFreeSheaf.evalIso (FiniteLocallyFreeSheaf.dual B)).hom := by
    rw [← dualFunctor_map_eq_homMk]
    exact dualFunctor_map_evalIso_inv_hom B
  have h := involutiveDual_composite FiniteLocallyFreeSheaf.dualFunctor
      FiniteLocallyFreeSheaf.evalIso e s q ht
      (FiniteLocallyFreeSheaf.evalIso_naturality e.inv).symm
      (FiniteLocallyFreeSheaf.evalIso_naturality q).symm
  rw [dualFunctor_map_eq_homMk q]
  simp only [Iso.trans_hom, Iso.symm_hom, FiniteLocallyFreeSheaf.dualIsoOfIso_inv]
  exact h


set_option profiler true in
private theorem schemeTautologicalInclFLF_dual (E : FiniteLocallyFreeSheaf T) :
    (FiniteLocallyFreeSheaf.pullbackDualIso
        (@Scheme.Modules.projectiveBundleπ T (dualQuasicoherent E).obj
          (dualQuasicoherent E).property) E).hom ≫
        FiniteLocallyFreeSheaf.dualFunctor.map (schemeTautologicalInclFLF E).op ≫
        (schemeTautologicalCodIsoFLF E).hom =
      schemeTautologicalQuotientFLF E := by
  exact flfDual_composite (FiniteLocallyFreeSheaf.pullbackDualIso
    (@Scheme.Modules.projectiveBundleπ T (dualQuasicoherent E).obj
      (dualQuasicoherent E).property) E)
    (schemeTautologicalSourceIsoFLF E) (schemeTautologicalQuotientFLF E)


theorem schemeTautologicalIncl_flf (E : FiniteLocallyFreeSheaf T) :
    ∃ (inclf : ((InvertibleSheaf.toFiniteLocallyFree _).obj
          (schemeTautologicalLine (dualQuasicoherent E))) ⟶
        (FiniteLocallyFreeSheaf.pullback
          (@Scheme.Modules.projectiveBundleπ T (dualQuasicoherent E).obj
            (dualQuasicoherent E).property)).obj E)
      (Qf : (FiniteLocallyFreeSheaf.pullback
          (@Scheme.Modules.projectiveBundleπ T (dualQuasicoherent E).obj
            (dualQuasicoherent E).property)).obj E.dual ⟶
        ((InvertibleSheaf.toFiniteLocallyFree _).obj
          (schemeTautologicalO1 (dualQuasicoherent E))))
      (codIso : FiniteLocallyFreeSheaf.dual
          ((InvertibleSheaf.toFiniteLocallyFree _).obj
            (schemeTautologicalLine (dualQuasicoherent E))) ≅
        ((InvertibleSheaf.toFiniteLocallyFree _).obj
          (schemeTautologicalO1 (dualQuasicoherent E)))),
      inclf.hom ≫ eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj
          (@Scheme.Modules.projectiveBundleπ T (dualQuasicoherent E).obj
            (dualQuasicoherent E).property) E) =
        schemeTautologicalIncl E ∧
      eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj
          (@Scheme.Modules.projectiveBundleπ T (dualQuasicoherent E).obj
            (dualQuasicoherent E).property) E.dual).symm ≫ Qf.hom =
        schemeDegreeOneQuotient E ∧
      (FiniteLocallyFreeSheaf.pullbackDualIso
          (@Scheme.Modules.projectiveBundleπ T (dualQuasicoherent E).obj
            (dualQuasicoherent E).property) E).hom ≫
          FiniteLocallyFreeSheaf.dualFunctor.map inclf.op ≫ codIso.hom = Qf := by
  exact ⟨schemeTautologicalInclFLF E, schemeTautologicalQuotientFLF E,
    schemeTautologicalCodIsoFLF E, schemeTautologicalInclFLF_hom E,
    schemeTautologicalQuotientFLF_hom E, schemeTautologicalInclFLF_dual E⟩

end SchemeTautological

end HodgeAtoms.Stack
