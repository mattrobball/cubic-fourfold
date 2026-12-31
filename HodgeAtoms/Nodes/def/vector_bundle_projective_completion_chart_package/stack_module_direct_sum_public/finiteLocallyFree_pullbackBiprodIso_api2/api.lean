module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.stack_carrier_projection_naturality
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.stack_module_direct_sum_public.finiteLocallyFree_pullbackBiprodIso
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.stack_module_direct_sum_public.stackFiniteLocallyFree_biprod
import Mathlib.AlgebraicGeometry.Group.Affine
import Mathlib.CategoryTheory.Limits.Shapes.Preorder.HasIterationOfShape
import TauCeti.Algebra.Category.ModuleCat.RestrictScalars
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
import all HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.stack_module_direct_sum_public.finiteLocallyFree_pullbackBiprodIso

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open Pseudofunctor.CoGrothendieck

namespace HodgeAtoms.Stack

universe u

variable {Z : StackInGroupoids.{u}}














theorem stackFiniteLocallyFree_biprod_fst_naturality (M N : StackFiniteLocallyFreeModule Z)
    {y y' : Z.toSchPseudofunctor.CoGrothendieckᵒᵖ} (f : y ⟶ y') :
    (stackFiniteLocallyFree_biprod M N).carrier.val.map f ≫
        (ModuleCat.restrictScalars _).map
          (((biprod.fst : M.pullback y'.unop ⊞ N.pullback y'.unop ⟶ M.pullback y'.unop).hom.val.app
              (op ⊤)) ≫
            ((Scheme.Modules.pullbackId y'.unop.base).inv.app (M.pullback y'.unop).obj).val.app (op ⊤) ≫
            (M.pullbackIso y'.unop).inv.app (op (Over.mk (𝟙 y'.unop)))) =
      (((biprod.fst : M.pullback y.unop ⊞ N.pullback y.unop ⟶ M.pullback y.unop).hom.val.app
            (op ⊤)) ≫
          ((Scheme.Modules.pullbackId y.unop.base).inv.app (M.pullback y.unop).obj).val.app (op ⊤) ≫
          (M.pullbackIso y.unop).inv.app (op (Over.mk (𝟙 y.unop)))) ≫
    M.carrier.val.map f := by
  apply ModuleCat.hom_ext
  ext s
  simp only [ModuleCat.hom_comp, LinearMap.coe_comp, Function.comp_apply,
    ModuleCat.restrictScalars.map_apply]
  let obj : ∀ x : Z.toSchPseudofunctor.CoGrothendieck,
      FiniteLocallyFreeSheaf x.base := fun x => M.pullback x ⊞ N.pullback x
  let trans : ∀ {x' x : Z.toSchPseudofunctor.CoGrothendieck} (g : x' ⟶ x),
      (FiniteLocallyFreeSheaf.pullback g.base).obj (obj x) ≅ obj x' := fun {x' x} g =>
    finiteLocallyFree_pullbackBiprodIso g.base (M.pullback x) (N.pullback x) ≪≫
      biprod.mapIso (stackFiniteLocallyFree_trans M g) (stackFiniteLocallyFree_trans N g)
  have hfull :
      (trans f.unop).hom ≫
          (biprod.fst : M.pullback y'.unop ⊞ N.pullback y'.unop ⟶ M.pullback y'.unop) =
        (FiniteLocallyFreeSheaf.pullback f.unop.base).map
            (biprod.fst : M.pullback y.unop ⊞ N.pullback y.unop ⟶ M.pullback y.unop) ≫
          (stackFiniteLocallyFree_trans M f.unop).hom := by
    dsimp only [trans, finiteLocallyFree_pullbackBiprodIso]
    simp only [Iso.trans_hom, Category.assoc, Functor.mapBiprod_hom,
      biprod.mapIso_hom, biprod.map_fst]
    rw [← Category.assoc, biprod.lift_fst]
  have hfull_app
      (t : ((FiniteLocallyFreeSheaf.pullback f.unop.base).obj
        (obj y.unop)).obj.val.obj (op ⊤)) :
      ((biprod.fst : M.pullback y'.unop ⊞ N.pullback y'.unop ⟶ M.pullback y'.unop).hom.val.app
          (op ⊤)) (((trans f.unop).hom.hom.val.app (op ⊤)) t) =
        ((stackFiniteLocallyFree_trans M f.unop).hom.hom.val.app (op ⊤))
          (((FiniteLocallyFreeSheaf.pullback f.unop.base).map
            (biprod.fst : M.pullback y.unop ⊞ N.pullback y.unop ⟶ M.pullback y.unop)).hom.val.app
              (op ⊤) t) := by
    have h := congrArg (fun q => (q.hom.val.app (op ⊤)) t) hfull
    simp only [ObjectProperty.FullSubcategory.comp_hom, SheafOfModules.comp_val,
      PresheafOfModules.comp_app, Scheme.Modules.Hom.comp_app,
      ConcreteCategory.comp_apply] at h
    exact h
  have hrestrict :
      stackFiniteLocallyFree_restrictOfTrans obj trans f.unop s =
        (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.unop.base
          (obj y.unop)).symm ≫ (trans f.unop).hom.hom).app ⊤
          (f.unop.base.pullbackSections (obj y.unop).obj ⊤ s) := rfl
  have hfst_restrict :
      (biprod.fst : M.pullback y'.unop ⊞ N.pullback y'.unop ⟶ M.pullback y'.unop).hom.val.app
          (op ⊤) (stackFiniteLocallyFree_restrictOfTrans obj trans f.unop s) =
        ((stackFiniteLocallyFree_trans M f.unop).hom.hom.val.app (op ⊤))
          (((FiniteLocallyFreeSheaf.pullback f.unop.base).map
            (biprod.fst : M.pullback y.unop ⊞ N.pullback y.unop ⟶ M.pullback y.unop)).hom.val.app
              (op ⊤)
            (((eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.unop.base
              (obj y.unop)).symm).val.app (op ⊤))
              (f.unop.base.pullbackSections (obj y.unop).obj ⊤ s))) := by
    rw [hrestrict]
    change (biprod.fst : M.pullback y'.unop ⊞ N.pullback y'.unop ⟶ M.pullback y'.unop).hom.val.app
        (op ⊤)
        (((trans f.unop).hom.hom.val.app (op ⊤))
          (((eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.unop.base
            (obj y.unop)).symm).val.app (op ⊤))
            (f.unop.base.pullbackSections (obj y.unop).obj ⊤ s))) =
      ((stackFiniteLocallyFree_trans M f.unop).hom.hom.val.app (op ⊤))
        (((FiniteLocallyFreeSheaf.pullback f.unop.base).map
          (biprod.fst : M.pullback y.unop ⊞ N.pullback y.unop ⟶ M.pullback y.unop)).hom.val.app
            (op ⊤)
          (((eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.unop.base
            (obj y.unop)).symm).val.app (op ⊤))
            (f.unop.base.pullbackSections (obj y.unop).obj ⊤ s)))
    exact hfull_app _
  have hsection :
      (((FiniteLocallyFreeSheaf.pullback f.unop.base).map
        (biprod.fst : M.pullback y.unop ⊞ N.pullback y.unop ⟶ M.pullback y.unop)).hom.val.app
          (op ⊤))
        (((eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.unop.base
          (obj y.unop)).symm).val.app (op ⊤))
          (f.unop.base.pullbackSections (obj y.unop).obj ⊤ s)) =
      (((eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.unop.base
        (M.pullback y.unop)).symm).val.app (op ⊤))
        (f.unop.base.pullbackSections (M.pullback y.unop).obj ⊤
          ((biprod.fst : M.pullback y.unop ⊞ N.pullback y.unop ⟶
            M.pullback y.unop).hom.val.app (op ⊤) s))) := by
    have hmap :
        eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.unop.base
            (obj y.unop)).symm ≫
            ((FiniteLocallyFreeSheaf.pullback f.unop.base).map
              (biprod.fst : M.pullback y.unop ⊞ N.pullback y.unop ⟶
                M.pullback y.unop)).hom =
          (Scheme.Modules.pullback f.unop.base).map
              (biprod.fst : M.pullback y.unop ⊞ N.pullback y.unop ⟶
                M.pullback y.unop).hom ≫
            eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.unop.base
              (M.pullback y.unop)).symm := by
      rw [FiniteLocallyFreeSheaf.pullback_map_hom]
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans,
        eqToHom_refl, Category.id_comp]
    have hmap_app := congrArg
      (fun φ => (φ.val.app (op ⊤))
        (f.unop.base.pullbackSections (obj y.unop).obj ⊤ s)) hmap
    simp only [SheafOfModules.comp_val, PresheafOfModules.comp_app,
      Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply] at hmap_app
    calc
      _ = ((eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.unop.base
          (M.pullback y.unop)).symm).val.app (op ⊤))
            (((Scheme.Modules.pullback f.unop.base).map
              (biprod.fst : M.pullback y.unop ⊞ N.pullback y.unop ⟶
                M.pullback y.unop).hom).val.app (op ⊤)
              (f.unop.base.pullbackSections (obj y.unop).obj ⊤ s)) := hmap_app
      _ = _ := by
        have hnat := Scheme.Hom.pullbackSections_naturality
          f.unop.base (obj y.unop).obj ⊤
          ((biprod.fst : M.pullback y.unop ⊞ N.pullback y.unop ⟶
            M.pullback y.unop).hom) s
        exact congrArg
          (fun t => ConcreteCategory.hom
            ((eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.unop.base
              (M.pullback y.unop)).symm).val.app (op ⊤)) t) hnat
  change (ConcreteCategory.hom
      ((M.pullbackIso (unop y')).inv.app (op (Over.mk (𝟙 (unop y'))))))
      ((ConcreteCategory.hom
        (((Scheme.Modules.pullbackId (unop y').base).inv.app (M.pullback (unop y')).obj).val.app (op ⊤)))
        ((ConcreteCategory.hom
          ((biprod.fst : M.pullback y'.unop ⊞ N.pullback y'.unop ⟶ M.pullback y'.unop).hom.val.app (op ⊤)))
          (stackFiniteLocallyFree_restrictOfTrans obj trans f.unop s))) =
    (ModuleCat.Hom.hom
      (((biprod.fst : M.pullback y.unop ⊞ N.pullback y.unop ⟶ M.pullback y.unop).hom.val.app (op ⊤) ≫
          ((Scheme.Modules.pullbackId (unop y).base).inv.app (M.pullback (unop y)).obj).val.app (op ⊤) ≫
          (M.pullbackIso (unop y)).inv.app (op (Over.mk (𝟙 (unop y))))) ≫
        M.carrier.val.map f)) s
  rw [hfst_restrict, hsection]
  change
    ((M.pullbackIso y'.unop).inv.app (op (Over.mk (𝟙 y'.unop))))
      (((Scheme.Modules.pullbackId y'.unop.base).inv.app
        (M.pullback y'.unop).obj).val.app (op ⊤)
        (((stackFiniteLocallyFree_trans M f.unop).hom.hom.val.app (op ⊤))
          (((eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.unop.base
            (M.pullback y.unop)).symm).val.app (op ⊤))
            (f.unop.base.pullbackSections (M.pullback y.unop).obj ⊤
              ((biprod.fst : M.pullback y.unop ⊞ N.pullback y.unop ⟶
                M.pullback y.unop).hom.val.app (op ⊤) s))))) =
      (M.carrier.val.map f)
        ((M.pullbackIso y.unop).inv.app (op (Over.mk (𝟙 y.unop)))
          (((Scheme.Modules.pullbackId y.unop.base).inv.app
            (M.pullback y.unop).obj).val.app (op ⊤)
            ((biprod.fst : M.pullback y.unop ⊞ N.pullback y.unop ⟶
              M.pullback y.unop).hom.val.app (op ⊤) s)))
  exact stackFiniteLocallyFree_carrierProjection_naturality M f
    ((biprod.fst : M.pullback y.unop ⊞ N.pullback y.unop ⟶
      M.pullback y.unop).hom.val.app (op ⊤) s)


theorem stackFiniteLocallyFree_biprod_snd_naturality (M N : StackFiniteLocallyFreeModule Z)
    {y y' : Z.toSchPseudofunctor.CoGrothendieckᵒᵖ} (f : y ⟶ y') :
    (stackFiniteLocallyFree_biprod M N).carrier.val.map f ≫
        (ModuleCat.restrictScalars _).map
          (((biprod.snd : M.pullback y'.unop ⊞ N.pullback y'.unop ⟶ N.pullback y'.unop).hom.val.app
              (op ⊤)) ≫
            ((Scheme.Modules.pullbackId y'.unop.base).inv.app (N.pullback y'.unop).obj).val.app (op ⊤) ≫
            (N.pullbackIso y'.unop).inv.app (op (Over.mk (𝟙 y'.unop)))) =
      (((biprod.snd : M.pullback y.unop ⊞ N.pullback y.unop ⟶ N.pullback y.unop).hom.val.app
            (op ⊤)) ≫
          ((Scheme.Modules.pullbackId y.unop.base).inv.app (N.pullback y.unop).obj).val.app (op ⊤) ≫
          (N.pullbackIso y.unop).inv.app (op (Over.mk (𝟙 y.unop)))) ≫
        N.carrier.val.map f := by
  apply ModuleCat.hom_ext
  ext s
  simp only [ModuleCat.hom_comp, LinearMap.coe_comp, Function.comp_apply,
    ModuleCat.restrictScalars.map_apply]
  let obj : ∀ x : Z.toSchPseudofunctor.CoGrothendieck,
      FiniteLocallyFreeSheaf x.base := fun x => M.pullback x ⊞ N.pullback x
  let trans : ∀ {x' x : Z.toSchPseudofunctor.CoGrothendieck} (g : x' ⟶ x),
      (FiniteLocallyFreeSheaf.pullback g.base).obj (obj x) ≅ obj x' := fun {x' x} g =>
    finiteLocallyFree_pullbackBiprodIso g.base (M.pullback x) (N.pullback x) ≪≫
      biprod.mapIso (stackFiniteLocallyFree_trans M g) (stackFiniteLocallyFree_trans N g)
  have hfull :
      (trans f.unop).hom ≫
          (biprod.snd : M.pullback y'.unop ⊞ N.pullback y'.unop ⟶ N.pullback y'.unop) =
        (FiniteLocallyFreeSheaf.pullback f.unop.base).map
            (biprod.snd : M.pullback y.unop ⊞ N.pullback y.unop ⟶ N.pullback y.unop) ≫
          (stackFiniteLocallyFree_trans N f.unop).hom := by
    dsimp only [trans, finiteLocallyFree_pullbackBiprodIso]
    simp only [Iso.trans_hom, Category.assoc, Functor.mapBiprod_hom,
      biprod.mapIso_hom, biprod.map_snd]
    rw [← Category.assoc, biprod.lift_snd]
  have hfull_app
      (t : ((FiniteLocallyFreeSheaf.pullback f.unop.base).obj
        (obj y.unop)).obj.val.obj (op ⊤)) :
      ((biprod.snd : M.pullback y'.unop ⊞ N.pullback y'.unop ⟶ N.pullback y'.unop).hom.val.app
          (op ⊤)) (((trans f.unop).hom.hom.val.app (op ⊤)) t) =
        ((stackFiniteLocallyFree_trans N f.unop).hom.hom.val.app (op ⊤))
          (((FiniteLocallyFreeSheaf.pullback f.unop.base).map
            (biprod.snd : M.pullback y.unop ⊞ N.pullback y.unop ⟶ N.pullback y.unop)).hom.val.app
              (op ⊤) t) := by
    have h := congrArg (fun q => (q.hom.val.app (op ⊤)) t) hfull
    simp only [ObjectProperty.FullSubcategory.comp_hom, SheafOfModules.comp_val,
      PresheafOfModules.comp_app, Scheme.Modules.Hom.comp_app,
      ConcreteCategory.comp_apply] at h
    exact h
  have hrestrict :
      stackFiniteLocallyFree_restrictOfTrans obj trans f.unop s =
        (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.unop.base
          (obj y.unop)).symm ≫ (trans f.unop).hom.hom).app ⊤
          (f.unop.base.pullbackSections (obj y.unop).obj ⊤ s) := rfl
  have hsnd_restrict :
      (biprod.snd : M.pullback y'.unop ⊞ N.pullback y'.unop ⟶ N.pullback y'.unop).hom.val.app
          (op ⊤) (stackFiniteLocallyFree_restrictOfTrans obj trans f.unop s) =
        ((stackFiniteLocallyFree_trans N f.unop).hom.hom.val.app (op ⊤))
          (((FiniteLocallyFreeSheaf.pullback f.unop.base).map
            (biprod.snd : M.pullback y.unop ⊞ N.pullback y.unop ⟶ N.pullback y.unop)).hom.val.app
              (op ⊤)
            (((eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.unop.base
              (obj y.unop)).symm).val.app (op ⊤))
              (f.unop.base.pullbackSections (obj y.unop).obj ⊤ s))) := by
    rw [hrestrict]
    change (biprod.snd : M.pullback y'.unop ⊞ N.pullback y'.unop ⟶ N.pullback y'.unop).hom.val.app
        (op ⊤)
        (((trans f.unop).hom.hom.val.app (op ⊤))
          (((eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.unop.base
            (obj y.unop)).symm).val.app (op ⊤))
            (f.unop.base.pullbackSections (obj y.unop).obj ⊤ s))) =
      ((stackFiniteLocallyFree_trans N f.unop).hom.hom.val.app (op ⊤))
        (((FiniteLocallyFreeSheaf.pullback f.unop.base).map
          (biprod.snd : M.pullback y.unop ⊞ N.pullback y.unop ⟶ N.pullback y.unop)).hom.val.app
            (op ⊤)
          (((eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.unop.base
            (obj y.unop)).symm).val.app (op ⊤))
            (f.unop.base.pullbackSections (obj y.unop).obj ⊤ s)))
    exact hfull_app _
  have hsection :
      (((FiniteLocallyFreeSheaf.pullback f.unop.base).map
        (biprod.snd : M.pullback y.unop ⊞ N.pullback y.unop ⟶ N.pullback y.unop)).hom.val.app
          (op ⊤))
        (((eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.unop.base
          (obj y.unop)).symm).val.app (op ⊤))
          (f.unop.base.pullbackSections (obj y.unop).obj ⊤ s)) =
      (((eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.unop.base
        (N.pullback y.unop)).symm).val.app (op ⊤))
        (f.unop.base.pullbackSections (N.pullback y.unop).obj ⊤
          ((biprod.snd : M.pullback y.unop ⊞ N.pullback y.unop ⟶
            N.pullback y.unop).hom.val.app (op ⊤) s))) := by
    have hmap :
        eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.unop.base
            (obj y.unop)).symm ≫
            ((FiniteLocallyFreeSheaf.pullback f.unop.base).map
              (biprod.snd : M.pullback y.unop ⊞ N.pullback y.unop ⟶
                N.pullback y.unop)).hom =
          (Scheme.Modules.pullback f.unop.base).map
              (biprod.snd : M.pullback y.unop ⊞ N.pullback y.unop ⟶
                N.pullback y.unop).hom ≫
            eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.unop.base
              (N.pullback y.unop)).symm := by
      rw [FiniteLocallyFreeSheaf.pullback_map_hom]
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans,
        eqToHom_refl, Category.id_comp]
    have hmap_app := congrArg
      (fun φ => (φ.val.app (op ⊤))
        (f.unop.base.pullbackSections (obj y.unop).obj ⊤ s)) hmap
    simp only [SheafOfModules.comp_val, PresheafOfModules.comp_app,
      Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply] at hmap_app
    calc
      _ = ((eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.unop.base
          (N.pullback y.unop)).symm).val.app (op ⊤))
            (((Scheme.Modules.pullback f.unop.base).map
              (biprod.snd : M.pullback y.unop ⊞ N.pullback y.unop ⟶
                N.pullback y.unop).hom).val.app (op ⊤)
              (f.unop.base.pullbackSections (obj y.unop).obj ⊤ s)) := hmap_app
      _ = _ := by
        have hnat := Scheme.Hom.pullbackSections_naturality
          f.unop.base (obj y.unop).obj ⊤
          ((biprod.snd : M.pullback y.unop ⊞ N.pullback y.unop ⟶
            N.pullback y.unop).hom) s
        exact congrArg
          (fun t => ConcreteCategory.hom
            ((eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.unop.base
              (N.pullback y.unop)).symm).val.app (op ⊤)) t) hnat
  change (ConcreteCategory.hom
      ((N.pullbackIso (unop y')).inv.app (op (Over.mk (𝟙 (unop y'))))))
      ((ConcreteCategory.hom
        (((Scheme.Modules.pullbackId (unop y').base).inv.app (N.pullback (unop y')).obj).val.app (op ⊤)))
        ((ConcreteCategory.hom
          ((biprod.snd : M.pullback y'.unop ⊞ N.pullback y'.unop ⟶ N.pullback y'.unop).hom.val.app (op ⊤)))
          (stackFiniteLocallyFree_restrictOfTrans obj trans f.unop s))) =
    (ModuleCat.Hom.hom
      (((biprod.snd : M.pullback y.unop ⊞ N.pullback y.unop ⟶ N.pullback y.unop).hom.val.app (op ⊤) ≫
          ((Scheme.Modules.pullbackId (unop y).base).inv.app (N.pullback (unop y)).obj).val.app (op ⊤) ≫
          (N.pullbackIso (unop y)).inv.app (op (Over.mk (𝟙 (unop y))))) ≫
        N.carrier.val.map f)) s
  rw [hsnd_restrict, hsection]
  change
    ((N.pullbackIso y'.unop).inv.app (op (Over.mk (𝟙 y'.unop))))
      (((Scheme.Modules.pullbackId y'.unop.base).inv.app
        (N.pullback y'.unop).obj).val.app (op ⊤)
        (((stackFiniteLocallyFree_trans N f.unop).hom.hom.val.app (op ⊤))
          (((eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.unop.base
            (N.pullback y.unop)).symm).val.app (op ⊤))
            (f.unop.base.pullbackSections (N.pullback y.unop).obj ⊤
              ((biprod.snd : M.pullback y.unop ⊞ N.pullback y.unop ⟶
                N.pullback y.unop).hom.val.app (op ⊤) s))))) =
      (N.carrier.val.map f)
        ((N.pullbackIso y.unop).inv.app (op (Over.mk (𝟙 y.unop)))
          (((Scheme.Modules.pullbackId y.unop.base).inv.app
            (N.pullback y.unop).obj).val.app (op ⊤)
            ((biprod.snd : M.pullback y.unop ⊞ N.pullback y.unop ⟶
              N.pullback y.unop).hom.val.app (op ⊤) s)))
  exact stackFiniteLocallyFree_carrierProjection_naturality N f
    ((biprod.snd : M.pullback y.unop ⊞ N.pullback y.unop ⟶
      N.pullback y.unop).hom.val.app (op ⊤) s)




end HodgeAtoms.Stack
