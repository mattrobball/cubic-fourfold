module

public import HodgeAtoms.Nodes.«def».stack_layer.filtered_bicolimit_of_stacks.objectwise_common_stage_bicolimit
import all HodgeAtoms.Nodes.«def».stack_layer.filtered_bicolimit_of_stacks.objectwise_common_stage_bicolimit

/-!
# Unfolding lemmas for common-stage representatives

Equation lemmas for `ObjectwiseBicolimitHomRep.past`, `Agree`, `ofHom` and `restrict`, so that
files building on the objectwise filtered bicolimit can compute with representatives.
-/

public section

open CategoryTheory Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

universe u v w z

namespace HodgeAtoms.ObjectwiseBicolimitHomRep

variable {C : Type u} [Category.{v} C] {I : Type z} [Category.{w} I]
variable {J : GrothendieckTopology C}
variable {D : LocallyDiscrete I ⥤ᵖ StackInGroupoidsOn (C := C) J}

/-- Unfolding of `past`. -/
theorem past_def {U : C} {i j k m : I} (f : i ⟶ k) (g : j ⟶ k) (p : k ⟶ m)
    {x : (D.obj ⟨i⟩).val.obj ⟨op U⟩} {y : (D.obj ⟨j⟩).val.obj ⟨op U⟩}
    (φ : ((D.map ⟨f⟩).hom.app ⟨op U⟩).toFunctor.obj x ⟶
      ((D.map ⟨g⟩).hom.app ⟨op U⟩).toFunctor.obj y) :
    past f g p φ =
      ((D.mapComp ⟨f⟩ ⟨p⟩).hom.hom.as.app ⟨op U⟩).toNatTrans.app x ≫
        eqToHom (congrArg (fun F => F.obj x)
          (Cat.Hom.comp_toFunctor
            ((D.map ⟨f⟩).hom.app ⟨op U⟩) ((D.map ⟨p⟩).hom.app ⟨op U⟩))) ≫
        ((D.map ⟨p⟩).hom.app ⟨op U⟩).toFunctor.map φ ≫
        eqToHom (congrArg (fun F => F.obj y)
          (Cat.Hom.comp_toFunctor
            ((D.map ⟨g⟩).hom.app ⟨op U⟩) ((D.map ⟨p⟩).hom.app ⟨op U⟩)).symm) ≫
        ((D.mapComp ⟨g⟩ ⟨p⟩).inv.hom.as.app ⟨op U⟩).toNatTrans.app y := by
  rfl

/-- Unfolding of `Agree`. -/
theorem agree_iff {U : C} {i j : I}
    {x : (D.obj ⟨i⟩).val.obj ⟨op U⟩} {y : (D.obj ⟨j⟩).val.obj ⟨op U⟩}
    (r s : ObjectwiseBicolimitHomRep J D U i j x y) :
    r.Agree s ↔ ∃ (m : I) (p : r.k ⟶ m) (q : s.k ⟶ m),
      r.fi ≫ p = s.fi ≫ q ∧ r.fj ≫ p = s.fj ≫ q ∧
        HEq (past r.fi r.fj p r.mor) (past s.fi s.fj q s.mor) :=
  by rfl

/-- The stage of `ofHom`. -/
@[simp] theorem ofHom_k {U : C} (i : I) {x y : (D.obj ⟨i⟩).val.obj ⟨op U⟩} (φ : x ⟶ y) :
    (ofHom (J := J) (D := D) i φ).k = i := by rfl

/-- `ofHom` as a structure. -/
theorem ofHom_eq {U : C} (i : I) {x y : (D.obj ⟨i⟩).val.obj ⟨op U⟩} (φ : x ⟶ y) :
    ofHom (J := J) (D := D) i φ = ⟨i, 𝟙 i, 𝟙 i,
      ((D.mapId ⟨i⟩).hom.hom.as.app ⟨op U⟩).toNatTrans.app x ≫ φ ≫
        ((D.mapId ⟨i⟩).inv.hom.as.app ⟨op U⟩).toNatTrans.app y⟩ := by rfl

/-- The stage of a restricted representative. -/
@[simp] theorem restrict_k {V U : C} (f : V ⟶ U) {i j : I}
    {x : (D.obj ⟨i⟩).val.obj ⟨op U⟩} {y : (D.obj ⟨j⟩).val.obj ⟨op U⟩}
    (r : ObjectwiseBicolimitHomRep J D U i j x y) : (r.restrict f).k = r.k := by rfl

/-- A restricted representative as a structure. -/
theorem restrict_eq {V U : C} (f : V ⟶ U) {i j : I}
    {x : (D.obj ⟨i⟩).val.obj ⟨op U⟩} {y : (D.obj ⟨j⟩).val.obj ⟨op U⟩}
    (r : ObjectwiseBicolimitHomRep J D U i j x y) :
    r.restrict f = ⟨r.k, r.fi, r.fj, r.restrictMor f⟩ := by rfl

/-- Unfolding of `restrictMor`. -/
theorem restrictMor_def {V U : C} (f : V ⟶ U) {i j : I}
    {x : (D.obj ⟨i⟩).val.obj ⟨op U⟩} {y : (D.obj ⟨j⟩).val.obj ⟨op U⟩}
    (r : ObjectwiseBicolimitHomRep J D U i j x y) :
    r.restrictMor f =
      eqToHom (congrArg (fun (H : _ ⥤ _) => H.obj x)
          (Cat.Hom.comp_toFunctor
            ((D.obj ⟨i⟩).val.map ⟨f.op⟩)
            ((D.map (⟨r.fi⟩ : (⟨i⟩ : LocallyDiscrete I) ⟶ ⟨r.k⟩)).hom.app ⟨op V⟩)).symm) ≫
        ((D.map (⟨r.fi⟩ : (⟨i⟩ : LocallyDiscrete I) ⟶ ⟨r.k⟩)).hom.naturality
          ⟨f.op⟩).hom.toNatTrans.app x ≫
        eqToHom (congrArg (fun (H : _ ⥤ _) => H.obj x)
          (Cat.Hom.comp_toFunctor
            ((D.map (⟨r.fi⟩ : (⟨i⟩ : LocallyDiscrete I) ⟶ ⟨r.k⟩)).hom.app ⟨op U⟩)
            ((D.obj ⟨r.k⟩).val.map ⟨f.op⟩))) ≫
        (((D.obj ⟨r.k⟩).val.map ⟨f.op⟩).toFunctor.map r.mor) ≫
        eqToHom (congrArg (fun (H : _ ⥤ _) => H.obj y)
          (Cat.Hom.comp_toFunctor
            ((D.map (⟨r.fj⟩ : (⟨j⟩ : LocallyDiscrete I) ⟶ ⟨r.k⟩)).hom.app ⟨op U⟩)
            ((D.obj ⟨r.k⟩).val.map ⟨f.op⟩)).symm) ≫
        ((D.map (⟨r.fj⟩ : (⟨j⟩ : LocallyDiscrete I) ⟶ ⟨r.k⟩)).hom.naturality
          ⟨f.op⟩).inv.toNatTrans.app y ≫
        eqToHom (congrArg (fun (H : _ ⥤ _) => H.obj y)
          (Cat.Hom.comp_toFunctor
            ((D.obj ⟨j⟩).val.map ⟨f.op⟩)
            ((D.map (⟨r.fj⟩ : (⟨j⟩ : LocallyDiscrete I) ⟶ ⟨r.k⟩)).hom.app ⟨op V⟩))) := by
  rfl

end HodgeAtoms.ObjectwiseBicolimitHomRep
