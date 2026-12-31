module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf1.transported_obj
public import Mathlib.CategoryTheory.Sites.Descent.IsStack
public import TauCeti.CategoryTheory.Sites.Descent.StrongTrans
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.map_comp_cartesianLift

public section
open CategoryTheory Opposite

namespace HodgeAtoms.Stack

universe vc uc v u

open Pseudofunctor.CoGrothendieck

set_option backward.isDefEq.respectTransparency false in
/-- Compatibility morphisms of the transported datum. -/
@[expose, blueprint "transported_hom"]
public def transportedHom {C : Type uc} [Category.{vc} C]
    (X : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v, u})
    (P : Pseudofunctor (LocallyDiscrete X.CoGrothendieckᵒᵖ) Cat.{v, u})
    {S : C} (R : Sieve S)
    (D : (totalStack P).DescentData (fun (f : R.arrows.category) ↦ f.obj.hom))
    (x : X.obj ⟨op S⟩)
    (e : (X.toDescentData (fun (f : R.arrows.category) ↦ f.obj.hom)).obj x ≅
      (Pseudofunctor.StrongTrans.mapDescentData (totalStackProj P) (fun (f : R.arrows.category) ↦ f.obj.hom)).obj D)
    (Y : X.CoGrothendieck) (q : Y ⟶ (⟨S, x⟩ : X.CoGrothendieck))
    (i₁ i₂ : R.arrows.category)
    (f₁ : Y ⟶ domainCartesianLift x i₁.obj.hom)
    (f₂ : Y ⟶ domainCartesianLift x i₂.obj.hom)
    (hf₁ : f₁ ≫ cartesianLift x i₁.obj.hom = q)
    (hf₂ : f₂ ≫ cartesianLift x i₂.obj.hom = q) :
    (P.map f₁.op.toLoc).toFunctor.obj (transportedObj X P R D x e i₁) ⟶
      (P.map f₂.op.toLoc).toFunctor.obj (transportedObj X P R D x e i₂) :=
  by
    have hf₁' : f₁.base ≫ i₁.obj.hom = q.base :=
      congrArg Pseudofunctor.CoGrothendieck.Hom.base hf₁
    have hf₂' : f₂.base ≫ i₂.obj.hom = q.base :=
      congrArg Pseudofunctor.CoGrothendieck.Hom.base hf₂
    set δ := D.hom q.base f₁.base f₂.base hf₁' hf₂' with hδdef
    set φ₁ := f₁.fiber ≫ (X.map f₁.base.op.toLoc).toFunctor.map (e.hom.hom i₁) with hφ₁def
    set φ₂ := f₂.fiber ≫ (X.map f₂.base.op.toLoc).toFunctor.map (e.hom.hom i₂) with hφ₂def
    have hφ : φ₂ = φ₁ ≫ δ.base := by
      have hcomm0 := e.hom.comm q.base f₁.base f₂.base hf₁' hf₂'
      have hcongr₁ := Pseudofunctor.CoGrothendieck.Hom.congr hf₁
      have hcongr₂ := Pseudofunctor.CoGrothendieck.Hom.congr hf₂
      rw [Pseudofunctor.CoGrothendieck.categoryStruct_comp_fiber] at hcongr₁ hcongr₂
      simp only [CategoryTheory.Functor.map_id, Category.id_comp] at hcongr₁ hcongr₂
      have hL : (((Pseudofunctor.StrongTrans.mapDescentData (totalStackProj P)
            (fun (f : R.arrows.category) ↦ f.obj.hom)).obj D).hom q.base f₁.base f₂.base
          hf₁' hf₂') = (D.hom q.base f₁.base f₂.base hf₁' hf₂').base := by
        simp only [Pseudofunctor.StrongTrans.mapPullHom_def]
        simp [totalStackProj]
        exact Category.id_comp _
      rw [hL] at hcomm0
      have hK : f₁.fiber ≫ (((X.toDescentData (fun (f : R.arrows.category) ↦ f.obj.hom)).obj x).hom
              q.base f₁.base f₂.base hf₁' hf₂') = f₂.fiber := by
        show f₁.fiber ≫ ((X.mapComp' i₁.obj.hom.op.toLoc f₁.base.op.toLoc q.base.op.toLoc _).inv.toNatTrans.app x ≫
          (X.mapComp' i₂.obj.hom.op.toLoc f₂.base.op.toLoc q.base.op.toLoc _).hom.toNatTrans.app x) = f₂.fiber
        simp [Pseudofunctor.mapComp', CategoryTheory.PrelaxFunctor.map₂Iso_eqToIso,
          CategoryTheory.PrelaxFunctor.map₂_eqToHom]
        simp only [← Category.assoc]
        rw [hcongr₁]
        simp [Category.assoc, ← hcongr₂, Cat.Hom.inv_hom_id_toNatTrans_app]
      rw [hφ₁def, hφ₂def, hδdef]
      calc f₂.fiber ≫ (X.map f₂.base.op.toLoc).toFunctor.map (e.hom.hom i₂)
          = (f₁.fiber ≫ (((X.toDescentData (fun (f : R.arrows.category) ↦ f.obj.hom)).obj x).hom
              q.base f₁.base f₂.base hf₁' hf₂')) ≫
            (X.map f₂.base.op.toLoc).toFunctor.map (e.hom.hom i₂) := by rw [hK]
        _ = f₁.fiber ≫ ((((X.toDescentData (fun (f : R.arrows.category) ↦ f.obj.hom)).obj x).hom
              q.base f₁.base f₂.base hf₁' hf₂') ≫
            (X.map f₂.base.op.toLoc).toFunctor.map (e.hom.hom i₂)) := by rw [Category.assoc]
        _ = f₁.fiber ≫ ((X.map f₁.base.op.toLoc).toFunctor.map (e.hom.hom i₁) ≫
            (D.hom q.base f₁.base f₂.base hf₁' hf₂').base) := by
              rw [← hcomm0]
        _ = (f₁.fiber ≫ (X.map f₁.base.op.toLoc).toFunctor.map (e.hom.hom i₁)) ≫
            (D.hom q.base f₁.base f₂.base hf₁' hf₂').base := by rw [← Category.assoc]
    have hfac₁ : f₁ = (ι X Y.base).map f₁.fiber ≫
        cartesianLift ((X.map i₁.obj.hom.op.toLoc).toFunctor.obj x) f₁.base :=
      (ι_map_comp_cartesianLift (G := X) (f := f₁.base) (u := f₁.fiber)).symm
    have hfac₂ : f₂ = (ι X Y.base).map f₂.fiber ≫
        cartesianLift ((X.map i₂.obj.hom.op.toLoc).toFunctor.obj x) f₂.base :=
      (ι_map_comp_cartesianLift (G := X) (f := f₂.base) (u := f₂.fiber)).symm
    have hψ₁ : f₁ ≫ (ι X i₁.obj.left).map (e.hom.hom i₁) =
        (ι X Y.base).map φ₁ ≫ cartesianLift (D.obj i₁).base f₁.base := by
      conv_lhs => rw [hfac₁]
      rw [Category.assoc, cartesianLift_comp_ι_map, ← Category.assoc, ← Functor.map_comp, ← hφ₁def]
      rfl
    have hψ₂ : f₂ ≫ (ι X i₂.obj.left).map (e.hom.hom i₂) =
        (ι X Y.base).map φ₂ ≫ cartesianLift (D.obj i₂).base f₂.base := by
      conv_lhs => rw [hfac₂]
      rw [Category.assoc, cartesianLift_comp_ι_map, ← Category.assoc, ← Functor.map_comp, ← hφ₂def]
      rfl
    have hφ2 : (ι X Y.base).map φ₁ ≫ (ι X Y.base).map δ.base = (ι X Y.base).map φ₂ := by
      rw [hφ]
      exact ((ι X Y.base).map_comp φ₁ δ.base).symm
    exact (pbComp f₁ ((ι X i₁.obj.left).map (e.hom.hom i₁)) (D.obj i₁).fiber).symm.hom ≫
      pbEq hψ₁ (D.obj i₁).fiber ≫
      (pbComp ((ι X Y.base).map φ₁) (cartesianLift (D.obj i₁).base f₁.base)
        (D.obj i₁).fiber).hom ≫
      (P.map ((ι X Y.base).map φ₁).op.toLoc).toFunctor.map δ.fiber ≫
      (pbComp ((ι X Y.base).map φ₁) ((ι X Y.base).map δ.base)
        ((P.map (cartesianLift (D.obj i₂).base f₂.base).op.toLoc).toFunctor.obj
          (D.obj i₂).fiber)).symm.hom ≫
      pbEq hφ2 ((P.map (cartesianLift (D.obj i₂).base f₂.base).op.toLoc).toFunctor.obj
        (D.obj i₂).fiber) ≫
      (pbComp ((ι X Y.base).map φ₂) (cartesianLift (D.obj i₂).base f₂.base)
        (D.obj i₂).fiber).symm.hom ≫
      pbEq hψ₂.symm (D.obj i₂).fiber ≫
      (pbComp f₂ ((ι X i₂.obj.left).map (e.hom.hom i₂)) (D.obj i₂).fiber).hom

end HodgeAtoms.Stack
