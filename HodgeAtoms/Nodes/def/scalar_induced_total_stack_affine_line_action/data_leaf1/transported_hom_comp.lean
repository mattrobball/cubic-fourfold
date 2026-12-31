module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf1.transported_hom
import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf1.transported_hom_eq
import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf1.transported_hom_comp_aux
public import Mathlib.CategoryTheory.Sites.Descent.IsStack
public import TauCeti.CategoryTheory.Sites.Descent.StrongTrans

public section

open CategoryTheory Opposite

namespace HodgeAtoms.Stack

universe vc uc v u

open Pseudofunctor.CoGrothendieck

set_option backward.isDefEq.respectTransparency false in
/-- Composition of transported morphisms is the transported composite. -/
@[blueprint "transported_hom_comp"]
theorem transportedHomComp {C : Type uc} [Category.{vc} C]
    (X : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v, u})
    (P : Pseudofunctor (LocallyDiscrete X.CoGrothendieckᵒᵖ) Cat.{v, u})
    {S : C} (R : Sieve S)
    (D : (totalStack P).DescentData (fun (f : R.arrows.category) ↦ f.obj.hom))
    (x : X.obj ⟨op S⟩)
    (e : (X.toDescentData (fun (f : R.arrows.category) ↦ f.obj.hom)).obj x ≅
      (Pseudofunctor.StrongTrans.mapDescentData (totalStackProj P) (fun (f : R.arrows.category) ↦ f.obj.hom)).obj D)
    {Y : X.CoGrothendieck} (q : Y ⟶ (⟨S, x⟩ : X.CoGrothendieck))
    (i₁ i₂ i₃ : R.arrows.category)
    (f₁ : Y ⟶ domainCartesianLift x i₁.obj.hom) (f₂ : Y ⟶ domainCartesianLift x i₂.obj.hom)
    (f₃ : Y ⟶ domainCartesianLift x i₃.obj.hom)
    (hf₁ : f₁ ≫ cartesianLift x i₁.obj.hom = q) (hf₂ : f₂ ≫ cartesianLift x i₂.obj.hom = q)
    (hf₃ : f₃ ≫ cartesianLift x i₃.obj.hom = q) :
    transportedHom X P R D x e Y q i₁ i₂ f₁ f₂ hf₁ hf₂ ≫
        transportedHom X P R D x e Y q i₂ i₃ f₂ f₃ hf₂ hf₃ =
      transportedHom X P R D x e Y q i₁ i₃ f₁ f₃ hf₁ hf₃ := by
  have hfac₁ : (ι X Y.base).map
      (f₁.fiber ≫ (X.map f₁.base.op.toLoc).toFunctor.map (e.hom.hom i₁)) ≫
      cartesianLift (D.obj i₁).base f₁.base =
      f₁ ≫ (ι X i₁.obj.left).map (e.hom.hom i₁) := by
    have hfac₁' : f₁ = (ι X Y.base).map f₁.fiber ≫
        cartesianLift ((X.map i₁.obj.hom.op.toLoc).toFunctor.obj x) f₁.base :=
      (ι_map_comp_cartesianLift (G := X) (f := f₁.base) (u := f₁.fiber)).symm
    conv_rhs => rw [hfac₁']
    rw [Category.assoc, cartesianLift_comp_ι_map, ← Category.assoc, ← Functor.map_comp]
    rfl
  have hfac₂ : (ι X Y.base).map
      (f₂.fiber ≫ (X.map f₂.base.op.toLoc).toFunctor.map (e.hom.hom i₂)) ≫
      cartesianLift (D.obj i₂).base f₂.base =
      f₂ ≫ (ι X i₂.obj.left).map (e.hom.hom i₂) := by
    have hfac₂' : f₂ = (ι X Y.base).map f₂.fiber ≫
        cartesianLift ((X.map i₂.obj.hom.op.toLoc).toFunctor.obj x) f₂.base :=
      (ι_map_comp_cartesianLift (G := X) (f := f₂.base) (u := f₂.fiber)).symm
    conv_rhs => rw [hfac₂']
    rw [Category.assoc, cartesianLift_comp_ι_map, ← Category.assoc, ← Functor.map_comp]
    rfl
  have hfac₃ : (ι X Y.base).map
      (f₃.fiber ≫ (X.map f₃.base.op.toLoc).toFunctor.map (e.hom.hom i₃)) ≫
      cartesianLift (D.obj i₃).base f₃.base =
      f₃ ≫ (ι X i₃.obj.left).map (e.hom.hom i₃) := by
    have hfac₃' : f₃ = (ι X Y.base).map f₃.fiber ≫
        cartesianLift ((X.map i₃.obj.hom.op.toLoc).toFunctor.obj x) f₃.base :=
      (ι_map_comp_cartesianLift (G := X) (f := f₃.base) (u := f₃.fiber)).symm
    conv_rhs => rw [hfac₃']
    rw [Category.assoc, cartesianLift_comp_ι_map, ← Category.assoc, ← Functor.map_comp]
    rfl
  have hGen : ∀ {j k : R.arrows.category}
      {fj : Y ⟶ domainCartesianLift x j.obj.hom} {fk : Y ⟶ domainCartesianLift x k.obj.hom}
      (hfj : fj ≫ cartesianLift x j.obj.hom = q) (hfk : fk ≫ cartesianLift x k.obj.hom = q),
      fk.fiber ≫ (X.map fk.base.op.toLoc).toFunctor.map (e.hom.hom k) =
        (fj.fiber ≫ (X.map fj.base.op.toLoc).toFunctor.map (e.hom.hom j)) ≫
          (D.hom q.base fj.base fk.base
            (congrArg Pseudofunctor.CoGrothendieck.Hom.base hfj)
            (congrArg Pseudofunctor.CoGrothendieck.Hom.base hfk)).base := by
    intro j k fj fk hfj hfk
    have hcomm0 := e.hom.comm q.base fj.base fk.base
      (congrArg Pseudofunctor.CoGrothendieck.Hom.base hfj)
      (congrArg Pseudofunctor.CoGrothendieck.Hom.base hfk)
    have hcongr₁ := Pseudofunctor.CoGrothendieck.Hom.congr hfj
    have hcongr₂ := Pseudofunctor.CoGrothendieck.Hom.congr hfk
    rw [Pseudofunctor.CoGrothendieck.categoryStruct_comp_fiber] at hcongr₁ hcongr₂
    simp only [CategoryTheory.Functor.map_id, Category.id_comp] at hcongr₁ hcongr₂
    have hL : (((Pseudofunctor.StrongTrans.mapDescentData (totalStackProj P)
          (fun (f : R.arrows.category) ↦ f.obj.hom)).obj D).hom q.base fj.base fk.base
        (congrArg Pseudofunctor.CoGrothendieck.Hom.base hfj)
        (congrArg Pseudofunctor.CoGrothendieck.Hom.base hfk)) =
        (D.hom q.base fj.base fk.base
        (congrArg Pseudofunctor.CoGrothendieck.Hom.base hfj)
        (congrArg Pseudofunctor.CoGrothendieck.Hom.base hfk)).base := by
      simp only [Pseudofunctor.StrongTrans.mapPullHom_def]
      simp [totalStackProj]
      exact Category.id_comp _
    rw [hL] at hcomm0
    have hK : fj.fiber ≫ (((X.toDescentData (fun (f : R.arrows.category) ↦ f.obj.hom)).obj x).hom
            q.base fj.base fk.base
            (congrArg Pseudofunctor.CoGrothendieck.Hom.base hfj)
            (congrArg Pseudofunctor.CoGrothendieck.Hom.base hfk)) = fk.fiber := by
      show fj.fiber ≫ ((X.mapComp' j.obj.hom.op.toLoc fj.base.op.toLoc q.base.op.toLoc _).inv.toNatTrans.app x ≫
        (X.mapComp' k.obj.hom.op.toLoc fk.base.op.toLoc q.base.op.toLoc _).hom.toNatTrans.app x) = fk.fiber
      simp [Pseudofunctor.mapComp', CategoryTheory.PrelaxFunctor.map₂Iso_eqToIso]
      simp only [← Category.assoc]
      rw [hcongr₁]
      simp [Category.assoc, ← hcongr₂, Cat.Hom.inv_hom_id_toNatTrans_app]
    calc fk.fiber ≫ (X.map fk.base.op.toLoc).toFunctor.map (e.hom.hom k)
        = (fj.fiber ≫ (((X.toDescentData (fun (f : R.arrows.category) ↦ f.obj.hom)).obj x).hom
            q.base fj.base fk.base
            (congrArg Pseudofunctor.CoGrothendieck.Hom.base hfj)
            (congrArg Pseudofunctor.CoGrothendieck.Hom.base hfk))) ≫
          (X.map fk.base.op.toLoc).toFunctor.map (e.hom.hom k) := by rw [hK]
      _ = fj.fiber ≫ ((((X.toDescentData (fun (f : R.arrows.category) ↦ f.obj.hom)).obj x).hom
            q.base fj.base fk.base
            (congrArg Pseudofunctor.CoGrothendieck.Hom.base hfj)
            (congrArg Pseudofunctor.CoGrothendieck.Hom.base hfk)) ≫
              (X.map fk.base.op.toLoc).toFunctor.map (e.hom.hom k)) := by rw [Category.assoc]
      _ = fj.fiber ≫ ((X.map fj.base.op.toLoc).toFunctor.map (e.hom.hom j) ≫
              (D.hom q.base fj.base fk.base
                (congrArg Pseudofunctor.CoGrothendieck.Hom.base hfj)
                (congrArg Pseudofunctor.CoGrothendieck.Hom.base hfk)).base) := by
                rw [← hcomm0]
      _ = (fj.fiber ≫ (X.map fj.base.op.toLoc).toFunctor.map (e.hom.hom j)) ≫
              (D.hom q.base fj.base fk.base
                (congrArg Pseudofunctor.CoGrothendieck.Hom.base hfj)
                (congrArg Pseudofunctor.CoGrothendieck.Hom.base hfk)).base := by rw [← Category.assoc]
  have hφ2 : (ι X Y.base).map
      (f₁.fiber ≫ (X.map f₁.base.op.toLoc).toFunctor.map (e.hom.hom i₁)) ≫
      (ι X Y.base).map (D.hom q.base f₁.base f₂.base
        (congrArg Pseudofunctor.CoGrothendieck.Hom.base hf₁)
        (congrArg Pseudofunctor.CoGrothendieck.Hom.base hf₂)).base =
      (ι X Y.base).map
        (f₂.fiber ≫ (X.map f₂.base.op.toLoc).toFunctor.map (e.hom.hom i₂)) := by
    rw [← Functor.map_comp]
    exact congrArg ((ι X Y.base).map) (hGen hf₁ hf₂).symm
  have hφ23 : (ι X Y.base).map
      (f₂.fiber ≫ (X.map f₂.base.op.toLoc).toFunctor.map (e.hom.hom i₂)) ≫
      (ι X Y.base).map (D.hom q.base f₂.base f₃.base
        (congrArg Pseudofunctor.CoGrothendieck.Hom.base hf₂)
        (congrArg Pseudofunctor.CoGrothendieck.Hom.base hf₃)).base =
      (ι X Y.base).map
        (f₃.fiber ≫ (X.map f₃.base.op.toLoc).toFunctor.map (e.hom.hom i₃)) := by
    rw [← Functor.map_comp]
    exact congrArg ((ι X Y.base).map) (hGen hf₂ hf₃).symm
  have hφ13 : (ι X Y.base).map
      (f₁.fiber ≫ (X.map f₁.base.op.toLoc).toFunctor.map (e.hom.hom i₁)) ≫
      (ι X Y.base).map (D.hom q.base f₁.base f₃.base
        (congrArg Pseudofunctor.CoGrothendieck.Hom.base hf₁)
        (congrArg Pseudofunctor.CoGrothendieck.Hom.base hf₃)).base =
      (ι X Y.base).map
        (f₃.fiber ≫ (X.map f₃.base.op.toLoc).toFunctor.map (e.hom.hom i₃)) := by
    rw [← Functor.map_comp]
    exact congrArg ((ι X Y.base).map) (hGen hf₁ hf₃).symm
  rw [transportedHom_eq X P R D x e Y q i₁ i₂ f₁ f₂ hf₁ hf₂ hfac₁.symm hφ2 hfac₂.symm,
    transportedHom_eq X P R D x e Y q i₂ i₃ f₂ f₃ hf₂ hf₃ hfac₂.symm hφ23 hfac₃.symm,
    transportedHom_eq X P R D x e Y q i₁ i₃ f₁ f₃ hf₁ hf₃ hfac₁.symm hφ13 hfac₃.symm]
  have hcomp : (D.hom q.base f₁.base f₂.base
      (congrArg Pseudofunctor.CoGrothendieck.Hom.base hf₁)
      (congrArg Pseudofunctor.CoGrothendieck.Hom.base hf₂)) ≫
      (D.hom q.base f₂.base f₃.base
        (congrArg Pseudofunctor.CoGrothendieck.Hom.base hf₂)
        (congrArg Pseudofunctor.CoGrothendieck.Hom.base hf₃)) =
      (D.hom q.base f₁.base f₃.base
        (congrArg Pseudofunctor.CoGrothendieck.Hom.base hf₁)
        (congrArg Pseudofunctor.CoGrothendieck.Hom.base hf₃)) :=
    D.hom_comp q.base f₁.base f₂.base f₃.base
      (congrArg Pseudofunctor.CoGrothendieck.Hom.base hf₁)
      (congrArg Pseudofunctor.CoGrothendieck.Hom.base hf₂)
      (congrArg Pseudofunctor.CoGrothendieck.Hom.base hf₃)
  have hF : (D.hom q.base f₁.base f₂.base
      (congrArg Pseudofunctor.CoGrothendieck.Hom.base hf₁)
      (congrArg Pseudofunctor.CoGrothendieck.Hom.base hf₂)).fiber ≫
      (((ι X Y.base).op.toPseudofunctor.comp P).map
        (D.hom q.base f₁.base f₂.base
          (congrArg Pseudofunctor.CoGrothendieck.Hom.base hf₁)
          (congrArg Pseudofunctor.CoGrothendieck.Hom.base hf₂)).base.op.toLoc).toFunctor.map
        (D.hom q.base f₂.base f₃.base
          (congrArg Pseudofunctor.CoGrothendieck.Hom.base hf₂)
          (congrArg Pseudofunctor.CoGrothendieck.Hom.base hf₃)).fiber =
    ((D.hom q.base f₁.base f₂.base
        (congrArg Pseudofunctor.CoGrothendieck.Hom.base hf₁)
        (congrArg Pseudofunctor.CoGrothendieck.Hom.base hf₂)) ≫
        (D.hom q.base f₂.base f₃.base
          (congrArg Pseudofunctor.CoGrothendieck.Hom.base hf₂)
          (congrArg Pseudofunctor.CoGrothendieck.Hom.base hf₃))).fiber ≫
      (((ι X Y.base).op.toPseudofunctor.comp P).mapComp
        (D.hom q.base f₂.base f₃.base
          (congrArg Pseudofunctor.CoGrothendieck.Hom.base hf₂)
          (congrArg Pseudofunctor.CoGrothendieck.Hom.base hf₃)).base.op.toLoc
        (D.hom q.base f₁.base f₂.base
          (congrArg Pseudofunctor.CoGrothendieck.Hom.base hf₁)
          (congrArg Pseudofunctor.CoGrothendieck.Hom.base hf₂)).base.op.toLoc).hom.toNatTrans.app
        (((totalStack P).map f₃.base.op.toLoc).toFunctor.obj (D.obj i₃)).fiber := by
    have hFIB := Pseudofunctor.CoGrothendieck.categoryStruct_comp_fiber
      (F := ((ι X Y.base).op.toPseudofunctor.comp P))
      (D.hom q.base f₁.base f₂.base
        (congrArg Pseudofunctor.CoGrothendieck.Hom.base hf₁)
        (congrArg Pseudofunctor.CoGrothendieck.Hom.base hf₂))
      (D.hom q.base f₂.base f₃.base
        (congrArg Pseudofunctor.CoGrothendieck.Hom.base hf₂)
        (congrArg Pseudofunctor.CoGrothendieck.Hom.base hf₃))
    rw [hFIB, Category.assoc, Category.assoc, Cat.Hom.inv_hom_id_toNatTrans_app]
    congr 1
    exact (Category.comp_id _).symm
  repeat rw [Category.assoc]
  rw [pbEq_pbComp_cancel_right hfac₂.symm ((D.obj i₂).fiber)]
  rw [pbComp_symm_hom_right ((ι X Y.base).map
      (f₂.fiber ≫ (X.map f₂.base.op.toLoc).toFunctor.map (e.hom.hom i₂)))
    (cartesianLift (D.obj i₂).base f₂.base) ((D.obj i₂).fiber)]
  repeat rw [Category.assoc]
  have htest := transportedHomComp_middle X P R D x e q i₁ i₂ i₃ f₁ f₂ f₃
    (congrArg Pseudofunctor.CoGrothendieck.Hom.base hf₁)
    (congrArg Pseudofunctor.CoGrothendieck.Hom.base hf₂)
    (congrArg Pseudofunctor.CoGrothendieck.Hom.base hf₃)
    (f₁.fiber ≫ (X.map f₁.base.op.toLoc).toFunctor.map (e.hom.hom i₁))
    (f₂.fiber ≫ (X.map f₂.base.op.toLoc).toFunctor.map (e.hom.hom i₂))
    (f₃.fiber ≫ (X.map f₃.base.op.toLoc).toFunctor.map (e.hom.hom i₃))
    (D.hom q.base f₁.base f₂.base
      (congrArg Pseudofunctor.CoGrothendieck.Hom.base hf₁)
      (congrArg Pseudofunctor.CoGrothendieck.Hom.base hf₂))
    (D.hom q.base f₂.base f₃.base
      (congrArg Pseudofunctor.CoGrothendieck.Hom.base hf₂)
      (congrArg Pseudofunctor.CoGrothendieck.Hom.base hf₃))
    (D.hom q.base f₁.base f₃.base
      (congrArg Pseudofunctor.CoGrothendieck.Hom.base hf₁)
      (congrArg Pseudofunctor.CoGrothendieck.Hom.base hf₃))
    rfl rfl rfl hφ2 hφ23 hφ13 hF
    ((pbComp ((ι X Y.base).map
        (f₃.fiber ≫ (X.map f₃.base.op.toLoc).toFunctor.map (e.hom.hom i₃)))
      (cartesianLift (D.obj i₃).base f₃.base) (D.obj i₃).fiber).symm.hom ≫
      (pbEq (hfac₃.symm).symm (D.obj i₃).fiber ≫
        (pbComp f₃ ((ι X i₃.obj.left).map (e.hom.hom i₃)) (D.obj i₃).fiber).hom))
  rw [htest]

end HodgeAtoms.Stack
