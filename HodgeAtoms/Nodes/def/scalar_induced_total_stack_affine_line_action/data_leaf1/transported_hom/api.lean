module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf1.transported_hom
public import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf3.total_stack_comparison

import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf3.total_stack_comparison.api
import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf1.transported_hom_eq

import all HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf1.transported_obj
import all HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf1.total_stack_projection

public section

open CategoryTheory Opposite Pseudofunctor.CoGrothendieck

namespace HodgeAtoms.Stack

universe vc uc v u

set_option backward.isDefEq.respectTransparency false in
/-- The two transported arrows factor through the comparison of the first pulled-back object. -/
@[blueprint "transported_hom_comparison_factor"]
theorem transportedHom_comparison_factor {C : Type uc} [Category.{vc} C]
    (X : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v, u})
    (P : Pseudofunctor (LocallyDiscrete X.CoGrothendieckᵒᵖ) Cat.{v, u})
    {S : C} (R : Sieve S)
    (D : (totalStack P).DescentData (fun (f : R.arrows.category) ↦ f.obj.hom))
    (x : X.obj ⟨op S⟩)
    (e : (X.toDescentData (fun (f : R.arrows.category) ↦ f.obj.hom)).obj x ≅
      (Pseudofunctor.StrongTrans.mapDescentData (totalStackProj P)
        (fun (f : R.arrows.category) ↦ f.obj.hom)).obj D)
    {Y : X.CoGrothendieck} (q : Y ⟶ (⟨S, x⟩ : X.CoGrothendieck))
    {i₁ i₂ : R.arrows.category}
    (f₁ : Y ⟶ domainCartesianLift x i₁.obj.hom)
    (f₂ : Y ⟶ domainCartesianLift x i₂.obj.hom)
    (hf₁ : f₁ ≫ cartesianLift x i₁.obj.hom = q)
    (hf₂ : f₂ ≫ cartesianLift x i₂.obj.hom = q) :
    let B := domainCartesianLift (F := totalStack P) (D.obj i₁) f₁.base
    let A₂ : (totalStack P).CoGrothendieck := ⟨i₂.obj.left, D.obj i₂⟩
    let m₁ : (ι X i₁.obj.left).obj ((X.map i₁.obj.hom.op.toLoc).toFunctor.obj x) ⟶
        (ι X i₁.obj.left).obj (D.obj i₁).base := (ι X i₁.obj.left).map (e.hom.hom i₁)
    let m₂ : (ι X i₂.obj.left).obj ((X.map i₂.obj.hom.op.toLoc).toFunctor.obj x) ⟶
        (ι X i₂.obj.left).obj (D.obj i₂).base := (ι X i₂.obj.left).map (e.hom.hom i₂)
    let E := domainCartesianLift (F := P) (transportedObj X P R D x e i₁) f₁
    let δ : B ⟶ A₂ := ⟨f₂.base, D.hom q.base f₁.base f₂.base
      (congrArg Hom.base hf₁) (congrArg Hom.base hf₂)⟩
    ∃ r : E ⟶ (totalStackComparison P).obj B,
      r.base.base = 𝟙 Y.base ∧
      r ≫ (totalStackComparison P).map (cartesianLift (F := totalStack P) (D.obj i₁) f₁.base) =
        cartesianLift (F := P) (transportedObj X P R D x e i₁) f₁ ≫
          cartesianLift (F := P) (D.obj i₁).fiber m₁ ∧
      r ≫ (totalStackComparison P).map δ =
        (Hom.mk f₂ (transportedHom X P R D x e Y q i₁ i₂ f₁ f₂ hf₁ hf₂) :
          E ⟶ ⟨domainCartesianLift x i₂.obj.hom, transportedObj X P R D x e i₂⟩) ≫
          cartesianLift (F := P) (D.obj i₂).fiber m₂ := by
  dsimp only
  have factor {i : R.arrows.category}
      (f : Y ⟶ domainCartesianLift x i.obj.hom) :
      f ≫ (ι X i.obj.left).map (e.hom.hom i) =
        (ι X Y.base).map (f.fiber ≫ (X.map f.base.op.toLoc).toFunctor.map (e.hom.hom i)) ≫
          cartesianLift (D.obj i).base f.base := by
    have hf : f = (ι X Y.base).map f.fiber ≫
        cartesianLift ((X.map i.obj.hom.op.toLoc).toFunctor.obj x) f.base :=
      (ι_map_comp_cartesianLift (G := X) (f := f.base) (u := f.fiber)).symm
    conv_lhs => rw [hf]
    rw [Category.assoc, cartesianLift_comp_ι_map, ← Category.assoc, ← Functor.map_comp]
    rfl
  let m₁ := (ι X i₁.obj.left).map (e.hom.hom i₁)
  let m₂ := (ι X i₂.obj.left).map (e.hom.hom i₂)
  let c₁ := cartesianLift (F := X) (D.obj i₁).base f₁.base
  let c₂ := cartesianLift (F := X) (D.obj i₂).base f₂.base
  let a₁ := (ι X Y.base).map
    (f₁.fiber ≫ (X.map f₁.base.op.toLoc).toFunctor.map (e.hom.hom i₁))
  let a₂ := (ι X Y.base).map
    (f₂.fiber ≫ (X.map f₂.base.op.toLoc).toFunctor.map (e.hom.hom i₂))
  have h₁ : f₁ ≫ m₁ = a₁ ≫ c₁ := factor f₁
  have h₂ : f₂ ≫ m₂ = a₂ ≫ c₂ := factor f₂
  have assemble {A B B' C' : X.CoGrothendieck} {f : A ⟶ B} {m : B ⟶ C'}
      {a : A ⟶ B'} {c : B' ⟶ C'} (h : f ≫ m = a ≫ c)
      (p : P.obj ⟨op C'⟩) {V : P.obj ⟨op A⟩}
      (w : V ⟶ (P.map f.op.toLoc).toFunctor.obj ((P.map m.op.toLoc).toFunctor.obj p)) :
      (Hom.mk a (w ≫ (pbComp f m p).inv ≫ pbEq h p ≫ (pbComp a c p).hom) :
        (⟨A, V⟩ : P.CoGrothendieck) ⟶ domainCartesianLift p c) ≫ cartesianLift p c =
      (Hom.mk f w : (⟨A, V⟩ : P.CoGrothendieck) ⟶ domainCartesianLift p m) ≫
        cartesianLift p m := by
    refine Hom.ext _ _ h.symm ?_
    change (w ≫ (pbComp f m p).inv ≫ pbEq h p ≫ (pbComp a c p).hom) ≫
        (P.map a.op.toLoc).toFunctor.map (𝟙 _) ≫ (pbComp a c p).inv =
      (w ≫ (P.map f.op.toLoc).toFunctor.map (𝟙 _) ≫ (pbComp f m p).inv) ≫ pbEq h p
    simp only [CategoryTheory.Functor.map_id, Category.id_comp, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]
  let r : domainCartesianLift (F := P) (transportedObj X P R D x e i₁) f₁ ⟶
      (totalStackComparison P).obj (domainCartesianLift (D.obj i₁) f₁.base) :=
    ⟨a₁, 𝟙 _ ≫ (pbComp f₁ m₁ (D.obj i₁).fiber).inv ≫ pbEq h₁ (D.obj i₁).fiber ≫
      (pbComp a₁ c₁ (D.obj i₁).fiber).hom⟩
  refine ⟨r, rfl, ?_, ?_⟩
  · rw [totalStackComparison_factor]
    change r ≫ ((coGrothendieckPrecomp (ι X Y.base) P).map (𝟙 _) ≫
      cartesianLift (F := P) (D.obj i₁).fiber c₁) = _
    rw [CategoryTheory.Functor.map_id]
    exact (congrArg (r ≫ ·) (Category.id_comp _)).trans
      (assemble h₁ (D.obj i₁).fiber (𝟙 _))
  · have hb₁ : f₁.base ≫ i₁.obj.hom = q.base := congrArg Hom.base hf₁
    have hb₂ : f₂.base ≫ i₂.obj.hom = q.base := congrArg Hom.base hf₂
    let δ := D.hom q.base f₁.base f₂.base hb₁ hb₂
    let θ := ((X.toDescentData (fun f : R.arrows.category ↦ f.obj.hom)).obj x).hom
      q.base f₁.base f₂.base hb₁ hb₂
    have hθ : f₁.fiber ≫ θ = f₂.fiber := by
      have hcongr₁ := Hom.congr hf₁
      have hcongr₂ := Hom.congr hf₂
      rw [categoryStruct_comp_fiber] at hcongr₁ hcongr₂
      simp only [CategoryTheory.Functor.map_id, Category.id_comp] at hcongr₁ hcongr₂
      show f₁.fiber ≫ ((X.mapComp' i₁.obj.hom.op.toLoc f₁.base.op.toLoc
        q.base.op.toLoc _).inv.toNatTrans.app x ≫
        (X.mapComp' i₂.obj.hom.op.toLoc f₂.base.op.toLoc q.base.op.toLoc _).hom.toNatTrans.app x) =
        f₂.fiber
      simp [Pseudofunctor.mapComp', PrelaxFunctor.map₂Iso_eqToIso]
      simp only [← Category.assoc]
      rw [hcongr₁]
      simp [Category.assoc, ← hcongr₂, Cat.Hom.inv_hom_id_toNatTrans_app]
    have hcomm :
        (X.map f₁.base.op.toLoc).toFunctor.map (e.hom.hom i₁) ≫ δ.base =
          θ ≫ (X.map f₂.base.op.toLoc).toFunctor.map (e.hom.hom i₂) := by
      have h := e.hom.comm q.base f₁.base f₂.base hb₁ hb₂
      simp only [Pseudofunctor.StrongTrans.mapPullHom_def] at h
      change (X.map f₁.base.op.toLoc).toFunctor.map (e.hom.hom i₁) ≫
          (𝟙 _ ≫ δ.base ≫ 𝟙 _) =
            θ ≫ (X.map f₂.base.op.toLoc).toFunctor.map (e.hom.hom i₂) at h
      simpa only [Category.id_comp, Category.comp_id] using h
    have hφ : a₁ ≫ (ι X Y.base).map δ.base = a₂ := by
      dsimp only [a₁, a₂]
      rw [← CategoryTheory.Functor.map_comp, Category.assoc, hcomm, ← Category.assoc, hθ]
    let t := transportedHom X P R D x e Y q i₁ i₂ f₁ f₂ hf₁ hf₂
    let p₂ := (D.obj i₂).fiber
    let A₂ := (P.map c₂.op.toLoc).toFunctor.obj p₂
    let b := (ι X Y.base).map δ.base
    let r₂ : domainCartesianLift (F := P) (transportedObj X P R D x e i₁) f₁ ⟶
        domainCartesianLift (F := P) p₂ c₂ :=
      ⟨a₂, t ≫ (pbComp f₂ m₂ p₂).inv ≫ pbEq h₂ p₂ ≫ (pbComp a₂ c₂ p₂).hom⟩
    have ht :
        t = r.fiber ≫ (P.map a₁.op.toLoc).toFunctor.map δ.fiber ≫
          (pbComp a₁ b A₂).inv ≫ pbEq hφ A₂ ≫
            (pbComp a₂ c₂ p₂).inv ≫ pbEq h₂.symm p₂ ≫ (pbComp f₂ m₂ p₂).hom := by
      simpa only [r, t, p₂, A₂, b, a₁, a₂, c₁, c₂, m₁, m₂, δ, Category.id_comp, Category.assoc, Iso.symm_hom] using
        transportedHom_eq X P R D x e Y q i₁ i₂ f₁ f₂ hf₁ hf₂ h₁ hφ h₂
    have h₂fiber :
        r₂.fiber = r.fiber ≫ (P.map a₁.op.toLoc).toFunctor.map δ.fiber ≫
          (pbComp a₁ b A₂).inv ≫ pbEq hφ A₂ := by
      change t ≫ (pbComp f₂ m₂ p₂).inv ≫ pbEq h₂ p₂ ≫ (pbComp a₂ c₂ p₂).hom = _
      rw [ht]
      simp only [Category.assoc, Iso.hom_inv_id_assoc, pbEq, eqToHom_trans_assoc,
        eqToHom_refl, Category.id_comp, Iso.inv_hom_id, Category.comp_id]
    have hrδ : r ≫ (coGrothendieckPrecomp (ι X Y.base) P).map δ = r₂ := by
      refine Hom.ext _ _ hφ ?_
      change r.fiber ≫ (P.map a₁.op.toLoc).toFunctor.map δ.fiber ≫
        (pbComp a₁ b A₂).inv = r₂.fiber ≫ pbEq hφ.symm A₂
      rw [h₂fiber]
      simp only [Category.assoc, pbEq, eqToHom_trans, eqToHom_refl, Category.comp_id]
    rw [totalStackComparison_factor]
    change r ≫ ((coGrothendieckPrecomp (ι X Y.base) P).map δ ≫
      cartesianLift (F := P) p₂ c₂) = _
    rw [← Category.assoc, hrδ]
    exact assemble h₂ p₂ t

end HodgeAtoms.Stack
