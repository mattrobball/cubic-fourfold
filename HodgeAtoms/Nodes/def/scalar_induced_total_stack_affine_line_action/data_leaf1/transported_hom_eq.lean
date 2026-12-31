module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf1.transported_hom

public section

open CategoryTheory Opposite

namespace HodgeAtoms.Stack

universe vc uc v u

open Pseudofunctor.CoGrothendieck

set_option backward.isDefEq.respectTransparency false in
/-- Unfolding equation for `transportedHom`: the compatibility morphism is the explicit
composite of the cartesian-lift identification, the descent-datum compatibility and the
transport along the comparison `e`. The three identifications used in the composite are
supplied as hypotheses. API for the sealed definition `transportedHom`. -/
public theorem transportedHom_eq {C : Type uc} [Category.{vc} C]
    (X : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v, u})
    (P : Pseudofunctor (LocallyDiscrete X.CoGrothendieckᵒᵖ) Cat.{v, u})
    {S : C} (R : Sieve S)
    (D : (totalStack P).DescentData (fun (f : R.arrows.category) ↦ f.obj.hom))
    (x : X.obj ⟨op S⟩)
    (e : (X.toDescentData (fun (f : R.arrows.category) ↦ f.obj.hom)).obj x ≅
      (Pseudofunctor.StrongTrans.mapDescentData (totalStackProj P) (fun (f : R.arrows.category) ↦ f.obj.hom)).obj D)
    (Y : X.CoGrothendieck) (q : Y ⟶ (⟨S, x⟩ : X.CoGrothendieck))
    (i₁ i₂ : R.arrows.category)
    (f₁ : Y ⟶ domainCartesianLift x i₁.obj.hom) (f₂ : Y ⟶ domainCartesianLift x i₂.obj.hom)
    (hf₁ : f₁ ≫ cartesianLift x i₁.obj.hom = q) (hf₂ : f₂ ≫ cartesianLift x i₂.obj.hom = q)
    (hψ₁ : f₁ ≫ (ι X i₁.obj.left).map (e.hom.hom i₁) =
      (ι X Y.base).map
        (f₁.fiber ≫ (X.map f₁.base.op.toLoc).toFunctor.map (e.hom.hom i₁)) ≫
      cartesianLift (D.obj i₁).base f₁.base)
    (hφc : (ι X Y.base).map
        (f₁.fiber ≫ (X.map f₁.base.op.toLoc).toFunctor.map (e.hom.hom i₁)) ≫
      (ι X Y.base).map (D.hom q.base f₁.base f₂.base
        (congrArg Pseudofunctor.CoGrothendieck.Hom.base hf₁)
        (congrArg Pseudofunctor.CoGrothendieck.Hom.base hf₂)).base =
      (ι X Y.base).map
        (f₂.fiber ≫ (X.map f₂.base.op.toLoc).toFunctor.map (e.hom.hom i₂)))
    (hψ₂ : f₂ ≫ (ι X i₂.obj.left).map (e.hom.hom i₂) =
      (ι X Y.base).map
        (f₂.fiber ≫ (X.map f₂.base.op.toLoc).toFunctor.map (e.hom.hom i₂)) ≫
      cartesianLift (D.obj i₂).base f₂.base) :
    transportedHom X P R D x e Y q i₁ i₂ f₁ f₂ hf₁ hf₂ =
    (pbComp f₁ ((ι X i₁.obj.left).map (e.hom.hom i₁)) (D.obj i₁).fiber).symm.hom ≫
      pbEq hψ₁ (D.obj i₁).fiber ≫
      (pbComp ((ι X Y.base).map
          (f₁.fiber ≫ (X.map f₁.base.op.toLoc).toFunctor.map (e.hom.hom i₁)))
        (cartesianLift (D.obj i₁).base f₁.base) (D.obj i₁).fiber).hom ≫
      (P.map ((ι X Y.base).map
          (f₁.fiber ≫ (X.map f₁.base.op.toLoc).toFunctor.map (e.hom.hom i₁))).op.toLoc).toFunctor.map
        (D.hom q.base f₁.base f₂.base
          (congrArg Pseudofunctor.CoGrothendieck.Hom.base hf₁)
          (congrArg Pseudofunctor.CoGrothendieck.Hom.base hf₂)).fiber ≫
      (pbComp ((ι X Y.base).map
          (f₁.fiber ≫ (X.map f₁.base.op.toLoc).toFunctor.map (e.hom.hom i₁)))
        ((ι X Y.base).map (D.hom q.base f₁.base f₂.base
          (congrArg Pseudofunctor.CoGrothendieck.Hom.base hf₁)
          (congrArg Pseudofunctor.CoGrothendieck.Hom.base hf₂)).base)
        ((P.map (cartesianLift (D.obj i₂).base f₂.base).op.toLoc).toFunctor.obj
          (D.obj i₂).fiber)).symm.hom ≫
      pbEq hφc ((P.map (cartesianLift (D.obj i₂).base f₂.base).op.toLoc).toFunctor.obj
        (D.obj i₂).fiber) ≫
      (pbComp ((ι X Y.base).map
          (f₂.fiber ≫ (X.map f₂.base.op.toLoc).toFunctor.map (e.hom.hom i₂)))
        (cartesianLift (D.obj i₂).base f₂.base) (D.obj i₂).fiber).symm.hom ≫
      pbEq hψ₂.symm (D.obj i₂).fiber ≫
      (pbComp f₂ ((ι X i₂.obj.left).map (e.hom.hom i₂)) (D.obj i₂).fiber).hom := by
  rfl

end HodgeAtoms.Stack
