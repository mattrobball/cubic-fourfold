module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete
public import Mathlib.CategoryTheory.Bicategory.Grothendieck
public import Mathlib.CategoryTheory.Bicategory.NaturalTransformation.Pseudo
public import Mathlib.CategoryTheory.Comma.Over.Basic

public section

open CategoryTheory Opposite
open CategoryTheory.Pseudofunctor
open scoped Bicategory

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false

namespace HodgeAtoms.Stack

universe v w

/-- The composition comparison of a restriction along an ordinary functor, at a
factorization given by an equality. -/
theorem compToPseudofunctor_mapComp' {D D' : Type*} [Category* D] [Category* D']
    (H : D ⥤ D') (F : LocallyDiscrete D' ⥤ᵖ Cat.{v, w})
    {x y z : LocallyDiscrete D} (p : x ⟶ y) (q : y ⟶ z) (r : x ⟶ z) (h : p ≫ q = r) :
    (H.toPseudofunctor.comp F).mapComp' p q r h =
      F.mapComp' (H.toPseudofunctor.map p) (H.toPseudofunctor.map q) (H.toPseudofunctor.map r)
        (by subst h; exact (LocallyDiscrete.eq_of_hom (H.toPseudofunctor.mapComp p q).hom).symm) := by
  subst h
  ext x
  simp [mapComp']
  exact (Category.id_comp _).trans (congrArg (fun t => (F.map₂ t).toNatTrans.app x ≫
    (F.mapComp (H.toPseudofunctor.map p) (H.toPseudofunctor.map q)).hom.toNatTrans.app x)
    (Subsingleton.elim _ _))

/-- Lift an arrow of the total category of `J` followed by `B` to the total
category of the slice over `U` followed by `B`, at points of `U` compatible
with the arrow. -/
def coherentPointLift {C D : Type*} [Category* C] [Category* D]
    (J : Cᵒᵖ ⥤ D) (B : LocallyDiscrete D ⥤ᵖ Cat.{v, w}) (U : C)
    {x y : (J.toPseudofunctor.comp B).CoGrothendieck} (φ : x ⟶ y)
    (tx : x.base ⟶ U) (ty : y.base ⟶ U) (h : φ.base ≫ ty = tx) :
    (⟨Over.mk tx, x.fiber⟩ :
      (((Over.forget U).op ⋙ J).toPseudofunctor.comp B).CoGrothendieck) ⟶
      (⟨Over.mk ty, y.fiber⟩ :
        (((Over.forget U).op ⋙ J).toPseudofunctor.comp B).CoGrothendieck) :=
  ⟨Over.homMk φ.base h, φ.fiber⟩

/-- The lift of an arrow is the arrow with the base component lifted over `U`
and the same fibre component. -/
theorem coherentPointLift_eq {C D : Type*} [Category* C] [Category* D]
    (J : Cᵒᵖ ⥤ D) (B : LocallyDiscrete D ⥤ᵖ Cat.{v, w}) (U : C)
    {x y : (J.toPseudofunctor.comp B).CoGrothendieck} (φ : x ⟶ y)
    (tx : x.base ⟶ U) (ty : y.base ⟶ U) (h : φ.base ≫ ty = tx) :
    coherentPointLift J B U φ tx ty h = ⟨Over.homMk φ.base h, φ.fiber⟩ := by
  unfold coherentPointLift
  rfl

/-- Equal arrows of the total category of `J` followed by `B` have equal
lifts to the total category of the slice over `U` followed by `B`. -/
theorem coherentPointLift_congr {C D : Type*} [Category* C] [Category* D]
    (J : Cᵒᵖ ⥤ D) (B : LocallyDiscrete D ⥤ᵖ Cat.{v, w}) (U : C)
    {x y : (J.toPseudofunctor.comp B).CoGrothendieck} {φ ψ : x ⟶ y} (h : φ = ψ)
    (tx : x.base ⟶ U) (ty : y.base ⟶ U) (hφ : φ.base ≫ ty = tx) (hψ : ψ.base ≫ ty = tx) :
    coherentPointLift J B U φ tx ty hφ = coherentPointLift J B U ψ tx ty hψ := by
  cases h
  rfl

/-- Lifting arrows of the total category of `J` followed by `B` to the total
category of the slice over `U` followed by `B` respects composition. -/
theorem coherentPointLift_comp {C D : Type*} [Category* C] [Category* D]
    (J : Cᵒᵖ ⥤ D) (B : LocallyDiscrete D ⥤ᵖ Cat.{v, w}) (U : C)
    {x y z : (J.toPseudofunctor.comp B).CoGrothendieck} (φ : x ⟶ y) (ψ : y ⟶ z)
    (tx : x.base ⟶ U) (ty : y.base ⟶ U) (tz : z.base ⟶ U)
    (hφ : φ.base ≫ ty = tx) (hψ : ψ.base ≫ tz = ty) :
    coherentPointLift J B U (φ ≫ ψ) tx tz
        (by simp only [CoGrothendieck.categoryStruct_comp_base, Category.assoc, hψ, hφ]) =
      coherentPointLift J B U φ tx ty hφ ≫ coherentPointLift J B U ψ ty tz hψ := by
  unfold coherentPointLift
  refine CoGrothendieck.Hom.ext _ _ ?_ ?_
  · apply Over.OverMorphism.ext
    simp only [Over.homMk_left, CoGrothendieck.categoryStruct_comp_base, Over.comp_left]
  · simp only [CoGrothendieck.categoryStruct_comp_fiber, CoGrothendieck.categoryStruct_comp_base]
    rw [← Pseudofunctor.mapComp'_eq_mapComp, ← Pseudofunctor.mapComp'_eq_mapComp,
      compToPseudofunctor_mapComp', compToPseudofunctor_mapComp']
    simp only [eqToHom_refl, Category.comp_id]
    rfl


/-- Three lifts compose to the lift of the composite, and hence to the lift of
any arrow equal to that composite. -/
theorem coherentPointLift_comp3_congr {C D : Type*} [Category* C] [Category* D]
    (J : Cᵒᵖ ⥤ D) (B : LocallyDiscrete D ⥤ᵖ Cat.{v, w}) (U : C)
    {x y z w : (J.toPseudofunctor.comp B).CoGrothendieck} (φ : x ⟶ y) (ψ : y ⟶ z)
    (χ : z ⟶ w) (tx : x.base ⟶ U) (ty : y.base ⟶ U) (tz : z.base ⟶ U) (tw : w.base ⟶ U)
    (hφ : φ.base ≫ ty = tx) (hψ : ψ.base ≫ tz = ty) (hχ : χ.base ≫ tw = tz)
    {θ : x ⟶ w} (hθ : θ = φ ≫ ψ ≫ χ) (hθ' : θ.base ≫ tw = tx) :
    coherentPointLift J B U φ tx ty hφ ≫ coherentPointLift J B U ψ ty tz hψ ≫
        coherentPointLift J B U χ tz tw hχ =
      coherentPointLift J B U θ tx tw hθ' := by
  rw [← coherentPointLift_comp, ← coherentPointLift_comp]
  exact coherentPointLift_congr J B U hθ.symm _ _ _ _

end HodgeAtoms.Stack
