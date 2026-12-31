module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.stable_map_virtual_class_target_iso.target_postcomp_forgetful.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.stable_map_virtual_class_target_iso.target_postcomp_morphism.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism.degree_specialization_public.degreeForgetfulMorphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism_public.forgetfulMorphismOn
public import HodgeAtoms.Nodes.«def».stack_layer.cat_universe_lift_strong_trans
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.stable_map_virtual_class_target_iso.target_postcomp_forgetful.api
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.stable_map_virtual_class_target_iso.target_postcomp_morphism
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.stable_map_virtual_class_target_iso.postcomp_slice_basic
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.stable_map_virtual_class_target_iso.postcomp_slice_coherence
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.stable_map_virtual_class_target_iso.postcomp_fullsubcategory
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.stable_map_virtual_class_target_iso.postcomp_fullsubcategory.api
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism.degree_specialization_public.degreeForgetfulMorphism
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism_public.forgetfulMorphismOn
import HodgeAtoms.Nodes.«def».stack_layer.lift_strong_trans_iso

noncomputable section


open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open AlgebraicTopology AlgebraicTopology.Singular
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

open HodgeAtoms.Stack

universe u v u' v' w

theorem forgetful_postcomp_app_iso_hom_app
    (Y Y' : SmoothProjectiveComplexVariety) (e : Y.scheme ≅ Y'.scheme)
    (he : e.hom ≫ Y'.structureMap = Y.structureMap) (n : ℕ)
    (β : IntegralSingularHomology 2 (ComplexPoint Y.over))
    (β' : IntegralSingularHomology 2 (ComplexPoint Y'.over))
    (hβback : β = IntegralKronecker.integralHomologyMap 2
      (complexAnalytification.map
        (Over.homMk e.symm.hom (schemeIso_inv_comp_structureMap e he) :
          Y'.over ⟶ Y.over)) β') :
    letI : (degreeStableMapProperty Y n β).IsClosedUnderMapObj :=
      degreeStableMapProperty_isClosed Y n β
    letI : (degreeStableMapProperty Y' n β').IsClosedUnderMapObj :=
      degreeStableMapProperty_isClosed Y' n β'
    ∀ (T : LocallyDiscrete (Over (Spec (.of ℂ)))ᵒᵖ)
      (X : ((degreeStableMapProperty Y' n β').fullsubcategory.comp catULift).obj T),
    (forgetful_postcomp_app_iso Y Y' e he n β β' hβback T).hom.toNatTrans.app X = 𝟙 _ := by
  letI : (degreeStableMapProperty Y n β).IsClosedUnderMapObj :=
    degreeStableMapProperty_isClosed Y n β
  letI : (degreeStableMapProperty Y' n β').IsClosedUnderMapObj :=
    degreeStableMapProperty_isClosed Y' n β'
  intro T X
  simp [forgetful_postcomp_app_iso]
  rfl

theorem forgetfulMorphismOn_naturality_hom_app
    {S Y : Scheme.{u}} {sY : Y ⟶ S} {n : ℕ}
    (P : (markedMapSlicePseudofunctor sY n).ObjectProperty) [P.IsClosedUnderMapObj]
    {T T' : LocallyDiscrete (Over S)ᵒᵖ} (f : T ⟶ T')
    (F : (P.fullsubcategory.comp catULift.{u + 1}).obj T) :
    ((forgetfulMorphismOn P).naturality f).hom.toNatTrans.app F =
      (ObjectProperty.isoMk _ (Core.isoMk
        (MarkedCurveFamily.ofPointedPullbackIso f.as.unop.left
          F.obj.of.obj.curve))).hom := by
  rfl

theorem forgetfulMorphismOn_app_map_left_hom
    {S Y : Scheme.{u}} {sY : Y ⟶ S} {n : ℕ}
    (P : (markedMapSlicePseudofunctor sY n).ObjectProperty) [P.IsClosedUnderMapObj]
    (T : LocallyDiscrete (Over S)ᵒᵖ)
    {x y : (P.fullsubcategory.comp catULift.{u + 1}).obj T}
    (φ : x ⟶ y) :
    ((((forgetfulMorphismOn P).app T).toFunctor.map φ).hom.iso.hom).1.left.hom =
      yoneda.map (φ.down.hom.iso.hom.hom.curve.hom) := by
  rfl

theorem degreeForgetfulMorphism_naturality_hom_app
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : IntegralSingularHomology 2 (ComplexPoint Y.over)) :
    letI : (degreeStableMapProperty Y n β).IsClosedUnderMapObj :=
      degreeStableMapProperty_isClosed Y n β
    ∀ {T T' : LocallyDiscrete (Over (Spec (.of ℂ)))ᵒᵖ} (f : T ⟶ T')
      (F : ((degreeStableMapProperty Y n β).fullsubcategory.comp catULift).obj T),
    ((degreeForgetfulMorphism Y n β).naturality f).hom.toNatTrans.app F =
      (ObjectProperty.isoMk _ (Core.isoMk
        (MarkedCurveFamily.ofPointedPullbackIso f.as.unop.left
          F.obj.of.obj.curve))).hom := by
  letI : (degreeStableMapProperty Y n β).IsClosedUnderMapObj :=
    degreeStableMapProperty_isClosed Y n β
  intro T T' f F
  exact forgetfulMorphismOn_naturality_hom_app (degreeStableMapProperty Y n β) f F

theorem degreeForgetfulMorphism_app_map_left_hom
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : IntegralSingularHomology 2 (ComplexPoint Y.over)) :
    letI : (degreeStableMapProperty Y n β).IsClosedUnderMapObj :=
      degreeStableMapProperty_isClosed Y n β
    ∀ (T : LocallyDiscrete (Over (Spec (.of ℂ)))ᵒᵖ)
      {x y : ((degreeStableMapProperty Y n β).fullsubcategory.comp catULift).obj T}
      (φ : x ⟶ y),
    ((((degreeForgetfulMorphism Y n β).app T).toFunctor.map φ).hom.iso.hom).1.left.hom =
      yoneda.map (φ.down.hom.iso.hom.hom.curve.hom) := by
  letI : (degreeStableMapProperty Y n β).IsClosedUnderMapObj :=
    degreeStableMapProperty_isClosed Y n β
  intro T x y φ
  exact forgetfulMorphismOn_app_map_left_hom (degreeStableMapProperty Y n β) T φ

theorem restrictStrongTrans_naturality_hom_app
    {B : Type u} [Bicategory.{v, u} B]
    {F G : B ⥤ᵖ Cat.{u', v'}}
    {P : F.ObjectProperty} [P.IsClosedUnderMapObj]
    {Q : G.ObjectProperty} [Q.IsClosedUnderMapObj]
    (α : F ⟶ G)
    (hPQ : ∀ {X : B} {M : F.obj X}, P.prop X M → Q.prop X ((α.app X).toFunctor.obj M))
    {X Y : B} (f : X ⟶ Y) (M : P.fullsubcategory.obj X) :
    ((Pseudofunctor.ObjectProperty.restrictStrongTrans P Q α hPQ).naturality f).hom.toNatTrans.app M =
      (CategoryTheory.ObjectProperty.isoMk (Q.prop Y)
        ((CategoryTheory.Cat.Hom.toNatIso (α.naturality f)).app M.obj)).hom := by
  rfl

theorem markedMapPostcompSlice_naturality_app
    {Y Y' : Scheme.{0}} (sY : Y ⟶ Spec (.of ℂ)) (sY' : Y' ⟶ Spec (.of ℂ))
    (e : Y ≅ Y') (he : e.hom ≫ sY' = sY) (n : ℕ)
    {A B : LocallyDiscrete (Over (Spec (.of ℂ)))ᵒᵖ} (f : A ⟶ B)
    (η : (markedMapSlicePseudofunctor sY n).obj A) :
    (CategoryTheory.Cat.Hom.toNatIso
      ((markedMapPostcompSlice sY sY' e he n).naturality f)).app η =
      markedMapPostcompNatObj sY sY' e he n f η := by
  rfl

theorem markedMapPostcompDegreeSlice_naturality_hom_app
    (Y Y' : SmoothProjectiveComplexVariety) (e : Y.scheme ≅ Y'.scheme)
    (he : e.hom ≫ Y'.structureMap = Y.structureMap) (n : ℕ)
    (β : IntegralSingularHomology 2 (ComplexPoint Y.over))
    (β' : IntegralSingularHomology 2 (ComplexPoint Y'.over))
    (hβ' : β' = IntegralKronecker.integralHomologyMap 2
      (complexAnalytification.map (Over.homMk e.hom he : Y.over ⟶ Y'.over)) β)
    {T T' : LocallyDiscrete (Over (Spec (.of ℂ)))ᵒᵖ} (f : T ⟶ T') :
    letI : (degreeStableMapProperty Y n β).IsClosedUnderMapObj :=
      degreeStableMapProperty_isClosed Y n β
    letI : (degreeStableMapProperty Y' n β').IsClosedUnderMapObj :=
      degreeStableMapProperty_isClosed Y' n β'
    ∀ (X : (degreeStableMapProperty Y n β).fullsubcategory.obj T),
    ((markedMapPostcompDegreeSlice Y Y' e he n β β' hβ').naturality f).hom.toNatTrans.app X =
      (CategoryTheory.ObjectProperty.isoMk ((degreeStableMapProperty Y' n β').prop T')
        ((CategoryTheory.Cat.Hom.toNatIso
          ((markedMapPostcompSlice Y.structureMap Y'.structureMap e he n).naturality f)).app
            X.obj)).hom := by
  letI : (degreeStableMapProperty Y n β).IsClosedUnderMapObj :=
    degreeStableMapProperty_isClosed Y n β
  letI : (degreeStableMapProperty Y' n β').IsClosedUnderMapObj :=
    degreeStableMapProperty_isClosed Y' n β'
  intro X
  rfl

private theorem degreeForgetfulMorphism_naturality_postcomp_hom_app
    (Y Y' : SmoothProjectiveComplexVariety) (e : Y.scheme ≅ Y'.scheme)
    (he : e.hom ≫ Y'.structureMap = Y.structureMap) (n : ℕ)
    (β : IntegralSingularHomology 2 (ComplexPoint Y.over))
    (β' : IntegralSingularHomology 2 (ComplexPoint Y'.over))
    (hβback : β = IntegralKronecker.integralHomologyMap 2
      (complexAnalytification.map
        (Over.homMk e.symm.hom (schemeIso_inv_comp_structureMap e he) :
          Y'.over ⟶ Y.over)) β') :
    letI : (degreeStableMapProperty Y n β).IsClosedUnderMapObj :=
      degreeStableMapProperty_isClosed Y n β
    letI : (degreeStableMapProperty Y' n β').IsClosedUnderMapObj :=
      degreeStableMapProperty_isClosed Y' n β'
    ∀ {T T' : LocallyDiscrete (Over (Spec (.of ℂ)))ᵒᵖ} (f : T ⟶ T')
      (X : ((degreeStableMapProperty Y' n β').fullsubcategory.comp catULift).obj T),
      ((degreeForgetfulMorphism Y' n β').naturality f).hom.toNatTrans.app X =
        ((degreeForgetfulMorphism Y n β).naturality f).hom.toNatTrans.app
          (((liftStrongTrans.{1}
            (markedMapPostcompDegreeSlice Y' Y e.symm
              (schemeIso_inv_comp_structureMap e he) n β' β hβback)).app T).toFunctor.obj X) := by
  letI : (degreeStableMapProperty Y n β).IsClosedUnderMapObj :=
    degreeStableMapProperty_isClosed Y n β
  letI : (degreeStableMapProperty Y' n β').IsClosedUnderMapObj :=
    degreeStableMapProperty_isClosed Y' n β'
  intro T T' f X
  rw [degreeForgetfulMorphism_naturality_hom_app Y' n β']
  rw [degreeForgetfulMorphism_naturality_hom_app Y n β]
  rfl

public section

set_option backward.isDefEq.respectTransparency false in
/-- The forgetful strong transformation after inverse target postcomposition is isomorphic to
the forgetful strong transformation on the postcomposed target. -/
noncomputable def stableMapPostcompSlice_forgetful_iso
    (Y Y' : SmoothProjectiveComplexVariety) (e : Y.scheme ≅ Y'.scheme)
    (he : e.hom ≫ Y'.structureMap = Y.structureMap) (n : ℕ)
    (β : IntegralSingularHomology 2 (ComplexPoint Y.over))
    (β' : IntegralSingularHomology 2 (ComplexPoint Y'.over))
    (hβback : β = IntegralKronecker.integralHomologyMap 2
      (complexAnalytification.map
        (Over.homMk e.symm.hom (schemeIso_inv_comp_structureMap e he) :
          Y'.over ⟶ Y.over)) β') :
    liftStrongTrans.{1}
        (markedMapPostcompDegreeSlice Y' Y e.symm
          (schemeIso_inv_comp_structureMap e he) n β' β hβback) ≫
      degreeForgetfulMorphism Y n β ≅
      degreeForgetfulMorphism Y' n β' := by
  letI : (degreeStableMapProperty Y n β).IsClosedUnderMapObj :=
    degreeStableMapProperty_isClosed Y n β
  letI : (degreeStableMapProperty Y' n β').IsClosedUnderMapObj :=
    degreeStableMapProperty_isClosed Y' n β'
  refine Pseudofunctor.StrongTrans.isoMk
    (fun T => forgetful_postcomp_app_iso Y Y' e he n β β' hβback T) ?_
  intro T T' f
  apply CategoryTheory.Cat.Hom₂.ext
  ext X
  have h1 :
      ((degreeForgetfulMorphism Y n β).app T').toFunctor.map
        (((liftStrongTrans.{1}
          (markedMapPostcompDegreeSlice Y' Y e.symm
            (schemeIso_inv_comp_structureMap e he) n β' β hβback)).naturality f).hom.toNatTrans.app X) =
        𝟙 _ := by
    apply ObjectProperty.hom_ext
    apply Core.hom_ext
    apply MarkedCurveFamily.hom_ext
    rw [degreeForgetfulMorphism_app_map_left_hom Y n β T']
    have hdown := liftStrongTrans_naturality_hom_down
      (markedMapPostcompDegreeSlice Y' Y e.symm
        (schemeIso_inv_comp_structureMap e he) n β' β hβback) f X
    rw [hdown]
    rw [markedMapPostcompDegreeSlice_naturality_hom_app Y' Y e.symm
      (schemeIso_inv_comp_structureMap e he) n β' β hβback f X]
    simp only [CategoryTheory.ObjectProperty.isoMk_hom,
      CategoryTheory.ObjectProperty.homMk_hom]
    rw [markedMapPostcompSlice_naturality_app Y'.structureMap Y.structureMap
      e.symm (schemeIso_inv_comp_structureMap e he) n f X.obj]
    rw [eq_of_heq (markedMapPostcompNatObj_hom_curve_heq Y'.structureMap Y.structureMap
      e.symm (schemeIso_inv_comp_structureMap e he) n f X.obj)]
    simp only [CategoryTheory.Functor.map_id]
    rw [ObjectProperty.FullSubcategory.id_hom, coreCategory_id_iso]
    rfl
  simp only [CategoryTheory.Cat.Hom₂.comp_app, CategoryTheory.Cat.whiskerLeft_app,
    CategoryTheory.Cat.whiskerRight_app, forgetful_postcomp_app_iso_hom_app,
    CategoryTheory.Cat.Hom.comp_obj, CategoryTheory.Cat.Hom.comp_toFunctor,
    Functor.comp_obj, CategoryTheory.Functor.map_id, Category.comp_id, Category.id_comp]
  rw [Pseudofunctor.StrongTrans.comp_naturality_hom_app]
  rw [h1, Category.id_comp]
  exact degreeForgetfulMorphism_naturality_postcomp_hom_app
    Y Y' e he n β β' hβback f X


end

end HodgeAtoms

end
