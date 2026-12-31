module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.universal_target_morphism_public.universalTargetMorphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.stable_map_virtual_class_target_iso.target_postcomp_morphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.stable_map_virtual_class_target_iso.left_equiv.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.stable_map_virtual_class_target_iso.target_postcomp_equiv.api
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.stable_map_virtual_class_target_iso.target_postcomp_forgetful.strong_iso.api
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.stable_map_virtual_class_target_iso.target_postcomp_forgetful.api
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.stable_map_virtual_class_target_iso.target_postcomp_morphism
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.stable_map_virtual_class_target_iso.postcomp_fullsubcategory
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.stable_map_virtual_class_target_iso.postcomp_slice_coherence
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.stable_map_virtual_class_target_iso.postcomp_slice_basic
import HodgeAtoms.Nodes.«def».stack_layer.cat_universe_lift_strong_trans.liftStrongTrans_api
import HodgeAtoms.Nodes.«def».stack_layer.cat_universe_lift.catULift_map_api

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open AlgebraicTopology AlgebraicTopology.Singular
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms

open Stack

set_option backward.isDefEq.respectTransparency false in
/-- Inverse target postcomposition lifts to the tautological curve, preserving the
extra point and carrying its universal value back along the target isomorphism. -/
theorem tautologicalCurvePostcompEquiv
    (Y Y' : SmoothProjectiveComplexVariety) (e : Y.scheme ≅ Y'.scheme)
    (he : e.hom ≫ Y'.structureMap = Y.structureMap) (n : ℕ)
    (β : IntegralSingularHomology 2 (ComplexPoint Y.over))
    (β' : IntegralSingularHomology 2 (ComplexPoint Y'.over))
    (hβ : β' = IntegralKronecker.integralHomologyMap 2
      (complexAnalytification.map (Over.homMk e.hom he : Y.over ⟶ Y'.over)) β)
    (hβback : β = IntegralKronecker.integralHomologyMap 2
      (complexAnalytification.map
        (Over.homMk e.symm.hom (schemeIso_inv_comp_structureMap e he) :
          Y'.over ⟶ Y.over)) β') :
    letI := degreeStableMapProperty_isClosed Y n β
    letI := degreeStableMapProperty_isClosed Y' n β'
    let g := markedMapPostcompDegreeSlice Y' Y e.symm
      (schemeIso_inv_comp_structureMap e he) n β' β hβback
    let S := Spec (.of ℂ)
    let q := liftStrongTrans.{1} ((universalPrestableCurve.{0} n).projectionOver S) ≫
      markedCurveStackLiftToFamilies n S
    ∃ m : (tautologicalCurve Y' n β').1 ⟶ (tautologicalCurve Y n β).1,
      (∀ T, (m.app T).toFunctor.IsEquivalence) ∧
      Nonempty (m ≫ (tautologicalCurve Y n β).2 ≅
        (tautologicalCurve Y' n β').2 ≫ liftStrongTrans.{1} g) ∧
      Nonempty (m ≫ TauCeti.Stack.twoFiberProduct.snd.{0,1}
        (degreeForgetfulMorphism Y n β) q ≅ TauCeti.Stack.twoFiberProduct.snd.{0,1}
        (degreeForgetfulMorphism Y' n β') q) ∧
      ∀ T (x : (tautologicalCurve Y' n β').1.obj T),
        ∃ v : T.as.unop.left ⟶ Y.scheme,
          ((universalTargetMorphism Y n β).app T).toFunctor.obj
            ((m.app T).toFunctor.obj x) = ULift.up (Discrete.mk v) ∧
          ((universalTargetMorphism Y' n β').app T).toFunctor.obj x =
            ULift.up (Discrete.mk (v ≫ e.hom)) := by
  have := degreeStableMapProperty_isClosed Y n β
  have := degreeStableMapProperty_isClosed Y' n β'
  intro g S q
  have hg : ∀ T, ((liftStrongTrans.{1} g).app T).toFunctor.IsEquivalence := by
    intro T
    have : (g.app T).toFunctor.IsEquivalence :=
      markedMapPostcompDegreeSlice_app_isEquivalence Y' Y e.symm
        (schemeIso_inv_comp_structureMap e he) n β' β hβback hβ T.as.unop
    rw [liftStrongTrans_app, catULift_map_toFunctor]
    change ((ULiftHom.equiv.{0,1,1} (C :=
      (degreeStableMapProperty Y' n β').fullsubcategory.obj T)).inverse ⋙
      (g.app T).toFunctor ⋙
      (ULiftHom.equiv.{0,1,1} (C := (degreeStableMapProperty Y n β).fullsubcategory.obj T)).functor).IsEquivalence
    infer_instance
  let a := stableMapPostcompSlice_forgetful_iso Y Y' e he n β β' hβback
  obtain ⟨m, hm, hfst, hsnd, hobj⟩ :=
    twoFiberProduct_leftMap_equiv.{0,1} q (liftStrongTrans.{1} g) a hg
  refine Exists.intro m ?_
  refine And.intro hm ?_
  refine And.intro hfst ?_
  refine And.intro hsnd ?_
  intro T x
  rw [hobj T x]
  let σ := yoneda.preimage (x.snd.val.section_.hom ≫ x.iso.inv.hom.iso.hom.1.left.hom)
  let f := x.fst.obj.of.obj.map
  let θ := markedMapPostcompTarget Y'.structureMap Y.structureMap e.symm
    (schemeIso_inv_comp_structureMap e he) T.as.unop
  have hi : x.iso.inv ≫
      ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp a T)).app x.fst).inv =
      x.iso.inv := by
    have h : ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp a T)).app x.fst).inv =
        (a.inv.as.app T).toNatTrans.app x.fst :=
      congrArg (fun u => u.toNatTrans.app x.fst) (Pseudofunctor.StrongTrans.isoApp_inv a T)
    exact (congrArg (x.iso.inv ≫ ·) h).trans (Category.comp_id x.iso.inv)
  refine ⟨σ ≫ (f ≫ θ) ≫ pullback.fst Y.structureMap T.as.unop.hom, ?_, ?_⟩
  · apply congrArg (fun v : T.as.unop.left ⟶ Y.scheme => ULift.up (Discrete.mk v))
    change yoneda.preimage (x.snd.val.section_.hom ≫
    (x.iso.inv ≫ ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp a T)).app
      x.fst).inv).hom.iso.hom.1.left.hom) ≫
      (f ≫ θ) ≫ pullback.fst Y.structureMap T.as.unop.hom =
      σ ≫ (f ≫ θ) ≫ pullback.fst Y.structureMap T.as.unop.hom
    rw [hi]
  · apply congrArg (fun v : T.as.unop.left ⟶ Y'.scheme => ULift.up (Discrete.mk v))
    change σ ≫ f ≫ pullback.fst Y'.structureMap T.as.unop.hom =
      (σ ≫ (f ≫ θ) ≫ pullback.fst Y.structureMap T.as.unop.hom) ≫ e.hom
    have cancel : e.symm.hom ≫ e.hom = 𝟙 Y'.scheme := e.inv_hom_id
    unfold θ
    rw [Category.assoc f, markedMapPostcompTarget_fst, Category.assoc σ,
      Category.assoc f, Category.assoc, cancel, Category.comp_id]

end HodgeAtoms
