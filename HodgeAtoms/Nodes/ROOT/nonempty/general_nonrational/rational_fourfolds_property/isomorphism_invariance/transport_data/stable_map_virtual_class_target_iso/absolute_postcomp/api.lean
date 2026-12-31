module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.universal_stable_map_target_absolute_lift
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.stable_map_virtual_class_target_iso.target_postcomp_morphism
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.stable_map_virtual_class_target_iso.unpack_both.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.universal_stable_map_target_absolute_lift.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.universal_stable_map_target_absolute_lift.extra.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square.cartesian_slice_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.stable_map_virtual_class_target_iso.absolute_cartesian.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.stable_map_virtual_class_target_iso.target_postcomp_equiv.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.stable_map_virtual_class_target_iso.tautological_postcomp.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.stable_map_virtual_class_target_iso.comparison_points
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.stable_map_virtual_class_target_iso.comparison_equiv
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.stable_map_virtual_class_target_iso.lift_projections
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.extension_along_inclusion
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map.api.strong_transformation.api

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Bicategory
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Pseudofunctor.StrongTrans
open AlgebraicTopology.Singular

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
/-- Transport the universal lift across compatible equivalences of slice and
absolute curves, keeping the given absolute map on the prestable curve. -/
theorem universalLift_of_curve_equivalences
    (Y Y' : SmoothProjectiveComplexVariety) (e : Y.scheme ⟶ Y'.scheme) (n : ℕ)
    (β : IntegralSingularHomology 2 (ComplexPoint Y.over))
    (β' : IntegralSingularHomology 2 (ComplexPoint Y'.over))
    [(degreeStableMapProperty Y n β).IsClosedUnderMapObj]
    [(degreeStableMapProperty Y' n β').IsClosedUnderMapObj]
    {B C : StackInGroupoids.{0}}
    (p : StackInGroupoids.Hom (stableMapDMRealization Y n β).X B)
    (p' : StackInGroupoids.Hom (stableMapDMRealization Y' n β').X B)
    (q : StackInGroupoids.Hom C B)
    (h : StackInGroupoids.Hom C (schemeStack (Spec (.of ℂ))))
    (F : StackInGroupoids.Hom (twoFibreProductStack p q) (schemeStack Y.scheme))
    (hF : IsUniversalStableMapTargetAbsoluteLift Y n β p q h F)
    (l : (degreeStableMapProperty Y' n β').fullsubcategory ⟶
      (degreeStableMapProperty Y n β).fullsubcategory)
    (hg : ∀ T, ((sliceExtensionMap l).app T).toFunctor.IsEquivalence)
    (c : StackInGroupoids.Hom (twoFibreProductStack p' q) (twoFibreProductStack p q))
    (hc : ∀ T, (c.app T).toFunctor.IsEquivalence)
    (cf : c ≫ TauCeti.Stack.twoFiberProduct.fst.{1,0} p q ≅
      TauCeti.Stack.twoFiberProduct.fst.{1,0} p' q ≫ sliceExtensionMap l)
    (cs : c ≫ TauCeti.Stack.twoFiberProduct.snd.{1,0} p q ≅ TauCeti.Stack.twoFiberProduct.snd.{1,0} p' q)
    (m : (tautologicalCurve Y' n β').1 ⟶ (tautologicalCurve Y n β).1)
    (hm : ∀ T, (m.app T).toFunctor.IsEquivalence)
    (mf : m ≫ (tautologicalCurve Y n β).2 ≅
      (tautologicalCurve Y' n β').2 ≫ liftStrongTrans.{1} l)
    (ms : let S := Spec (.of ℂ)
          let r := liftStrongTrans.{1} ((universalPrestableCurve.{0} n).projectionOver S) ≫
            markedCurveStackLiftToFamilies n S
          m ≫ TauCeti.Stack.twoFiberProduct.snd.{0,1} (degreeForgetfulMorphism Y n β) r ≅
            TauCeti.Stack.twoFiberProduct.snd.{0,1} (degreeForgetfulMorphism Y' n β') r)
    (hv : ∀ T (x : (tautologicalCurve Y' n β').1.obj T),
        ∃ v : T.as.unop.left ⟶ Y.scheme,
          ((universalTargetMorphism Y n β).app T).toFunctor.obj
            ((m.app T).toFunctor.obj x) = ULift.up (Discrete.mk v) ∧
          ((universalTargetMorphism Y' n β').app T).toFunctor.obj x =
            ULift.up (Discrete.mk (v ≫ e))) :
    IsUniversalStableMapTargetAbsoluteLift Y' n β' p' q h (c.vcomp (F.vcomp (schemeStackMap e))) := by
  obtain ⟨hC, j, k, i, a, hh, hj, hk, hi, ha, hf, hs, hvF⟩ :=
    universalLift_both_projections Y n β p q h F hF
  obtain ⟨j', hj'⟩ := exists_isSliceInclusion (degreeStableMapProperty Y' n β').fullsubcategory
  obtain ⟨i', hi'⟩ := exists_isSliceInclusion (tautologicalCurve Y' n β').1
  obtain ⟨a', ha', ⟨d⟩⟩ := transport_absolute_comparison
    (U := twoFibreProductStack p q) (U' := twoFibreProductStack p' q) m hm c hc hi hi' a ha
  refine IsUniversalStableMapTargetAbsoluteLift.ofComponents Y' n β' p' q h
    (c.vcomp (F.vcomp (schemeStackMap e))) hC j' k i' a' hh hj' hk hi' ha' ?_ ?_ ?_
  · exact universalLift_fst Y Y' n β β' p p' q l hg c cf m mf j j' hj hj' i a i' a' d hf
  · exact universalLift_snd Y Y' n β β' p p' q c cs m ms hC k i a i' a' d hs
  · exact onComparison_postcomp Y Y' e n β β' p p' q i a i' a' hi' ha' F hvF c m d hv

set_option backward.isDefEq.respectTransparency false in
/-- Changing the target by an isomorphism transports the absolute universal
map via an equivalence over the original prestable curve. -/
theorem universalLift_targetIso
    (Y Y' : SmoothProjectiveComplexVariety) (e : Y.scheme ≅ Y'.scheme)
    (he : e.hom ≫ Y'.structureMap = Y.structureMap) (n : ℕ)
    (β : IntegralSingularHomology 2 (ComplexPoint Y.over))
    (β' : IntegralSingularHomology 2 (ComplexPoint Y'.over))
    (hβ : β' = IntegralKronecker.integralHomologyMap 2
      (complexAnalytification.map (Over.homMk e.hom he : Y.over ⟶ Y'.over)) β)
    (hβback : β = IntegralKronecker.integralHomologyMap 2
      (complexAnalytification.map
        (Over.homMk e.symm.hom (schemeIso_inv_comp_structureMap e he) :
          Y'.over ⟶ Y.over)) β')
    {B C : StackInGroupoids.{0}}
    (p : StackInGroupoids.Hom (stableMapDMRealization Y n β).X B)
    (q : StackInGroupoids.Hom C B)
    (h : StackInGroupoids.Hom C (schemeStack (Spec (.of ℂ))))
    (F : StackInGroupoids.Hom (twoFibreProductStack p q) (schemeStack Y.scheme))
    (hF : IsUniversalStableMapTargetAbsoluteLift Y n β p q h F) :
    letI := degreeStableMapProperty_isClosed Y n β
    letI := degreeStableMapProperty_isClosed Y' n β'
    let l := markedMapPostcompDegreeSlice Y' Y e.symm
      (schemeIso_inv_comp_structureMap e he) n β' β hβback
    let g : StackInGroupoids.Hom (stableMapDMRealization Y' n β').X
      (stableMapDMRealization Y n β).X := sliceExtensionMap l
    let π := TauCeti.Stack.twoFiberProduct.fst.{1,0} p q
    let π' := TauCeti.Stack.twoFiberProduct.fst.{1,0} (g.vcomp p) q
    let ρ := TauCeti.Stack.twoFiberProduct.snd.{1,0} p q
    let ρ' := TauCeti.Stack.twoFiberProduct.snd.{1,0} (g.vcomp p) q
    ∃ (c : TauCeti.Stack.twoFiberProduct.{0+1,0} (g.vcomp p) q ⟶
        TauCeti.Stack.twoFiberProduct.{0+1,0} p q)
      (sq : TwoCartesianSquareAt π g c π'),
      (∀ T, (c.app T).toFunctor.IsEquivalence) ∧ c ≫ ρ = ρ' ∧
      HEq ((Pseudofunctor.StrongTrans.associator π' g p).symm ≪≫ whiskerRightIso (B := SchPseudofunctor.{0}) (cartesianSquareCell sq).symm p ≪≫
        Pseudofunctor.StrongTrans.associator c π p ≪≫ whiskerLeftIso (B := SchPseudofunctor.{0}) c (twoFibreProductComm.{0,1} p q) ≪≫
        (Pseudofunctor.StrongTrans.associator c ρ q).symm) (twoFibreProductComm.{0,1} (g.vcomp p) q) ∧
      IsUniversalStableMapTargetAbsoluteLift Y' n β' (g.vcomp p) q h
        (c.vcomp (F.vcomp (schemeStackMap e.hom))) := by
  letI := degreeStableMapProperty_isClosed Y n β
  letI := degreeStableMapProperty_isClosed Y' n β'
  intro l g π π' ρ ρ'
  have hg : ∀ T, (g.app T).toFunctor.IsEquivalence := by
    have u := StackOver.ofSliceMap_isFiberwiseEquiv
      (HilbertGraph.homologicalDegreeComponent_isGroupoid.{0} Y' n β')
      (HilbertGraph.homologicalDegreeComponent_isGroupoid.{0} Y n β)
      (HilbertGraph.homologicalDegreeComponent_isStack.{0} Y' n β')
      (HilbertGraph.homologicalDegreeComponent_isStack.{0} Y n β)
      l (markedMapPostcompDegreeSlice_app_isEquivalence Y' Y e.symm
        (schemeIso_inv_comp_structureMap e he) n β' β hβback hβ)
    have v := (StackInGroupoids.Hom.isFiberwiseEquiv_iff _).mp u
    rw [StackOver.ofSliceMap_left] at v
    exact fun T => v T.as.unop
  obtain ⟨c, sq, hc, hr, heq⟩ := absoluteCurve_equiv_cartesian p q g hg
  refine ⟨c, sq, hc, hr, heq, ?_⟩
  obtain ⟨m, hm, ⟨mf⟩, ⟨ms⟩, hv⟩ := tautologicalCurvePostcompEquiv Y Y' e he n β β' hβ hβback
  exact universalLift_of_curve_equivalences Y Y' e.hom n β β' p (g.vcomp p) q h F hF
    l hg c hc (cartesianSquareCell sq) (eqToIso hr) m hm mf ms hv

end HodgeAtoms.Stack
