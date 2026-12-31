module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_universal_curve_public.proj
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator_public.evaluationProductMorphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting_private.helpers_0
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.initial_euler_eigenvalues.cup_at_zero.degree_zero_primary_correlators.big_n_eval_agree.degree_zero_family_map_factors_through_base
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.point_moduli_and_universal_curve_universal_curve.tautological_section
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.stable_map_virtual_class_target_iso.comparison_points
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.stable_map_virtual_class_target_iso.target_postcomp_eval
public import HodgeAtoms.Nodes.Concepts.stable_map_postcomposition_action.api.degreeEvaluationOver_left
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.universal_stable_map_target_absolute_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.universal_stable_map_target_absolute_lift.api
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.vector_quotient_stack_algebraic.slice_inclusion

public noncomputable section
open CategoryTheory Opposite AlgebraicGeometry Limits Bicategory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false

theorem qrrFlowZero_target_point (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (T : Over (Spec (.of ℂ))) (i : Fin n) (x : (tautologicalCurve Y n 0).1.obj ⟨op T⟩) :
    letI := degreeStableMapProperty_isClosed Y n 0
    universalTargetCodomainPoint Y (((universalTargetMorphism Y n 0).app ⟨op T⟩).toFunctor.obj x) =
      (degreeEvaluationOver Y n 0 T i x.fst).left := by
  let := degreeStableMapProperty_isClosed Y n 0
  obtain ⟨y, hy, hm⟩ := degreeZeroFamilyMapFactorsThroughBase Y n T x.fst.obj
    (degreeStableMapProperty_degree x.fst.property)
  rw [degreeEvaluationOver_left]
  dsimp only [universalTargetMorphism, universalTargetMorphismApp, Functor.toCatHom_toFunctor]
  rw [universalTargetCodomainPoint_of_ulift]
  change yoneda.preimage (x.snd.val.section_.hom ≫ x.iso.inv.hom.iso.hom.1.left.hom) ≫
    x.fst.obj.of.obj.map ≫ pullback.fst Y.structureMap T.hom = _
  rw [hm, Category.assoc x.fst.obj.of.obj.curve.toBase,
    reassoc_of% (section_comp_toBase Y n 0 T x),
    reassoc_of% (x.fst.obj.of.obj.curve.marking_comp_toBase i)]
  exact Category.id_comp (pullback.lift y (𝟙 T.left) (by simpa using hy : y ≫ Y.structureMap = 𝟙 T.left ≫ T.hom) ≫ pullback.fst Y.structureMap T.hom)

/-- In degree zero the universal target map factors through evaluation at any marking. -/
theorem qrrFlowZero_target (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (U : StableMapUniversalCurve Y n 0) (i : Fin n) :
    U.f = U.proj ≫ (evaluationProductMorphism Y n 0).left ≫
      schemeStackMap (WidePullback.π (fun _ : Fin n => Y.over.hom) i) := by
  let := degreeStableMapProperty_isClosed Y n 0
  obtain ⟨_, iM, _, iU, a, -, hiM, -, hiU, ha, hπ, -, ht⟩ := U.isLift
  obtain ⟨X', hx, he⟩ := strongTrans_of_eqRec_iso_aux_public hπ
  obtain ⟨α, -⟩ := strongTrans_of_heq_iso_public
    (M := (stableMapDMRealization Y n 0).X.toSchPseudofunctor)
    (U₀ := (tautologicalCurve Y n 0).1) hx he
  let E : StackInGroupoids.Hom (stableMapDMRealization Y n 0).X (schemeStack Y.scheme) := (evaluationProductMorphism Y n 0).left ≫
    schemeStackMap (WidePullback.π (fun _ : Fin n => Y.over.hom) i)
  apply strongTrans_eq_of_pt (C := Scheme.{0}) (P := yoneda.obj Y.scheme)
  intro T u
  let := ha T
  let A := (a.app ⟨op T⟩).toFunctor
  obtain ⟨k, x, ⟨ix⟩⟩ := exists_sliceLift_of_isSliceInclusion hiU (A.objPreimage u)
  let t := LocallyDiscrete.mk (op (Over.mk k))
  let d := (ULiftHom.down (C := U.curve.toSchPseudofunctor.obj ⟨op T⟩)).mapIso
    (A.mapIso ix ≪≫ A.objObjPreimageIso u)
  let G : StackInGroupoids.Hom U.curve (schemeStack Y.scheme) := U.proj ≫ (evaluationProductMorphism Y n 0).left ≫
    schemeStackMap (WidePullback.π (fun _ : Fin n => Y.over.hom) i)
  change ((U.f.app ⟨op T⟩).toFunctor.obj u).down.as =
    ((G.app ⟨op T⟩).toFunctor.obj u).down.as
  refine (schemeStack_point_eq_of_iso U.f d).symm.trans
    ((onComparison_point_eq Y n 0 U.p U.q iU a U.f ht t x).trans
      ((qrrFlowZero_target_point Y n (Over.mk k) i x).trans
        (Eq.trans ?_ (schemeStack_point_eq_of_iso G d))))
  let e := (ULiftHom.down (C := (stableMapDMRealization Y n 0).X.toSchPseudofunctor.obj
    ⟨op T⟩)).mapIso ((Cat.Hom.toNatIso (α t)).app x)
  refine Eq.trans ?_ (schemeStack_point_eq_of_iso E e).symm
  change _ = ((E.app ⟨op T⟩).toFunctor.obj ((iM.app ⟨op (Over.mk k)⟩).toFunctor.obj x.fst)).down.as
  obtain ⟨hi, -⟩ := hiM
  rw [hi]
  symm
  refine (congrArg (fun f => f ≫ WidePullback.π (fun _ : Fin n => Y.over.hom) i)
    (evaluationProductMorphism_onFamily Y n 0 T k x.fst)).trans ?_
  exact congrArg Over.Hom.left (schemePowerLift_proj Y.over n
    (fun j => degreeEvaluationOver Y n 0 (Over.mk k) j x.fst) i)
end HodgeAtoms.Stack
