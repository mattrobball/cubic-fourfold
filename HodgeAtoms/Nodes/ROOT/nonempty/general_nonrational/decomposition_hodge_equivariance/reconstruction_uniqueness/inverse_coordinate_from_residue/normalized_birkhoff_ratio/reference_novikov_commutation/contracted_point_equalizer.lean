module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.reference_novikov_commutation.contracted_evaluation_ordinary
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator_public.evaluationProductMorphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting_private.helpers_0
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_map_realization_properties
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism.degree_specialization_public.degreeStableMapProperty
public import HodgeAtoms.Nodes.Concepts.stable_map_postcomposition_action_public.degreeEvaluationOver
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.stable_map_virtual_class_target_iso.target_postcomp_eval
public import HodgeAtoms.Nodes.def.stack_layer.stack_over.str
public import HodgeAtoms.Nodes.def.stack_layer.stack_over.of_slice
public import HodgeAtoms.Nodes.def.stack_layer.slice_extension.is_prestack_public.inclFibre
public import HodgeAtoms.Nodes.def.stack_layer.slice_extension.fiber_core_public.g
public import HodgeAtoms.Nodes.def.stack_layer.slice_extension.fiber_core
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.represented_stable_map_homology_classes
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.correlator_evaluation_public.schemePowerProjTop

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry Opposite
open HodgeAtoms.Stack
open HodgeAtoms.Nodes.def.stack_layer.slice_extension
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.«def».proper_numerical_curve_pushforward

namespace HodgeAtoms

/-- A point of the projective cycle-class decomposition of the descendant evaluation cycle
lifts to a stable map whose evaluation in `Y^n` has all insertions equal after composing with
a proper map `f` contracted on the numerical curve class. -/
theorem contracted_evaluation_product_equality
    (Y B : SmoothProjectiveComplexVariety)
    (f : Y.over ⟶ B.over) [IsProper f.left]
    (hbase : f.left ≫ B.structureMap = Y.structureMap)
    (n : ℕ) (d : effectiveNumericalCurveClasses Y.structureMap)
    (hd : properNumericalCurvePushforward f.left hbase d.val = 0)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (hβ : β ∈ representedStableMapHomologyClasses Y.over d)
    (V : Over (Spec (CommRingCat.of ℂ))) (k : V ⟶ schemePower Y.over n)
    (hlift : ∀ x : ComplexPoint V,
      ∃ m : (stableMapDMRealization Y n β).X.toSchPseudofunctor.obj
        ⟨op (Spec (CommRingCat.of ℂ))⟩,
        (stableMapDMRealization Y n β).str m = 𝟙 (Spec (CommRingCat.of ℂ)) ∧
        (((evaluationProductMorphism Y n β).left.app
            ⟨op (Spec (CommRingCat.of ℂ))⟩).toFunctor.obj m).down.as =
          (Point.map k x).left)
    (i j : Fin n) :
    (complexAnalytification.map k ≫ HodgeAtoms.Stack.schemePowerProjTop Y.over n i) ≫
        complexAnalytification.map f =
      (complexAnalytification.map k ≫ HodgeAtoms.Stack.schemePowerProjTop Y.over n j) ≫
        complexAnalytification.map f := by
  classical
  let S0 : Scheme := Spec (CommRingCat.of ℂ)
  let M := stableMapDMRealization Y n β
  let P := schemePower Y.over n
  letI := degreeStableMapProperty_isClosed Y n β
  let F := (degreeStableMapProperty Y n β).fullsubcategory
  let proj : Fin n → (P ⟶ Y.over) := fun r =>
    Over.homMk (WidePullback.π (fun _ : Fin n => Y.over.hom) r)
      (WidePullback.π_arrow (fun _ : Fin n => Y.over.hom) r)
  ext x
  obtain ⟨m, hmstr, hmev⟩ := hlift x
  let y : (totalProj F).Fiber S0 := m
  have hstr : M.str m = SliceExtension.g y := rfl
  have hg : SliceExtension.g y = 𝟙 S0 := hstr.symm.trans hmstr
  let q : F.obj ⟨op (Over.mk (𝟙 S0))⟩ :=
    hg ▸ ((SliceExtension.base_eq y).symm ▸ y.1.fiber)
  have hq : (inclFibre (F := F) S0 (𝟙 S0)).obj q = y :=
    SliceExtension.mk_eta' y hg
  have honfam := evaluationProductMorphism_onFamily Y n β S0 (𝟙 S0) q
  rw [hq] at honfam
  have hL : pt (yoneda.obj P.left)
      (((evaluationProductMorphism Y n β).left.app ⟨op S0⟩).toFunctor.obj y) =
      (Point.map k x).left := hmev
  have htrace : (Point.map k x).left =
      (schemePowerLift Y.over n (fun r =>
        degreeEvaluationOver Y n β (Over.mk (𝟙 S0)) r q)).left :=
    hL.symm.trans honfam
  have hleft : ∀ r : Fin n,
      (Point.map (proj r) (Point.map k x)).left =
        (degreeEvaluationOver Y n β (Over.mk (𝟙 S0)) r q).left := by
    intro r
    change (Point.map k x).left ≫ (proj r).left = _
    rw [htrace]
    exact congrArg Over.Hom.left
      (schemePowerLift_proj Y.over n
        (fun r => degreeEvaluationOver Y n β (Over.mk (𝟙 S0)) r q) r)
  have hpt : ∀ r : Fin n,
      Point.map (proj r) (Point.map k x) =
        degreeEvaluationOver Y n β (Over.mk (𝟙 S0)) r q := by
    intro r
    apply Over.OverMorphism.ext
    exact hleft r
  have hcontracted := contracted_evaluation_eq_ordinary Y B f hbase n d hd β hβ q i j
  change Point.map f (Point.map (proj i) (Point.map k x)) =
    Point.map f (Point.map (proj j) (Point.map k x))
  calc
    Point.map f (Point.map (proj i) (Point.map k x))
        = Point.map f (degreeEvaluationOver Y n β (Over.mk (𝟙 S0)) i q) := by rw [hpt i]
    _ = Point.map f (degreeEvaluationOver Y n β (Over.mk (𝟙 S0)) j q) := hcontracted
    _ = Point.map f (Point.map (proj j) (Point.map k x)) := by rw [hpt j]

end HodgeAtoms
