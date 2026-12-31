module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.pure_relative_dimension
public import HodgeAtoms.Nodes.«def».stack_layer.proper_stack_hom
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.first_mark_dm_comparison_from_fiber_data
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.forgetting_universal_curve.relabeling_data_public.IsCoherentSliceComparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.homological_degree_component
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.homological_degree_component.component_is_stack
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.Hom
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_public.ofSlice
public import HodgeAtoms.Nodes.«def».stack_layer.users.flat_pullback.native_flat_morphism_public.IsFlatMorphismDMStacks
public import TauCeti.CategoryTheory.Sites.Descent.TwoFiberProduct

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Bicategory
open TauCeti TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.def.stack_layer.slice_extension
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

/-- The extension of the first-mark map from the complex slice to the Deligne–Mumford
realizations, with the morphism properties of the universal curve. This is the specialization
over ℂ to genus-zero stable maps; the transfer over an arbitrary base scheme is decomposed in
`firstMarkDMComparisonFromFiberData` into the general `coherentSliceComparison_of_total` and
`testProductOfSlice` steps. -/
@[blueprint "first_mark_dm_comparison"]
theorem firstMarkDMComparison
    (Y : SmoothProjectiveComplexVariety)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (n : ℕ) :
    letI := degreeStableMapProperty_isClosed Y n β
    letI := degreeStableMapProperty_isClosed Y (n - 1) β
    let B := Over (Spec (.of ℂ))
    let Mn := (degreeStableMapProperty Y n β).fullsubcategory
    let Mn1 := (degreeStableMapProperty Y (n - 1) β).fullsubcategory
    let MnLift := Mn.comp catULift.{1}
    let hFG := HilbertGraph.homologicalDegreeComponent_isGroupoid.{0} Y n β
    let hHG := HilbertGraph.homologicalDegreeComponent_isGroupoid.{0} Y (n - 1) β
    let hFS := HilbertGraph.homologicalDegreeComponent_isStack.{0} Y n β
    let hHS := HilbertGraph.homologicalDegreeComponent_isStack.{0} Y (n - 1) β
    let DMn := StackOver.ofSlice Mn hFG hFS
    let DMn1 := StackOver.ofSlice Mn1 hHG hHS
    let Un1 := (universalCurveEvaluationsAndForgetting Y (n - 1) β).1
    ∀ (qSlice : Mn ⟶ Mn1)
        (curveMap : MnLift ⟶ Un1.1)
        (θCurve : curveMap ≫ Un1.2 ≅ liftStrongTrans.{1} qSlice),
      (∀ S : B, (curveMap.app ⟨op S⟩).toFunctor.IsEquivalence) →
      ∃ (q : StackOver.Hom DMn DMn1),
        ∃ (totalComparison :
          Pseudofunctor.CoGrothendieck.map q.left ⋙
              sliceExtensionTotalComparison Mn1 ≅
            sliceExtensionTotalComparison Mn ⋙
              Pseudofunctor.CoGrothendieck.map qSlice),
          (∀ x,
            (Pseudofunctor.CoGrothendieck.forget Mn1).IsHomLift
              (𝟙 ((sliceExtensionTotalComparison Mn).obj x).base)
              (totalComparison.hom.app x)) ∧
          IsCoherentSliceComparison rfl rfl qSlice q.left ∧
          IsProperStack q.left ∧
          IsRepresentableWith (HoldsViaSome @Flat) q.left ∧
          IsFlatMorphismDMStacks q.left ∧
          IsRepresentableWith (HoldsViaSome @LocallyOfFinitePresentation) q.left ∧
          IsPureRelativeDimensionDMStacks q.left 1 := by
  intro B Mn Mn1 MnLift hFG hHG hFS hHS DMn DMn1 Un1 qSlice curveMap θCurve hFiberEquiv
  letI := degreeStableMapProperty_isClosed Y n β
  letI := degreeStableMapProperty_isClosed Y (n - 1) β
  obtain ⟨q, totalComparison, comparisonOverIdentity⟩ :=
    StackOver.ofSlice_map_exists hFG hHG hFS hHS qSlice
  have hProperties := @firstMarkDMComparisonFromFiberData Y β n
    (degreeStableMapProperty_isClosed Y n β)
    (degreeStableMapProperty_isClosed Y (n - 1) β)
    qSlice curveMap θCurve hFiberEquiv q totalComparison comparisonOverIdentity
  exact ⟨q, totalComparison, comparisonOverIdentity, hProperties⟩

end HodgeAtoms.Stack
