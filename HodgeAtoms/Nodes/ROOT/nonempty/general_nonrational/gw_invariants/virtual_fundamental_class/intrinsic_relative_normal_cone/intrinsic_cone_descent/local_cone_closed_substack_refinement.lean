module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.NormalCone.NormalSheaf
public import TauCeti.AlgebraicGeometry.RelativeSpec.SymmetricAlgebra.Group

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.local_cone_closed_substack_data
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_comparison_cocycle_public.RelativeConeComparisonCocycle
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_comparison_witness_public.RelativeConeCanonicalComparisonWitnessData
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_comparison_cocycle_public.RelativeConeComparisonCocycle.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cone_refinement_data_pasting
public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Bicategory MonoidalCategory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.normal_cone_from_graded_ideal
open HodgeAtoms.Cones

namespace HodgeAtoms.Stack

@[blueprint "HodgeAtoms.Stack.localConeClosedSubstackRefinement"]
theorem localConeClosedSubstackRefinement
    {Base : Scheme.{0}} {X : StackInGroupoids.{0}}
    {S : StackOver Base} {p : StackInGroupoids.Hom X S.X}
    {pX : StackInGroupoids.Hom X (schemeStack Base)}
    (hS : IsAlgebraicStack S.X) (atlas : SmoothAtlas S.X.toSchPseudofunctor)
    (model : CotangentNormalSheafCharts p pX)
    (localData : RelativeConeLocalInclusions model)
    (comparison : ∀ {W : Scheme.{0}}
      {w : StackInGroupoids.Hom (schemeStack W) X}
      (b₀ b₁ : RelativeConeChartLift (p := p) w),
      coneQuotientOn localData.chartQ b₀ ⟶ coneQuotientOn localData.chartQ b₁)
    (canonicalComparison : ∀ {W : Scheme.{0}}
      {w : StackInGroupoids.Hom (schemeStack W) X}
      (b₀ b₁ : RelativeConeChartLift (p := p) w),
      RelativeConeCanonicalComparisonWitnessData b₀ b₁
        (coneQuotientOn localData.chartQ b₀) (coneQuotientOn localData.chartQ b₁)
        (localData.chartQ b₀.chart) (localData.chartQ b₁.chart)
        (comparison b₀ b₁) S hS atlas)
    (comparisonCocycle : RelativeConeComparisonCocycle S hS atlas localData.chartQ comparison) :
    ∀ {W W' : Scheme.{0}}
      {w : StackInGroupoids.Hom (schemeStack W) X}
      (r : W' ⟶ W) (hr : Etale r) (b₀ b₁ : RelativeConeChartLift (p := p) w),
      let k₀ := coneQuotientRestriction localData.chartQ b₀ r hr
      let k₁ := coneQuotientRestriction localData.chartQ b₁ r hr
      let b₀' := restrictConeChartLift b₀ r hr
      let b₁' := restrictConeChartLift b₁ r hr
      Nonempty (k₀ ≫ (Over.map r).op.toPseudofunctor.whiskerLeft (comparison b₀ b₁) ≅
        comparison b₀' b₁' ≫ k₁) ∧
      coneRefinementData model.projection localData.Q (fun c => (localData.j c).φ) b₀ r hr ∧
      coneRefinementData model.projection localData.Q (fun c => (localData.j c).φ) b₁ r hr := by
  intro W W' w r hr b₀ b₁
  rcases RelativeConeComparisonCocycle.restriction S hS atlas localData.chartQ comparison
      comparisonCocycle with ⟨restrict⟩
  refine ⟨⟨restrict r hr b₀ b₁⟩, ?_, ?_⟩
  · exact coneRefinementData_of_pasting model.projection localData.Q
      (fun c => (localData.j c).φ) b₀ r hr
  · exact coneRefinementData_of_pasting model.projection localData.Q
      (fun c => (localData.j c).φ) b₁ r hr

end HodgeAtoms.Stack
