module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.NormalCone.NormalSheaf
public import TauCeti.AlgebraicGeometry.RelativeSpec.SymmetricAlgebra.Group

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.local_cone_closed_substack_data
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_comparison_cocycle_public.RelativeConeComparisonCocycle
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_comparison_witness_public.RelativeConeCanonicalComparisonWitnessData
public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Bicategory MonoidalCategory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.normal_cone_from_graded_ideal
open HodgeAtoms.Cones

namespace HodgeAtoms.Stack

@[blueprint "HodgeAtoms.Stack.assembleLocalConeClosedSubstack"]
theorem assembleLocalConeClosedSubstack
    {Base : Scheme.{0}} {X : StackInGroupoids.{0}}
    {S : StackOver Base} {p : StackInGroupoids.Hom X S.X}
    {pX : StackInGroupoids.Hom X (schemeStack Base)}
    (hS : IsAlgebraicStack S.X) (a : SmoothAtlas S.X.toSchPseudofunctor)
    (model : CotangentNormalSheafCharts p pX)
    (localData : RelativeConeLocalInclusions model)
    (hChartQ : ∀ c, localData.chartQ c = (existsRelativeConeChartQuotient hS c a).choose)
    (comparison : ∀ {W : Scheme.{0}}
      {w : StackInGroupoids.Hom (schemeStack W) X}
      (b₀ b₁ : RelativeConeChartLift (p := p) w),
      coneQuotientOn localData.chartQ b₀ ⟶ coneQuotientOn localData.chartQ b₁)
    (hComparisons : ∀ {W : Scheme.{0}}
      {w : StackInGroupoids.Hom (schemeStack W) X}
      (b₀ b₁ : RelativeConeChartLift (p := p) w),
      (∀ U : LocallyDiscrete (Over W)ᵒᵖ, ((comparison b₀ b₁).app U).toFunctor.IsEquivalence) ∧
      coneOverlapData model localData.chartQ localData.Q localData.eQ localData.action
        localData.j b₀ b₁ (comparison b₀ b₁) ∧
      coneOverlapAmbientData S a localData.chartQ comparison b₀ b₁ ∧
      RelativeConeCanonicalComparisonWitnessData b₀ b₁
        (coneQuotientOn localData.chartQ b₀) (coneQuotientOn localData.chartQ b₁)
        (localData.chartQ b₀.chart) (localData.chartQ b₁.chart) (comparison b₀ b₁) S hS a)
    (hCocycle : RelativeConeComparisonCocycle S hS a localData.chartQ comparison)
    (hTriple : ∀ {W : Scheme.{0}} {w : StackInGroupoids.Hom (schemeStack W) X}
      (b₀ b₁ b₂ : RelativeConeChartLift (p := p) w),
      Nonempty (comparison b₀ b₁ ≫ comparison b₁ b₂ ≅ comparison b₀ b₂))
    (hRefinement : ∀ {W W' : Scheme.{0}}
      {w : StackInGroupoids.Hom (schemeStack W) X}
      (r : W' ⟶ W) (hr : Etale r) (b₀ b₁ : RelativeConeChartLift (p := p) w),
      let k₀ := coneQuotientRestriction localData.chartQ b₀ r hr
      let k₁ := coneQuotientRestriction localData.chartQ b₁ r hr
      let b₀' := restrictConeChartLift b₀ r hr
      let b₁' := restrictConeChartLift b₁ r hr
      Nonempty (k₀ ≫ (Over.map r).op.toPseudofunctor.whiskerLeft (comparison b₀ b₁) ≅
        comparison b₀' b₁' ≫ k₁) ∧
      coneRefinementData model.projection localData.Q (fun c => (localData.j c).φ) b₀ r hr ∧
      coneRefinementData model.projection localData.Q (fun c => (localData.j c).φ) b₁ r hr) :
    ∃ data : (Σ model' : CotangentNormalSheafCharts p pX,
        RelativeConeLocalInclusions model'),
      data.1 = model ∧
      let model' := data.1
      let chartQ := data.2.chartQ
      let Q := data.2.Q
      let eQ := data.2.eQ
      let ι := data.2.inclusion
      let coneAction := data.2.action
      let inclAction := data.2.equivariantInclusion
      let j := data.2.j
      (∀ c, chartQ c = (existsRelativeConeChartQuotient hS c a).choose) ∧
      (∀ c, (inclAction c).φ = ι c ∧ (j c).φ = (inclAction c).φ ≫ (model'.equivariant c).φ ∧
        IsClosedImmersion (X := (Q c).X) (Y := twoFibreProductStack model'.projection c.toSource)
          (j c).φ ∧ chartClosedImmersionData model' c (chartQ c) (Q c) (eQ c) (ι c)) ∧
      ∃ comparison' : ∀ {W : Scheme.{0}}
        {w : StackInGroupoids.Hom (schemeStack W) X}
        (b₀ b₁ : RelativeConeChartLift (p := p) w),
        coneQuotientOn chartQ b₀ ⟶ coneQuotientOn chartQ b₁,
        (∀ {W : Scheme.{0}} {w : StackInGroupoids.Hom (schemeStack W) X}
          (b₀ b₁ : RelativeConeChartLift (p := p) w),
          (∀ U : LocallyDiscrete (Over W)ᵒᵖ, ((comparison' b₀ b₁).app U).toFunctor.IsEquivalence) ∧
          coneOverlapData model' chartQ Q eQ coneAction j b₀ b₁ (comparison' b₀ b₁) ∧
          coneOverlapAmbientData S a chartQ comparison' b₀ b₁ ∧
          RelativeConeCanonicalComparisonWitnessData b₀ b₁
            (coneQuotientOn chartQ b₀) (coneQuotientOn chartQ b₁)
            (chartQ b₀.chart) (chartQ b₁.chart) (comparison' b₀ b₁) S hS a) ∧
        RelativeConeComparisonCocycle S hS a chartQ comparison' ∧
        (∀ {W : Scheme.{0}} {w : StackInGroupoids.Hom (schemeStack W) X}
          (b₀ b₁ b₂ : RelativeConeChartLift (p := p) w),
          Nonempty (comparison' b₀ b₁ ≫ comparison' b₁ b₂ ≅ comparison' b₀ b₂)) ∧
        (∀ {W W' : Scheme.{0}}
          {w : StackInGroupoids.Hom (schemeStack W) X}
          (r : W' ⟶ W) (hr : Etale r) (b₀ b₁ : RelativeConeChartLift (p := p) w),
          let k₀ := coneQuotientRestriction chartQ b₀ r hr
          let k₁ := coneQuotientRestriction chartQ b₁ r hr
          let b₀' := restrictConeChartLift b₀ r hr
          let b₁' := restrictConeChartLift b₁ r hr
          Nonempty (k₀ ≫ (Over.map r).op.toPseudofunctor.whiskerLeft (comparison' b₀ b₁) ≅
            comparison' b₀' b₁' ≫ k₁) ∧
          coneRefinementData model'.projection Q (fun c => (j c).φ) b₀ r hr ∧
          coneRefinementData model'.projection Q (fun c => (j c).φ) b₁ r hr) := by
  refine ⟨⟨model, localData⟩, rfl, ?_⟩
  dsimp only
  refine ⟨hChartQ, ?_, ?_⟩
  · intro c
    exact ⟨localData.equivariantInclusionMap c, localData.jMap c,
      localData.jClosedImmersion c, localData.chartClosedImmersion c⟩
  · exact ⟨comparison, hComparisons, hCocycle, hTriple, hRefinement⟩

end HodgeAtoms.Stack
