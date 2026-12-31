module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Basic.Complex.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_ambient_quotient_comparison_public.coneSchemeMapComp
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_chart_quotient_public.chosenRelativeConeChartQuotient

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite MonoidalCategory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans AlgebraicGeometry

namespace HodgeAtoms.Stack

/-- Transport the comparison to the selected chart quotient pullbacks and
require their equivariant smooth-ambient comparison on an étale cover. -/
def RelativeConeCanonicalComparisonWitnessData
    {B : Scheme.{0}} {X S : StackInGroupoids.{0}} {p : StackInGroupoids.Hom X S}
    {T : Scheme.{0}} {t : StackInGroupoids.Hom (schemeStack T) X}
    (b₀ b₁ : RelativeConeChartLift (p := p) t)
    (F₀ F₁ : LocallyDiscrete (Over T)ᵒᵖ ⥤ᵖ Cat.{1, 1})
    (chartQuotient₀ : LocallyDiscrete (Over b₀.chart.U)ᵒᵖ ⥤ᵖ Cat.{1, 1})
    (chartQuotient₁ : LocallyDiscrete (Over b₁.chart.U)ᵒᵖ ⥤ᵖ Cat.{1, 1})
    (comparison : F₀ ⟶ F₁)
    (baseStack : StackOver B) (algebraic : IsAlgebraicStack S)
    (atlas : SmoothAtlas S.toSchPseudofunctor) : Prop :=
  let pullback₀ := (Over.map b₀.map).op.toPseudofunctor.comp chartQuotient₀
  let pullback₁ := (Over.map b₁.map).op.toPseudofunctor.comp chartQuotient₁
  chartQuotient₀ = chosenRelativeConeChartQuotient algebraic atlas b₀.chart ∧
  chartQuotient₁ = chosenRelativeConeChartQuotient algebraic atlas b₁.chart ∧
  ∃ (baseTarget : baseStack.X = S) (sourceEq : F₀ = pullback₀) (targetEq : F₁ = pullback₁),
    let canonical := cast (congrArg₂ (fun F G => F ⟶ G) sourceEq targetEq) comparison
    RelativeConeComparisonHasAmbientCover baseStack baseTarget (baseTarget ▸ algebraic) atlas
      b₀ b₁ chartQuotient₀ chartQuotient₁ canonical


end HodgeAtoms.Stack
