module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_chart_quotient_public.chosenRelativeConeChartQuotient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_chart_quotient_public.chosenRelativeConeChartQuotientPresentation

public section

open CategoryTheory AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

/-- The chosen relative cone chart quotient satisfies the relative cone chart quotient
property for the same algebraicity proof and smooth atlas. -/
theorem chosenRelativeConeChartQuotient_isRelativeConeChartQuotient
    {S X : StackInGroupoids.{0}} {p : StackInGroupoids.Hom X S}
    (hS : IsAlgebraicStack S) (a : SmoothAtlas S.toSchPseudofunctor)
    (c : RelativeConeEmbeddingChart p) :
    IsRelativeConeChartQuotient hS c a (chosenRelativeConeChartQuotient hS a c) := by
  unfold chosenRelativeConeChartQuotient
  exact (existsRelativeConeChartQuotient hS c a).choose_spec

/-- The fields of the chosen relative cone chart quotient presentation: its algebraic-base
proof is the given one, its smooth atlas is the given atlas, and its quotient is the chosen
relative cone chart quotient. -/
theorem chosenRelativeConeChartQuotientPresentation_spec
    {S X : StackInGroupoids.{0}} {p : StackInGroupoids.Hom X S}
    (hS : IsAlgebraicStack S) (a : SmoothAtlas S.toSchPseudofunctor)
    (c : RelativeConeEmbeddingChart p) :
    (chosenRelativeConeChartQuotientPresentation hS a c).algebraicBase = hS ∧
    (chosenRelativeConeChartQuotientPresentation hS a c).smoothAtlas = a ∧
    (chosenRelativeConeChartQuotientPresentation hS a c).quotient =
      chosenRelativeConeChartQuotient hS a c := by
  have hspec := (existsRelativeConeChartQuotient hS c a).choose_spec.1.choose_spec
  refine ⟨hspec.1, hspec.2.1, ?_⟩
  exact hspec.2.2.symm

end HodgeAtoms.Stack
