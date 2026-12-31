module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_chart_quotient_presentation_unique
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_chart_quotient_public.chosenRelativeConeChartQuotient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_chart_quotient_public.chosenRelativeConeChartQuotientPresentation

public section

open TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

/-- Any relative cone chart quotient presentation with smooth atlas `a` equals the
chosen presentation, and its quotient equals the chosen chart quotient. The equality
is literal: the `cotangentModel` field pins `(tangentDual.obj, differential)`, by
`IsChartCotangentDifferential.eq_model`, to the one fixed chosen pair determined by
`hS`, `a` and `c`, so an isomorphic but unequal transported copy is not a presentation.
In particular, both chosen providers are independent of the existential witness
selected from `existsRelativeConeChartQuotient`. -/
@[blueprint "chosen_relative_cone_chart_quotient_unique"]
theorem chosenRelativeConeChartQuotient_unique
    {X S : StackInGroupoids.{0}} {p : StackInGroupoids.Hom X S}
    (hS : IsAlgebraicStack S) (a : SmoothAtlas S.toSchPseudofunctor)
    (c : RelativeConeEmbeddingChart p)
    (P : RelativeConeChartQuotientPresentation c)
    (hAtlas : P.smoothAtlas = a) :
    P = chosenRelativeConeChartQuotientPresentation hS a c ∧
    P.quotient = chosenRelativeConeChartQuotient hS a c := by
  have hSpec := (existsRelativeConeChartQuotient hS c a).choose_spec.1.choose_spec
  have hP : P = chosenRelativeConeChartQuotientPresentation hS a c :=
    relativeConeChartQuotientPresentation_unique (hAtlas.trans hSpec.2.1.symm)
  exact ⟨hP, (congrArg RelativeConeChartQuotientPresentation.quotient hP).trans hSpec.2.2.symm⟩

end HodgeAtoms.Stack
