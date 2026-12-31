module

public meta import HodgeAtoms.Blueprint.Attr

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.smooth_artin_base_cone_grading_public.ChartwiseTranslationQuotient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_embedding_chart
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_chart_quotient_public.IsRelativeConeChartQuotient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_chart_quotient_public.chosenRelativeConeChartQuotient
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.cotangent_chart_differential_of_same_embedding
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_chart_quotient_presentation_unique
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_chart_quotient_public.chosenRelativeConeChartQuotientSpecs
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_chart_quotient_public.tangent.api

public section

set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry Bicategory Opposite
open scoped Pseudofunctor.StrongTrans Bicategory

namespace HodgeAtoms.Stack

/-- The chosen relative cone chart quotient does not depend on the source stack of the
target morphism: two presentations with the same embedding data, target, smooth atlas and
algebraicity proof give the same quotient. -/
theorem relativeConeChartQuotient_eq_chosen_of_same_embedding {X M S : StackInGroupoids.{0}}
    {p : StackInGroupoids.Hom X S} {f : StackInGroupoids.Hom M S} (hS : IsAlgebraicStack S)
    (a : SmoothAtlas S.toSchPseudofunctor)
    (W : RelativeConeEmbeddingChart p) (t : StackInGroupoids.Hom (schemeStack W.U) M)
    (ht : IsRepresentableWith (HoldsViaSome @Etale) t)
    (σ : @Iso _ (Pseudofunctor.StrongTrans.homCategory (F := (schemeStack W.U).toSchPseudofunctor)
          (G := S.toSchPseudofunctor)) (W.toSource.vcomp p) (t.vcomp f))
    (Q : LocallyDiscrete (Over W.U)ᵒᵖ ⥤ᵖ Cat.{1, 1})
    (hQ : IsRelativeConeChartQuotient hS (⟨W.U, t, ht, W.P, W.toTarget, W.smooth, W.i,
      W.isClosedImmersion, W.overTarget ≪≫ σ⟩ : RelativeConeEmbeddingChart f) a Q) :
    Q = chosenRelativeConeChartQuotient hS a W := by
  obtain ⟨⟨P, hb, ha, rfl⟩, -⟩ := hQ
  subst ha
  let P' : RelativeConeChartQuotientPresentation W :=
    { algebraicBase := P.algebraicBase, smoothAtlas := P.smoothAtlas
      tangentDual := P.tangentDual, conormalQuasicoherent := P.conormalQuasicoherent
      differential := P.differential
      cotangentModel := isChartCotangentDifferential_of_same_embedding P.cotangentModel
      tangentSheaf := P.tangentSheaf, conormalSheafCondition := P.conormalSheafCondition }
  have hs := chosenRelativeConeChartQuotientPresentation_spec hS P.smoothAtlas W
  have hu := relativeConeChartQuotientPresentation_unique (P₁ := P') hs.2.1.symm
  rw [← hs.2.2, ← hu]
  letI := W.isClosedImmersion
  exact (P.quotient_eq_normalConeQuotientSubstack).trans
    (P'.quotient_eq_normalConeQuotientSubstack).symm

end HodgeAtoms.Stack
