module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_comparison_cocycle_public.RelativeConeComparisonCocycle
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_comparison_cocycle_public.RelativeConeComparisonCocycle

public section

open CategoryTheory AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans AlgebraicGeometry

namespace HodgeAtoms.Stack

/-- The cocycle data include an invertible comparison cell for every étale restriction. -/
@[blueprint "HodgeAtoms.Stack.RelativeConeComparisonCocycle.restriction"]
theorem RelativeConeComparisonCocycle.restriction
    {B : Scheme.{0}} {X S : StackInGroupoids.{0}} {p : StackInGroupoids.Hom X S}
    (base : StackOver B) (hS : IsAlgebraicStack S)
    (atlas : SmoothAtlas S.toSchPseudofunctor)
    (Q : (c : RelativeConeEmbeddingChart p) → LocallyDiscrete (Over c.U)ᵒᵖ ⥤ᵖ Cat.{1, 1})
    (comparison : ∀ {T : Scheme.{0}} {t : StackInGroupoids.Hom (schemeStack T) X}
      (b₀ b₁ : RelativeConeChartLift (p := p) t), coneQuotientOn Q b₀ ⟶ coneQuotientOn Q b₁)
    (hc : RelativeConeComparisonCocycle base hS atlas Q comparison) :
    Nonempty (∀ {T T' : Scheme.{0}} {t : StackInGroupoids.Hom (schemeStack T) X}
      (r : T' ⟶ T) (hr : Etale r) (b₀ b₁ : RelativeConeChartLift (p := p) t),
      coneQuotientRestriction Q b₀ r hr ≫
          (Over.map r).op.toPseudofunctor.whiskerLeft (comparison b₀ b₁) ≅
        comparison (restrictConeChartLift b₀ r hr) (restrictConeChartLift b₁ r hr) ≫
          coneQuotientRestriction Q b₁ r hr) := by
  rcases hc with ⟨hReindex, actions, hPresents, comparisons, pullbackCoherent,
    pullbacks, transports, spans, spanPullbacks, localize, hCover, hAmbient,
    hRefinements, hCell, identityLift, successiveLift, identityKappa,
    successiveKappa, identityComparison, successiveComparison, restrict, _⟩
  exact ⟨restrict⟩

end HodgeAtoms.Stack
