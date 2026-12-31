module


public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_comparison_actions_public.PresentsChart_2
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_comparison_actions_public.RelativeConeEquivariantComparisonData
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.normal_cone_from_graded_ideal

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite MonoidalCategory Limits
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans AlgebraicGeometry

namespace HodgeAtoms.Stack

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.normal_cone_from_graded_ideal















/-- Compatibility means that some equivariant comparison presents both fixed charts. -/
def RelativeConeComparisonPresentsActions
    {X S : StackInGroupoids.{0}} {p : StackInGroupoids.Hom X S}
    {T : Scheme.{0}} {t : StackInGroupoids.Hom (schemeStack T) X}
    (b₀ b₁ : RelativeConeChartLift (p := p) t)
    (F₀ F₁ : LocallyDiscrete (Over T)ᵒᵖ ⥤ᵖ Cat.{1, 1})
    (comparison : F₀ ⟶ F₁)
    (hS : IsAlgebraicStack S) (atlas : SmoothAtlas S.toSchPseudofunctor) : Prop :=
  ∃ (sourceAction : RelativeConePointedActionData F₀)
    (targetAction : RelativeConePointedActionData F₁)
    (_actions : RelativeConeEquivariantComparisonData F₀ F₁ sourceAction targetAction comparison),
    sourceAction.PresentsChart hS atlas b₀ ∧
    targetAction.PresentsChart hS atlas b₁



end HodgeAtoms.Stack
