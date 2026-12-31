module


public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_comparison_actions_public.IsEquivariantQuotientCell
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_comparison_actions_public.PresentsChart_2
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.normal_cone_from_graded_ideal

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite MonoidalCategory Limits
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans AlgebraicGeometry

namespace HodgeAtoms.Stack

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.normal_cone_from_graded_ideal

















/-- For fixed pointed action data `A` and `B` and fixed equivariant comparison data
`dataF` for `f` and `dataG` for `g`, the invertible modification `cell : f ≅ g`
is compatible with the charts precisely when `A` presents `b₀`, `B` presents `b₁`,
and `IsEquivariantQuotientCell A B dataF dataG cell` holds. -/
def IsEquivariantRelativeConeChartCell
    {X S : StackInGroupoids.{0}} {p : StackInGroupoids.Hom X S}
    {T : Scheme.{0}} {t : StackInGroupoids.Hom (schemeStack T) X}
    (hS : IsAlgebraicStack S) (atlas : SmoothAtlas S.toSchPseudofunctor)
    (b₀ b₁ : RelativeConeChartLift (p := p) t)
    {F G : LocallyDiscrete (Over T)ᵒᵖ ⥤ᵖ Cat.{1, 1}} {f g : F ⟶ G}
    (A : RelativeConePointedActionData F)
    (B : RelativeConePointedActionData G)
    (dataF : RelativeConeEquivariantComparisonData F G A B f)
    (dataG : RelativeConeEquivariantComparisonData F G A B g)
    (cell : f ≅ g) : Prop :=
  A.PresentsChart hS atlas b₀ ∧
    B.PresentsChart hS atlas b₁ ∧
    IsEquivariantQuotientCell A B dataF dataG cell

end HodgeAtoms.Stack
