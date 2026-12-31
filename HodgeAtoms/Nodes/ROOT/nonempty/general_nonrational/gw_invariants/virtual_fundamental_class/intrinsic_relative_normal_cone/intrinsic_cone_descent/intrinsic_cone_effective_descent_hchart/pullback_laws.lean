module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.intrinsic_cone_effective_descent_hchart.comparison_laws
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.equivariant_cone_chart_restriction_public.pointedPullbackScalarProjection
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.pointed_pullback_zero_projection
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products_public.twoFibreProductComm
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.equivariant_cone_chart_restriction_public.EquivariantConeChartRestriction.api

public section

open CategoryTheory Bicategory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans
open HodgeAtoms HodgeAtoms.Stack HodgeAtoms.Cones

namespace HodgeAtoms.IntrinsicConeDescent

universe w

/-- The comparisons of the chart pullback of an action with its first projection satisfy the
unit, zero, multiplication and restriction laws. -/
theorem pullback_baseChangeComparisonLaws {S : Scheme.{w}} {X Y Z : StackInGroupoids.{w}}
    {q : Z.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {p : X.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor}
    (A : PointedContractingA1Action X Z q p)
    (t : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (pY : Y.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor) (h : t ≫ p ≅ pY) :
    BaseChangeComparisonLaws A (A.pullback t pY h) (TauCeti.Stack.twoFiberProduct.fst.{w + 1, w} q t)
      (twoFibreProductComm.{w, w + 1} q t) (A.pullbackZeroProjection t pY h)
      (pointedPullbackScalarProjection A t pY h) where
  unit := pointedPullbackScalarProjection_unit A t pY h
  zero := pullbackZeroProjection_zero A t pY h
  assoc := pointedPullbackScalarProjection_assoc A t pY h
  restrict f s z :=
    (congrArg (((pointedPullbackScalarProjection A t pY h _ (f.appTop s)).hom.app _) ≫ ·)
      ((congrArg (· ≫ _) (CategoryTheory.Functor.map_id _ _)).trans (Category.id_comp _))).trans
      ((pointedPullbackScalarProjection_restrict A t pY h f s z).symm.trans
        (congrArg (_ ≫ ·) (Category.id_comp _).symm))

end HodgeAtoms.IntrinsicConeDescent
