module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.representable_open_immersion
public import Mathlib.AlgebraicGeometry.FunctionField
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.birational_alg_space_principal_divisor_pushforward.open_order.dense_open_chart_function_field_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.birational_alg_space_principal_divisor_pushforward.open_order.dense_open_chart_generic_factor

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Test objects whose points map to the chart's generic stack point lift through the chart and
factor through the function field of the chart. -/
@[blueprint "dense_open_chart_function_field_factorization"]
theorem denseOpenChartFunctionFieldFactorization {X : StackInGroupoids.{u}}
    {U : Scheme.{u}} [IsIntegral U]
    (i : StackInGroupoids.Hom (schemeStack U) X)
    (hi : representableOpenImmersion _ _ i) :
    let ξ := StackPoints.ofScheme i (genericPoint U)
    ∀ (T : Scheme.{u}) (y : X.toSchPseudofunctor.obj (.mk (op T))),
      IsReduced T →
      (∀ t : T, StackPoints.ofObj y t = ξ) →
      ∃ (f : T ⟶ U) (g : T ⟶ Spec U.functionField),
        Nonempty ((i.app (.mk (op T))).toFunctor.obj
          (show (schemeStack U).toSchPseudofunctor.obj (.mk (op T)) from ⟨⟨f⟩⟩) ≅ y) ∧
          f = g ≫ U.fromSpecStalk (genericPoint U) := by
  dsimp only
  intro T y hT hy
  obtain ⟨f, hiso, hpt⟩ := denseOpenChartFunctionFieldLift (genericPoint U) i hi T y hy
  obtain ⟨g, hg⟩ := denseOpenChartGenericFactor T (genericPoint U) f
    (fun t => specializes_of_eq (hpt t))
  exact ⟨f, g, hiso, hg⟩

end HodgeAtoms.Stack
