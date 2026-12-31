module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.representable_open_immersion
public import HodgeAtoms.Nodes.«def».chow.stack_chow_scheme.div_forward.coeff_eq.genericPointEvaluation
public import Mathlib.AlgebraicGeometry.FunctionField
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.birational_alg_space_principal_divisor_pushforward.open_order.dense_open_chart_function_field_factorization
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.birational_alg_space_principal_divisor_pushforward.open_order.dense_open_chart_function_field_ring_hom
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.birational_alg_space_principal_divisor_pushforward.open_order.dense_open_chart_function_field_injective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.birational_alg_space_principal_divisor_pushforward.open_order.dense_open_chart_function_field_surjective
import HodgeAtoms.Nodes.«def».chow.stack_chow_scheme.div_forward.coeff_eq.genericPointEvaluation.api

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- The function-field equivalence for a representable open chart is the inverse of evaluation
along the chart's generic-point representative. -/
@[blueprint "dense_open_chart_function_field_pullback"]
theorem denseOpenChartFunctionFieldPullback {X : StackInGroupoids.{u}}
    {U : Scheme.{u}} [IsIntegral U]
    (i : StackInGroupoids.Hom (schemeStack U) X)
    (hi : representableOpenImmersion _ _ i) :
    let ξ := StackPoints.ofScheme i (genericPoint U)
    let T := Spec U.functionField
    let x := (i.app (.mk (op T))).toFunctor.obj
      (show (schemeStack U).toSchPseudofunctor.obj (.mk (op T)) from
        ⟨⟨U.fromSpecStalk (genericPoint U)⟩⟩)
    Nonempty
      { e : functionField X ξ ≃+* U.functionField //
        ∃ hξT : ∀ t : T, StackPoints.ofObj x t = ξ,
          e.toRingHom = genericPointEvaluation X ξ U i hξT } := by
  classical
  let ξ : StackPoints X := StackPoints.ofScheme i (genericPoint U)
  let T : Scheme.{u} := Spec U.functionField
  let x : X.toSchPseudofunctor.obj (.mk (op T)) :=
    (i.app (.mk (op T))).toFunctor.obj
      (show (schemeStack U).toSchPseudofunctor.obj (.mk (op T)) from
        ⟨⟨U.fromSpecStalk (genericPoint U)⟩⟩)
  have hξT : ∀ t : T, StackPoints.ofObj x t = ξ :=
    denseOpenChartGenericPointRepresents i
  have hFac := denseOpenChartFunctionFieldFactorization i hi
  have hHom := denseOpenChartFunctionFieldRingHom i hi hFac
  let φ : functionField X ξ →+* U.functionField := Classical.choose hHom
  have hInjective : Function.Injective φ :=
    denseOpenChartFunctionFieldInjective i hi hFac hHom
  have hEq : φ = genericPointEvaluation X ξ U i hξT := by
    ext s
    have hSpec := Classical.choose_spec hHom s T x inferInstance hξT
      (U.fromSpecStalk (genericPoint U)) ⟨Iso.refl _⟩ (𝟙 T) (by simp)
    have hdef := genericPointEvaluation_apply ξ U i hξT s
    rw [hdef, hSpec, Scheme.Hom.id_appTop, CategoryTheory.id_apply]
    have hInv : (Scheme.ΓSpecIso U.functionField).hom
          ((Scheme.ΓSpecIso U.functionField).inv ((Classical.choose hHom) s))
        = (Classical.choose hHom) s := by
      have h := CategoryTheory.ConcreteCategory.congr_hom
        (Iso.inv_hom_id (Scheme.ΓSpecIso U.functionField))
        ((Classical.choose hHom) s)
      rwa [CategoryTheory.comp_apply, CategoryTheory.id_apply] at h
    rw [hInv]
  have hSurjective : Function.Surjective φ := by
    rw [hEq]
    exact denseOpenChartFunctionFieldSurjective i hi
  let e : functionField X ξ ≃+* U.functionField :=
    RingEquiv.ofBijective φ ⟨hInjective, hSurjective⟩
  refine ⟨⟨e, ⟨hξT, ?_⟩⟩⟩
  have : e.toRingHom = φ := rfl
  rw [this, hEq]

end HodgeAtoms.Stack
