module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.stack_coarse_generic_function_field
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.birational_alg_space_principal_divisor_pushforward.open_order.dense_open_chart_generic_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.birational_alg_space_principal_divisor_pushforward.open_order.dense_open_chart_function_field_pullback
public import HodgeAtoms.Nodes.«def».chow.stack_chow_scheme.div_forward.coeff_eq.genericPointEvaluation
public import Mathlib.Algebra.Category.Ring.Topology
public import Mathlib.AlgebraicGeometry.Artinian

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- A dense representable open scheme chart of an integral stack has the function field of the stack. -/
@[blueprint "birational_alg_space.open_order.scheme_order.dense_open_field_iso"]
theorem denseOpenFieldEquiv {B : Scheme.{u}} [B.IsSeparated] [CompactSpace B]
    [IsLocallyNoetherian B] (S : StackOver B) (Swhole : IntegralClosedSubstack S)
    (hwhole : Swhole.W.objects.prop = ⊤) (U : Scheme.{u}) [IsIntegral U]
    [IsLocallyNoetherian U]
    (i : StackInGroupoids.Hom (schemeStack U) S.X)
    (hi : representableOpenImmersion _ _ i)
    (hi_dense : DenseRange (StackPoints.ofScheme i)) :
    let ξ := StackPoints.ofScheme i (genericPoint U)
    let hξ := denseOpenChartGenericPoint S Swhole hwhole U i hi hi_dense
    let T := hξ.choose
    let t := hξ.choose_spec.choose
    let hs := hξ.choose_spec.choose_spec
    let hξ_atlas : ∃ (T' : Scheme.{u})
        (t' : StackInGroupoids.Hom (schemeStack T') Swhole.W.toStack),
        IsRepresentableWith (HoldsViaSome @Etale) t' ∧
        IsRepresentableWith (HoldsViaSome @Surjective) t' ∧
        closure {ξ} = Set.range (StackPoints.ofScheme
          (t'.vcomp (ClosedSubstack.inclusionOver S Swhole.W).left)) :=
      ⟨T, t, hs.1, hs.2.1, hs.2.2.1⟩
    let a := Classical.choose (ExistsUnique.exists
      (coarseGenericFunctionField S Swhole ξ hξ_atlas))
    Nonempty
      { e : substackFunctionField S Swhole ≃+* U.functionField //
        ∃ hξT : ∀ t : Spec U.functionField,
          StackPoints.ofObj
            ((i.app (.mk (op (Spec U.functionField)))).toFunctor.obj
              (show (schemeStack U).toSchPseudofunctor.obj
                  (.mk (op (Spec U.functionField))) from
                ⟨⟨U.fromSpecStalk (genericPoint U)⟩⟩)) t = ξ,
          e.toRingHom =
            (genericPointEvaluation S.X ξ U i hξT).comp a.toRingHom } := by
  classical
  let ξ := StackPoints.ofScheme i (genericPoint U)
  have hξ := denseOpenChartGenericPoint S Swhole hwhole U i hi hi_dense
  let T := hξ.choose
  let t := hξ.choose_spec.choose
  let hs := hξ.choose_spec.choose_spec
  let hξ_atlas : ∃ (T' : Scheme.{u})
      (t' : StackInGroupoids.Hom (schemeStack T') Swhole.W.toStack),
      IsRepresentableWith (HoldsViaSome @Etale) t' ∧
      IsRepresentableWith (HoldsViaSome @Surjective) t' ∧
      closure {ξ} = Set.range (StackPoints.ofScheme
        (t'.vcomp (ClosedSubstack.inclusionOver S Swhole.W).left)) :=
    ⟨T, t, hs.1, hs.2.1, hs.2.2.1⟩
  let a := Classical.choose (ExistsUnique.exists
    (coarseGenericFunctionField S Swhole ξ hξ_atlas))
  let chart := Classical.choice (denseOpenChartFunctionFieldPullback i hi)
  refine ⟨⟨a.trans chart.1, ?_⟩⟩
  rcases chart.2 with ⟨hξT, hchart⟩
  refine ⟨hξT, ?_⟩
  change chart.1.toRingHom.comp a.toRingHom =
    (genericPointEvaluation S.X ξ U i hξT).comp a.toRingHom
  rw [hchart]

end HodgeAtoms.Stack
