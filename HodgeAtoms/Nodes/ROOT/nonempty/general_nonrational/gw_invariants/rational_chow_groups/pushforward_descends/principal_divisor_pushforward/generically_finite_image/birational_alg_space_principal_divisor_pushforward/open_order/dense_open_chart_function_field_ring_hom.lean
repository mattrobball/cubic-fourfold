module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.stack_function_field
public import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.representable_open_immersion
public import Mathlib.AlgebraicGeometry.FunctionField
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.birational_alg_space_principal_divisor_pushforward.open_order.dense_open_chart_generic_point_represents
import HodgeAtoms.Nodes.«def».chow.stack_chow_scheme.div_forward.coeff_eq.genericPointEvaluation.api

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Evaluation on the generic chart gives a ring homomorphism from the stack function field to
the function field of the chart. -/
@[blueprint "dense_open_chart_function_field_ring_hom"]
theorem denseOpenChartFunctionFieldRingHom {X : StackInGroupoids.{u}}
    {U : Scheme.{u}} [IsIntegral U]
    (i : StackInGroupoids.Hom (schemeStack U) X)
    (hi : representableOpenImmersion _ _ i)
    (hFac : let ξ := StackPoints.ofScheme i (genericPoint U)
      ∀ (T : Scheme.{u}) (y : X.toSchPseudofunctor.obj (.mk (op T))),
        IsReduced T →
        (∀ t : T, StackPoints.ofObj y t = ξ) →
        ∃ (f : T ⟶ U) (g : T ⟶ Spec U.functionField),
          Nonempty ((i.app (.mk (op T))).toFunctor.obj
            (show (schemeStack U).toSchPseudofunctor.obj (.mk (op T)) from ⟨⟨f⟩⟩) ≅ y) ∧
            f = g ≫ U.fromSpecStalk (genericPoint U)) :
    ∃ φ : functionField X (StackPoints.ofScheme i (genericPoint U)) →+* U.functionField,
      ∀ (s : functionField X (StackPoints.ofScheme i (genericPoint U))) (T : Scheme.{u})
        (y : X.toSchPseudofunctor.obj (.mk (op T))) (hT : IsReduced T)
        (hy : ∀ t : T, StackPoints.ofObj y t = StackPoints.ofScheme i (genericPoint U))
        (f : T ⟶ U),
        Nonempty ((i.app (.mk (op T))).toFunctor.obj
          (show (schemeStack U).toSchPseudofunctor.obj (.mk (op T)) from ⟨⟨f⟩⟩) ≅ y) →
        ∀ (g : T ⟶ Spec U.functionField),
          f = g ≫ U.fromSpecStalk (genericPoint U) →
          s.1 ⟨⟨T, y⟩, hT, hy⟩ =
            g.appTop ((Scheme.ΓSpecIso U.functionField).inv (φ s)) := by
  classical
  let ξ := StackPoints.ofScheme i (genericPoint U)
  let q := U.fromSpecStalk (genericPoint U)
  let x := (i.app (.mk (op (Spec U.functionField)))).toFunctor.obj
    (show (schemeStack U).toSchPseudofunctor.obj (.mk (op (Spec U.functionField))) from ⟨⟨q⟩⟩)
  have hξ : ∀ t : Spec U.functionField, StackPoints.ofObj x t = ξ :=
    denseOpenChartGenericPointRepresents i
  let φ := genericPointEvaluation X ξ U i hξ
  refine ⟨φ, ?_⟩
  intro s T y hT hy f hf g hfg
  let a : {a : (T : Scheme.{u}) × X.toSchPseudofunctor.obj (.mk (op T)) //
      IsReduced a.1 ∧ ∀ t : a.1, StackPoints.ofObj a.2 t = ξ} :=
    ⟨⟨Spec U.functionField, x⟩, inferInstance, hξ⟩
  let b : {a : (T : Scheme.{u}) × X.toSchPseudofunctor.obj (.mk (op T)) //
      IsReduced a.1 ∧ ∀ t : a.1, StackPoints.ofObj a.2 t = ξ} :=
    ⟨⟨T, y⟩, hT, hy⟩
  have hcompat : Nonempty (b.1.2 ≅
      (X.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj a.1.2) := by
    obtain ⟨e⟩ := hf
    let z : (schemeStack U).toSchPseudofunctor.obj (.mk (op (Spec U.functionField))) := ⟨⟨q⟩⟩
    let z' : (schemeStack U).toSchPseudofunctor.obj (.mk (op T)) := ⟨⟨g ≫ q⟩⟩
    have hz : (i.app (.mk (op T))).toFunctor.obj
        (show (schemeStack U).toSchPseudofunctor.obj (.mk (op T)) from ⟨⟨f⟩⟩) =
      (i.app (.mk (op T))).toFunctor.obj z' := by
      exact congrArg ((i.app (.mk (op T))).toFunctor.obj)
        (congrArg (fun k : T ⟶ U =>
          (show (schemeStack U).toSchPseudofunctor.obj (.mk (op T)) from ⟨⟨k⟩⟩)) hfg)
    let hNat := (Cat.Hom.toNatIso (i.naturality g.op.toLoc)).app z
    exact ⟨e.symm ≪≫ eqToIso hz ≪≫ hNat⟩
  have hs := s.2 a b g hcompat
  have hEval : φ s = (Scheme.ΓSpecIso U.functionField).hom.hom (s.1 a) := by
    exact genericPointEvaluation_apply ξ U i hξ s
  refine hs.trans ?_
  rw [hEval]
  simp

end HodgeAtoms.Stack
