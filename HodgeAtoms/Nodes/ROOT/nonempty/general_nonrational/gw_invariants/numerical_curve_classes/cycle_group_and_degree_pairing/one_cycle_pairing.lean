module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Curves.Basic
public import Other.AlgebraicGeometry.Cycle.Component.GenericPoint
public import TauCeti.AlgebraicGeometry.LineBundle.Degree
public import Mathlib.AlgebraicGeometry.QuasiAffine
public import Mathlib.AlgebraicGeometry.Group.Affine

@[expose] public section

open AlgebraicGeometry CategoryTheory

universe u

namespace HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing

/-- Every height-one generic point of a proper scheme over a field is the generic point
of its reduced integral closed curve, which with its induced structure map to `Spec k` is a
curve over `k` (`AlgebraicGeometry.Scheme.IsCurveOver`: integral, proper, of dimension one). -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.integral_curve_representative"]
theorem exists_integral_curve_representative
    {k : Type u} [Field k] {V : Scheme.{u}}
    (f : V ⟶ Spec (.of k)) [IsProper f] (x : V) (hx : Order.height x = 1) :
    ∃ (C : Scheme.{u}) (_ : C.Over (Spec (.of k))) (_ : C.IsCurveOver k) (i : C ⟶ V),
      IsClosedImmersion i ∧ i ≫ f = (C ↘ Spec (.of k)) ∧
        i.base (genericPoint C) = x := by
  let C : Scheme.{u} := AlgebraicGeometry.cycleComponent V x
  let i : C ⟶ V := AlgebraicGeometry.cycleComponentι V x
  let hO : C.Over (Spec (.of k)) := ⟨i ≫ f⟩
  have hC : C.IsCurveOver k :=
    { toIsIntegral := inferInstanceAs (IsIntegral (AlgebraicGeometry.cycleComponent V x))
      toIsProper := inferInstanceAs (IsProper (i ≫ f))
      topologicalKrullDim_eq_one := by
        rw [AlgebraicGeometry.topologicalKrullDim_cycleComponent, hx]
        norm_num }
  refine ⟨C, hO, hC, i, inferInstance, rfl, ?_⟩
  · change AlgebraicGeometry.cycleComponentι V x
      (genericPoint (AlgebraicGeometry.cycleComponent V x)) = x
    rw [← AlgebraicGeometry.cycleComponentGenericPoint_eq_genericPoint,
      AlgebraicGeometry.cycleComponentι_genericPoint]



end HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
