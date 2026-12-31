module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.fiber_degree.nodal_dualizing_pullback_component_degree.split_node_chart
public import Mathlib.RingTheory.Regular.IsSMulRegular
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Smooth.Flat

public section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms

universe u

/-- The equation `u v` of a split node chart is a nonzerodivisor on the ambient surface. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.fiber_degree.nodal_dualizing_pullback_component_degree.split_node_chart.regular_equation"]
theorem SplitNodeChart.isSMulRegular_equation {K : Type u} [Field K] {D : Scheme.{u}}
    {ρ : D ⟶ Spec (CommRingCat.of K)} (A : SplitNodeChart ρ) :
    IsSMulRegular A.ambientRing (algebraMap (MvPolynomial (Fin 2) K) A.ambientRing
      (MvPolynomial.X 0 * MvPolynomial.X 1)) := by
  have hflat : Module.Flat (MvPolynomial (Fin 2) K) A.ambientRing := inferInstance
  refine IsSMulRegular.of_flat ?_
  have hne : (MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 2) K) ≠ 0 :=
    mul_ne_zero (MvPolynomial.X_ne_zero 0) (MvPolynomial.X_ne_zero 1)
  intro a b hab
  exact mul_left_cancel₀ hne hab

end HodgeAtoms
