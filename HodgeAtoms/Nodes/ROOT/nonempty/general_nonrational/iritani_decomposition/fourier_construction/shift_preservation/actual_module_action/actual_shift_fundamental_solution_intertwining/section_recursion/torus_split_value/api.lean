module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.torus_split_value
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.torus_split_value

public noncomputable section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack MonoidalCategory CartesianMonoidalCategory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open scoped MonObj TensorProduct Manifold ContDiff BigOperators Classical

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false
set_option autoImplicit false
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "T₁" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "T₂" => TauCeti.SplitTorus.groupScheme ℂ (ULift Bool)
local notation "P" => MvPolynomial Bool ℂ

variable (V : SmoothProjectiveComplexVariety) [ModObj (T₂).X V.over]
  [MulAction (Bool → ℂˣ) (ComplexPoint V.over)] [ContinuousSMul (Bool → ℂˣ) (ComplexPoint V.over)]
  (action : IsLoopTorusAction V)

local notation "H₂[" V "]" => torusBorelCohomology Bool (ComplexPoint (V).over)
local notation "GW[" V ", " a "]" => fun (δ : effectiveNumericalCurveClasses (V).structureMap)
  (v : List H₂[V]) => torusGromovWitten V a v.length δ v.get

/-- The two ways to give the value of a splitting term: through the class dual to the left side, or
through the class dual to the right side. -/
@[blueprint "HodgeAtoms.isTorusSplitValue_iff"]
theorem isTorusSplitValue_iff (δ₁ δ₂ : effectiveNumericalCurveClasses V.structureMap)
    (l r : List H₂[V]) (q : P) :
    IsTorusSplitValue V action δ₁ δ₂ l r q ↔
      (∃ x : H₂[V], (∀ y, GW[V, action] 0 [x, y, 1] = GW[V, action] δ₁ (l ++ [y])) ∧
        GW[V, action] δ₂ (x :: r) = q) ∨
      ∃ x : H₂[V], (∀ y, GW[V, action] 0 [y, x, 1] = GW[V, action] δ₂ (y :: r)) ∧
        GW[V, action] δ₁ (l ++ [x]) = q := by
  rfl

end HodgeAtoms
