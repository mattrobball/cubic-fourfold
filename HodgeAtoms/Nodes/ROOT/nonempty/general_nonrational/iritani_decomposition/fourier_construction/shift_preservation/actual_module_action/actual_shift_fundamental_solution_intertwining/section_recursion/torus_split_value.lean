module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.value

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

/-- `q` is the value of the splitting term with insertions `l` in class `δ₁` on one side of the node
and `r` in class `δ₂` on the other side: the invariant of one side with the class at the node dual to
the functional given by the other side. -/
@[blueprint "is_torus_split_value"]
def IsTorusSplitValue (δ₁ δ₂ : effectiveNumericalCurveClasses V.structureMap) (l r : List H₂[V])
    (q : P) : Prop :=
  (∃ x : H₂[V], (∀ y, GW[V, action] 0 [x, y, 1] = GW[V, action] δ₁ (l ++ [y])) ∧
    GW[V, action] δ₂ (x :: r) = q) ∨
  ∃ x : H₂[V], (∀ y, GW[V, action] 0 [y, x, 1] = GW[V, action] δ₂ (y :: r)) ∧
    GW[V, action] δ₁ (l ++ [x]) = q

end HodgeAtoms
