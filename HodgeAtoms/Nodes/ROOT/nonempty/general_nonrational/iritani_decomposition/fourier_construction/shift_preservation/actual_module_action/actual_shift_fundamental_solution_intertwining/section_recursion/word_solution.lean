module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_inputs
public import HodgeAtoms.Nodes.change.borel_loop_expansion_at_infinity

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
local notation "P" => MvPolynomial Bool ℂ
local notation "A" => HomogeneousParameterLocalization ℂ

variable (W : SmoothProjectiveComplexVariety)
    [ModObj (T₁).X W.over] [MulAction ℂˣ (ComplexPoint W.over)]
    [ContinuousSMul ℂˣ (ComplexPoint W.over)]

/-- The coefficient of the `i`-th power of the loop parameter in the ordered fundamental solution
in class `q` for the word `w`, applied to `a`. -/
@[blueprint "borel_word_coefficient"]
def borelWordCoefficient :
    let H := BorelCohomologyRing (ComplexPoint W.over) ℂ
    letI : Module (Polynomial ℂ) H := Module.compHom H
      (Polynomial.aeval (R := ℂ) (borelLambda (ComplexPoint W.over) ℂ)).toRingHom
    (H ≃ₗ[Polynomial ℂ] Module.Dual (Polynomial ℂ) H) →
      (effectiveNumericalCurveClasses W.structureMap → ℕ → List H → Module.Dual (Polynomial ℂ) H) →
      effectiveNumericalCurveClasses W.structureMap → List H → H → ℤ → H :=
  letI : Module (Polynomial ℂ) (BorelCohomologyRing (ComplexPoint W.over) ℂ) :=
    Module.compHom _ (Polynomial.aeval (R := ℂ) (borelLambda (ComplexPoint W.over) ℂ)).toRingHom
  fun B cor q w a i =>
    if i = 0 then (if q = 0 ∧ w = [] then a else 0)
    else if i < 0 ∧ ¬ (q = 0 ∧ w = []) then B.symm (cor q ((-i).toNat - 1) (a :: w)) else 0

/-- The localized loop class whose expansion at infinity has the coefficients of the ordered
fundamental solution, and zero when there is no such class. -/
@[blueprint "borel_word_solution"]
def borelWordSolution :
    let H := BorelCohomologyRing (ComplexPoint W.over) ℂ
    letI : Module (Polynomial ℂ) H := Module.compHom H
      (Polynomial.aeval (R := ℂ) (borelLambda (ComplexPoint W.over) ℂ)).toRingHom
    (H ≃ₗ[Polynomial ℂ] Module.Dual (Polynomial ℂ) H) →
      (effectiveNumericalCurveClasses W.structureMap → ℕ → List H → Module.Dual (Polynomial ℂ) H) →
      effectiveNumericalCurveClasses W.structureMap → List H → H →
        LocalizedBorelLoopCohomology (ComplexPoint W.over) ℂ :=
  letI : Module (Polynomial ℂ) (BorelCohomologyRing (ComplexPoint W.over) ℂ) :=
    Module.compHom _ (Polynomial.aeval (R := ℂ) (borelLambda (ComplexPoint W.over) ℂ)).toRingHom
  fun B cor q w a =>
    if h : ∃ v, BorelLoopExpansionAtInfinity (ComplexPoint W.over) ℂ v
      (borelWordCoefficient W B cor q w a) then h.choose else 0

end HodgeAtoms
