module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.word_solution
import HodgeAtoms.Nodes.change.borel_loop_expansion_at_infinity.api
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.word_solution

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

/-- The coefficients of the ordered fundamental solution, written out. -/
theorem borelWordCoefficient_apply :
    let H := BorelCohomologyRing (ComplexPoint W.over) ℂ
    letI : Module (Polynomial ℂ) H := Module.compHom H
      (Polynomial.aeval (R := ℂ) (borelLambda (ComplexPoint W.over) ℂ)).toRingHom
    ∀ (B : H ≃ₗ[Polynomial ℂ] Module.Dual (Polynomial ℂ) H)
      (cor : effectiveNumericalCurveClasses W.structureMap → ℕ → List H →
        Module.Dual (Polynomial ℂ) H)
      (q : effectiveNumericalCurveClasses W.structureMap) (w : List H) (a : H) (i : ℤ),
      borelWordCoefficient W B cor q w a i =
        if i = 0 then (if q = 0 ∧ w = [] then a else 0)
        else if i < 0 ∧ ¬ (q = 0 ∧ w = []) then B.symm (cor q ((-i).toNat - 1) (a :: w)) else 0 := by
  intros
  rfl

/-- A localized loop class with the coefficients of the ordered solution is the ordered solution. -/
theorem borelWordSolution_eq :
    let H := BorelCohomologyRing (ComplexPoint W.over) ℂ
    letI : Module (Polynomial ℂ) H := Module.compHom H
      (Polynomial.aeval (R := ℂ) (borelLambda (ComplexPoint W.over) ℂ)).toRingHom
    ∀ (B : H ≃ₗ[Polynomial ℂ] Module.Dual (Polynomial ℂ) H)
      (cor : effectiveNumericalCurveClasses W.structureMap → ℕ → List H →
        Module.Dual (Polynomial ℂ) H)
      (q : effectiveNumericalCurveClasses W.structureMap) (w : List H) (a : H),
      ∀ v, BorelLoopExpansionAtInfinity (ComplexPoint W.over) ℂ v
        (borelWordCoefficient W B cor q w a) → borelWordSolution W B cor q w a = v := by
  intro H B cor q w a v hv
  have h : ∃ v, BorelLoopExpansionAtInfinity (ComplexPoint W.over) ℂ v
      (borelWordCoefficient W B cor q w a) := ⟨v, hv⟩
  have e : borelWordSolution W B cor q w a = h.choose := by
    simp only [borelWordSolution]
    exact dif_pos h
  rw [e]
  exact borelLoopExpansionAtInfinity_eq_of_same _ _ h.choose_spec hv

end HodgeAtoms
