module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value.linear
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value.zero

public noncomputable section
open AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped Classical

namespace HodgeAtoms

local notation "H(" Y ")" => OrdinaryCohomologyRing (ComplexPoint (SmoothProjectiveComplexVariety.over Y)) ℂ

theorem ordinaryFourierSolutionValue_linearCombination (Y : SmoothProjectiveComplexVariety)
    {L K : Type} [AddCommMonoid L] [LinearOrder K] (degree : K → ℤ)
    (exponent : effectiveNumericalCurveClasses Y.structureMap → L)
    (character : effectiveNumericalCurveClasses Y.structureMap → ℂ)
    (τ : L → (K →₀ ℕ) → H(Y)) {J : Type} (s : Finset J) (c : J → ℂ)
    (v : J → L → (K →₀ ℕ) → Polynomial H(Y)) (out : J → L → (K →₀ ℕ) → ℤ → H(Y))
    (h : ∀ j, OrdinaryFourierSolutionValue Y degree exponent character τ (v j) (out j)) :
    OrdinaryFourierSolutionValue Y degree exponent character τ
      (∑ j ∈ s, c j • v j) (∑ j ∈ s, c j • out j) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    exact ordinaryFourierSolutionValue_zero Y degree exponent character τ
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact ordinaryFourierSolutionValue_add Y degree exponent character τ
      (ordinaryFourierSolutionValue_smul Y degree exponent character τ (c a) (h a)) ih

end HodgeAtoms
