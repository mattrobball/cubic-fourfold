module
public import HodgeAtoms.Nodes.«def».iritani.descendant_matrix_evaluation
import all HodgeAtoms.Nodes.«def».iritani.descendant_matrix_evaluation
public noncomputable section

open AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped Classical

namespace HodgeAtoms

local notation "𝒮(" p "," e "," A ")" => TauCeti.NovikovSeries
  (TauCeti.SuperMvPowerSeries p (AlgHom.id A A)) _ e

/-- Coefficient description of IsDescendantMatrixEvaluation. -/
theorem isDescendantMatrixEvaluation_iff
    {J K Λ : Type} [Fintype J] [LinearOrder K] [AddCommGroup Λ]
    (Y : SmoothProjectiveComplexVariety)
    (b : Module.Basis J ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (degree : K → ℤ) (p : K → ZMod 2) (D : AddSubmonoid Λ) (energy : D →+ ℝ)
    (exponent : effectiveNumericalCurveClasses Y.structureMap → Λ × ℤ)
    (character : effectiveNumericalCurveClasses Y.structureMap → ℂ)
    (u : J → 𝒮(p,energy,LaurentSeries ℂ))
    (M : Matrix J J (𝒮(p,energy,LaurentSeries (LaurentPolynomial ℂ)))) :
    IsDescendantMatrixEvaluation Y b degree p D energy exponent character u M ↔
      IsDescendantCoefficientFamily Y b degree p D energy exponent character u
        fun i j d m k z => ((((M i j).coeff d).coeff m).coeff k).coeff z :=
  Iff.rfl

end HodgeAtoms
