module
public import HodgeAtoms.Nodes.«def».iritani.descendant_power_series_evaluation
import all HodgeAtoms.Nodes.«def».iritani.descendant_power_series_evaluation
public noncomputable section

open AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped Classical

namespace HodgeAtoms

/-- The defining formula of `IsDescendantPowerSeriesEvaluation`. -/
theorem isDescendantPowerSeriesEvaluation_iff
    {J K Λ : Type} [Fintype J] [LinearOrder K] [AddCommGroup Λ]
    (Y : SmoothProjectiveComplexVariety)
    (b : Module.Basis J ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (degree : K → ℤ) (p : K → ZMod 2) (D : AddSubmonoid Λ) (energy : D →+ ℝ)
    (exponent : effectiveNumericalCurveClasses Y.structureMap → Λ × ℤ)
    (character : effectiveNumericalCurveClasses Y.structureMap → ℂ)
    (u : J → TauCeti.NovikovSeries
      (TauCeti.SuperMvPowerSeries p (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ)))
      D energy)
    (M : Matrix J J (TauCeti.NovikovSeries
      (TauCeti.SuperMvPowerSeries p
        (AlgHom.id (PowerSeries (LaurentSeries ℂ)) (PowerSeries (LaurentSeries ℂ))))
      D energy)) :
    IsDescendantPowerSeriesEvaluation Y b degree p D energy exponent character u M ↔
      IsDescendantCoefficientFamily Y b degree p D energy exponent character u
        fun i j d m k z => if z ≤ 0 then
          (PowerSeries.coeff (-z).toNat (((M i j).coeff d).coeff m)).coeff k else 0 :=
  Iff.rfl

end HodgeAtoms
