module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.descendant_coefficient_family
public import Mathlib.RingTheory.PowerSeries.Basic

public noncomputable section

open AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped Classical

namespace HodgeAtoms

/-- The matrix `M`, with entries in the Novikov ring over signed bulk power series over
`PowerSeries (LaurentSeries ℂ)`, is the matrix of the ordinary descendant fundamental solution at
`u`. The variable of the power series is `z⁻¹`: the coefficient of `z ^ (-n)` is the `n`-th power
series coefficient and positive powers of `z` do not occur. For every power of `z` the exponents of
the Laurent variable are bounded below, but not uniformly in the power of `z`; the solution of a
blowup needs this, because the multiples of an exceptional line have unbounded negative exponents. -/
@[blueprint "iritani_descendant_power_series_evaluation"]
def IsDescendantPowerSeriesEvaluation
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
      D energy)) : Prop :=
  IsDescendantCoefficientFamily Y b degree p D energy exponent character u
    fun i j d m k z => if z ≤ 0 then
      (PowerSeries.coeff (-z).toNat (((M i j).coeff d).coeff m)).coeff k else 0

end HodgeAtoms
