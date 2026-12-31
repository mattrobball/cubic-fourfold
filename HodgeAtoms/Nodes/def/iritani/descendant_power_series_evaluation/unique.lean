module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.descendant_power_series_evaluation
import HodgeAtoms.Nodes.«def».iritani.descendant_power_series_evaluation.api
import HodgeAtoms.Nodes.«def».iritani.descendant_matrix_evaluation.unique

public noncomputable section

open AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped Classical

namespace HodgeAtoms

/-- The matrix of a descendant power series evaluation is determined by the target, the basis
and the parameter. -/
theorem isDescendantPowerSeriesEvaluation_unique
    {J K Λ : Type} [Fintype J] [LinearOrder K] [AddCommGroup Λ]
    (Y : SmoothProjectiveComplexVariety)
    (b : Module.Basis J ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (degree : K → ℤ) (p : K → ZMod 2) (D : AddSubmonoid Λ) (energy : D →+ ℝ)
    (exponent : effectiveNumericalCurveClasses Y.structureMap → Λ × ℤ)
    (character : effectiveNumericalCurveClasses Y.structureMap → ℂ)
    (u : J → TauCeti.NovikovSeries
      (TauCeti.SuperMvPowerSeries p (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ)))
      D energy)
    {M M' : Matrix J J (TauCeti.NovikovSeries
      (TauCeti.SuperMvPowerSeries p
        (AlgHom.id (PowerSeries (LaurentSeries ℂ)) (PowerSeries (LaurentSeries ℂ))))
      D energy)}
    (h : IsDescendantPowerSeriesEvaluation Y b degree p D energy exponent character u M)
    (h' : IsDescendantPowerSeriesEvaluation Y b degree p D energy exponent character u M') :
    M = M' := by
  have key := isDescendantCoefficientFamily_unique Y b degree p D energy exponent character u
    ((isDescendantPowerSeriesEvaluation_iff Y b degree p D energy exponent character u M).mp h)
    ((isDescendantPowerSeriesEvaluation_iff Y b degree p D energy exponent character u M').mp h')
  refine Matrix.ext fun i j => TauCeti.NovikovSeries.ext fun d => ?_
  refine TauCeti.SuperMvPowerSeries.ext (funext fun m => PowerSeries.ext fun n => ?_)
  refine HahnSeries.ext (funext fun k => ?_)
  have hn := key i j d m k (-(n : ℤ))
  rw [if_pos (by omega), if_pos (by omega), neg_neg, Int.toNat_natCast] at hn
  exact hn

end HodgeAtoms
