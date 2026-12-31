module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.RingTheory.LaurentSeries

public section

namespace HodgeAtoms.Nodes.Concepts

/-- The subring of a Laurent-series coefficient ring consisting of series with no
negative powers of z, preserved by the specified inverse. For any ring `R`, this is
the subring of formal Laurent series `LaurentSeries R` whose coefficients at negative
powers vanish, given natively as the range of the canonical embedding of formal power
series `PowerSeries R` into `LaurentSeries R`. -/
@[blueprint "change.65224e9d7cf876fce62ef729"]
noncomputable def nonnegativeZCoefficientSubring (R : Type*) [Ring R] :
    Subring (LaurentSeries R) :=
  (HahnSeries.ofPowerSeries ℤ R).range

end HodgeAtoms.Nodes.Concepts
