module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.RingTheory.PowerSeries.Exp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_divisor_formal_matching.bernoulli_correction_series

public section

/-- The formal stationary normal factor obtained from Stirling's expansion:
`exp(-Bcal(X))`, where `Bcal(X) = ∑_{m ≥ 1} B_(2m)/(2m(2m-1)) X^(2m-1)` is
the existing Bernoulli correction series. Equivalently, for `X = z/varrho`, its
formal logarithm has terms `-B_n/(n(n-1)) (z/varrho)^(n-1)`; odd Bernoulli
numbers beyond `B₁` vanish. This is a formal power series, with no analytic
convergence claim. -/
@[blueprint "change.87d781d5b25ca2f6953084be"]
noncomputable def bernoulliStirlingStationaryExpansion : PowerSeries ℚ :=
  PowerSeries.subst (-bernoulliCorrectionSeries) (PowerSeries.exp ℚ)

end
