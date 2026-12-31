module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.RingTheory.PowerSeries.Binomial
public import Mathlib.RingTheory.PowerSeries.Substitution
import HodgeAtoms.Nodes.Concepts.BernoulliStirlingStationaryExpansion
import HodgeAtoms.Nodes.«def».formal_gaussian_stationary_moments

public section

namespace HodgeAtoms

/-- The Gaussian part of Iritani's formal stationary expansion for a list of
weighted normal roots, in the parameter t with t² = 1/(c λ₀). -/
@[blueprint "weighted_stationary_gaussian_series"]
noncomputable def weightedStationaryGaussianSeries
    {R ι : Type*} [CommRing R] [Algebra ℚ R] [Fintype ι]
    (w : ι → ℚˣ) (roots : ι → R) (_hc : (∑ i, (w i : ℚ)) ≠ 0)
    (z : Rˣ) (f : LaurentSeries R) : LaurentSeries R := by
  let c := ∑ i, (w i : ℚ)
  let m := f.order
  let x : PowerSeries R := PowerSeries.X
  let zInv : R := ↑(z⁻¹ : Rˣ)
  -- ((1 + y) log(1 + y) - y) / y starts with y / 2.
  let logRemainder : PowerSeries ℚ := PowerSeries.mk fun k =>
    if k = 0 then 0 else (-1 : ℚ) ^ (k + 1) / ((k : ℚ) * (k + 1 : ℕ))
  let halfPower := PowerSeries.binomialSeries R (-1 / 2 : ℚ)
  let stirling : PowerSeries R → PowerSeries R :=
    fun a => PowerSeries.subst a bernoulliStirlingStationaryExpansion
  let normalFactor : PowerSeries R := ∏ i,
    let aInv := PowerSeries.C (algebraMap ℚ R (↑((w i)⁻¹) : ℚ)) * x
    let y := PowerSeries.C (roots i) * aInv
    let rootPhase := PowerSeries.C (-(roots i) * zInv) * PowerSeries.subst y logRemainder
    PowerSeries.subst rootPhase (PowerSeries.exp R) *
      PowerSeries.subst y halfPower *
      stirling (PowerSeries.C (z : R) * aInv * PowerSeries.invOfUnit (1 + y) 1)
  let u : Polynomial R := Polynomial.X
  let exp := PowerSeries.exp (Polynomial R)
  let inverseCoordinate : PowerSeries (Polynomial R) :=
    PowerSeries.C (Polynomial.C (algebraMap ℚ R c)) * PowerSeries.X ^ 2 *
      PowerSeries.rescale (-u) exp
  let phase : PowerSeries (Polynomial R) := PowerSeries.mk fun k =>
    if k = 0 then 0 else
      Polynomial.monomial (k + 2) (algebraMap ℚ R
        (((k + 1 : ℕ) : ℚ) / ((k + 2).factorial : ℚ)))
  let exponent := algebraMap ℚ R (1 - (Fintype.card ι : ℚ) / 2 - (m : ℚ)) -
    (∑ i, roots i) * zInv
  let integrand : PowerSeries (Polynomial R) :=
    PowerSeries.subst (PowerSeries.C (Polynomial.C (-zInv)) * phase) exp *
      PowerSeries.rescale (Polynomial.C exponent * u) exp *
      PowerSeries.subst inverseCoordinate (normalFactor * f.powerSeriesPart)
  let result : PowerSeries R := PowerSeries.mk fun k =>
    let p := PowerSeries.coeff k integrand
    let moments := formalGaussianStationaryMoments p.toPowerSeries
    ∑ n ∈ Finset.range (p.natDegree / 2 + 1),
      PowerSeries.coeff n moments * (z : R) ^ n
  exact HahnSeries.single (2 * m) (algebraMap ℚ R (c ^ m)) *
    HahnSeries.ofPowerSeries ℤ R result

end HodgeAtoms
