module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».coeffwise_inner_derivative.api
import Mathlib.Tactic.Ring

public section

namespace HodgeAtoms

/-- The combined derivation `D + x^2 d/dx` on power series with polynomial
coefficients is a derivation for finite products with prescribed logarithmic
values: if each factor satisfies the identity with logarithmic value `G i`,
then the product satisfies it with logarithmic value the sum of the `G i`. -/
@[blueprint "stationary_gaussian_translation.derivation_product"]
theorem stationaryGaussianTranslation_prod_logDerivation {R ι : Type*} [CommRing R]
    [Fintype ι] (F G : ι → PowerSeries (Polynomial R))
    (h : ∀ i, coeffwiseUDerivative (F i) +
        PowerSeries.X ^ 2 * PowerSeries.derivative (F i) = G i * F i) :
    coeffwiseUDerivative (∏ i, F i) +
        PowerSeries.X ^ 2 * PowerSeries.derivative (∏ i, F i) =
      (∑ i, G i) * ∏ i, F i := by
  classical
  have hderiv_mul : ∀ f g : PowerSeries (Polynomial R),
      PowerSeries.derivative (f * g) =
        PowerSeries.derivative f * g + f * PowerSeries.derivative g := by
    intro f g
    have hf := PowerSeries.derivativeFun_mul f g
    show PowerSeries.derivativeFun (f * g) =
      PowerSeries.derivativeFun f * g + f * PowerSeries.derivativeFun g
    rw [hf]
    simp only [smul_eq_mul]
    ring
  have hD1 : coeffwiseUDerivative (1 : PowerSeries (Polynomial R)) = 0 := by
    rw [show (1 : PowerSeries (Polynomial R)) = PowerSeries.C 1 from by simp,
      coeffwiseUDerivative_C]
    simp
  have claim : ∀ s : Finset ι,
      coeffwiseUDerivative (∏ i ∈ s, F i) +
          PowerSeries.X ^ 2 * PowerSeries.derivative (∏ i ∈ s, F i) =
        (∑ i ∈ s, G i) * ∏ i ∈ s, F i := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp [hD1]
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha]
      have hstep : coeffwiseUDerivative (F a * ∏ i ∈ s, F i) +
            PowerSeries.X ^ 2 * PowerSeries.derivative (F a * ∏ i ∈ s, F i) =
          (coeffwiseUDerivative (F a) +
            PowerSeries.X ^ 2 * PowerSeries.derivative (F a)) * ∏ i ∈ s, F i +
            F a * (coeffwiseUDerivative (∏ i ∈ s, F i) +
              PowerSeries.X ^ 2 * PowerSeries.derivative (∏ i ∈ s, F i)) := by
        rw [coeffwiseUDerivative_mul, hderiv_mul]
        ring
      rw [hstep, h a, ih]
      ring
  simpa using claim Finset.univ

end HodgeAtoms
