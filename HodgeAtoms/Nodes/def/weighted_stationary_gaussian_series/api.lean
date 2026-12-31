module

public import HodgeAtoms.Nodes.«def».weighted_stationary_gaussian_series
public import HodgeAtoms.Nodes.Concepts.BernoulliStirlingStationaryExpansion
public import HodgeAtoms.Nodes.«def».formal_gaussian_stationary_moments
import Mathlib.Tactic.Ring
import all HodgeAtoms.Nodes.«def».weighted_stationary_gaussian_series

public section

namespace HodgeAtoms

/-- The defining formula of the weighted stationary Gaussian series: a monomial normalization
by the order of the input times the power series whose coefficients are the Gaussian moment sums
of the integrand. -/
theorem weightedStationaryGaussianSeries_eq
    {R ι : Type*} [CommRing R] [Algebra ℚ R] [Fintype ι]
    (w : ι → ℚˣ) (roots : ι → R) (hc : (∑ i, (w i : ℚ)) ≠ 0)
    (z : Rˣ) (f : LaurentSeries R) :
    weightedStationaryGaussianSeries w roots hc z f =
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
      HahnSeries.single (2 * m) (algebraMap ℚ R (c ^ m)) *
        HahnSeries.ofPowerSeries ℤ R result := by
  unfold weightedStationaryGaussianSeries
  rfl

/-- The normal factor in the defining formula of the weighted stationary Gaussian series. -/
noncomputable def weightedStationaryNormalFactor {R ι : Type*} [CommRing R] [Algebra ℚ R]
    [Fintype ι] (w : ι → ℚˣ) (roots : ι → R) (z : Rˣ) : PowerSeries R :=
  ∏ i,
    let aInv := PowerSeries.C (algebraMap ℚ R (↑((w i)⁻¹) : ℚ)) * PowerSeries.X
    let y := PowerSeries.C (roots i) * aInv
    let rootPhase := PowerSeries.C (-(roots i) * ↑(z⁻¹ : Rˣ)) * PowerSeries.subst y
      (PowerSeries.mk fun k : ℕ =>
        if k = 0 then (0 : ℚ) else (-1 : ℚ) ^ (k + 1) / ((k : ℚ) * (k + 1 : ℕ)))
    PowerSeries.subst rootPhase (PowerSeries.exp R) *
      PowerSeries.subst y (PowerSeries.binomialSeries R (-1 / 2 : ℚ)) *
      PowerSeries.subst (PowerSeries.C (z : R) * aInv * PowerSeries.invOfUnit (1 + y) 1)
        bernoulliStirlingStationaryExpansion

theorem weightedStationaryNormalFactor_eq {R ι : Type*} [CommRing R] [Algebra ℚ R]
    [Fintype ι] (w : ι → ℚˣ) (roots : ι → R) (z : Rˣ) :
    weightedStationaryNormalFactor w roots z =
  ∏ i,
    let aInv := PowerSeries.C (algebraMap ℚ R (↑((w i)⁻¹) : ℚ)) * PowerSeries.X
    let y := PowerSeries.C (roots i) * aInv
    let rootPhase := PowerSeries.C (-(roots i) * ↑(z⁻¹ : Rˣ)) * PowerSeries.subst y
      (PowerSeries.mk fun k : ℕ =>
        if k = 0 then (0 : ℚ) else (-1 : ℚ) ^ (k + 1) / ((k : ℚ) * (k + 1 : ℕ)))
    PowerSeries.subst rootPhase (PowerSeries.exp R) *
      PowerSeries.subst y (PowerSeries.binomialSeries R (-1 / 2 : ℚ)) *
      PowerSeries.subst (PowerSeries.C (z : R) * aInv * PowerSeries.invOfUnit (1 + y) 1)
        bernoulliStirlingStationaryExpansion := by
  unfold weightedStationaryNormalFactor
  rfl

/-- The integrand in the defining formula of the weighted stationary Gaussian series, with the
weight sum `c`, the number of roots `q`, the root sum `ρs`, the normal factor `NF`, the
normalization exponent `M` and the power-series part `P` as parameters. -/
noncomputable def weightedStationaryIntegrand {R : Type*} [CommRing R] [Algebra ℚ R]
    (c q : ℚ) (ρs : R) (z : Rˣ) (NF : PowerSeries R) (M : ℤ) (P : PowerSeries R) :
    PowerSeries (Polynomial R) :=
  PowerSeries.subst (PowerSeries.C (Polynomial.C (-(↑(z⁻¹ : Rˣ) : R))) *
      (PowerSeries.mk fun k =>
        if k = 0 then 0 else
          Polynomial.monomial (k + 2) (algebraMap ℚ R
            (((k + 1 : ℕ) : ℚ) / ((k + 2).factorial : ℚ)))))
      (PowerSeries.exp (Polynomial R)) *
    PowerSeries.rescale (Polynomial.C (algebraMap ℚ R (1 - q / 2 - (M : ℚ)) -
      ρs * ↑(z⁻¹ : Rˣ)) * Polynomial.X) (PowerSeries.exp (Polynomial R)) *
    PowerSeries.subst (PowerSeries.C (Polynomial.C (algebraMap ℚ R c)) * PowerSeries.X ^ 2 *
        PowerSeries.rescale (-Polynomial.X) (PowerSeries.exp (Polynomial R))) (NF * P)

theorem weightedStationaryIntegrand_eq {R : Type*} [CommRing R] [Algebra ℚ R]
    (c q : ℚ) (ρs : R) (z : Rˣ) (NF : PowerSeries R) (M : ℤ) (P : PowerSeries R) :
    weightedStationaryIntegrand c q ρs z NF M P =
  PowerSeries.subst (PowerSeries.C (Polynomial.C (-(↑(z⁻¹ : Rˣ) : R))) *
      (PowerSeries.mk fun k =>
        if k = 0 then 0 else
          Polynomial.monomial (k + 2) (algebraMap ℚ R
            (((k + 1 : ℕ) : ℚ) / ((k + 2).factorial : ℚ)))))
      (PowerSeries.exp (Polynomial R)) *
    PowerSeries.rescale (Polynomial.C (algebraMap ℚ R (1 - q / 2 - (M : ℚ)) -
      ρs * ↑(z⁻¹ : Rˣ)) * Polynomial.X) (PowerSeries.exp (Polynomial R)) *
    PowerSeries.subst (PowerSeries.C (Polynomial.C (algebraMap ℚ R c)) * PowerSeries.X ^ 2 *
        PowerSeries.rescale (-Polynomial.X) (PowerSeries.exp (Polynomial R))) (NF * P) := by
  unfold weightedStationaryIntegrand
  rfl

/-- Lowering the normalization exponent by one multiplies the integrand by `e^(u t)`. -/
theorem weightedStationaryNormalFactor_unit_eq {R : Type*} [CommRing R] [Algebra ℚ R]
    (w : ℚˣ) (ρ : R) (z : Rˣ) :
    weightedStationaryNormalFactor (fun _ : Unit => w) (fun _ => ρ) z =
      let aInv : PowerSeries R :=
        PowerSeries.C (algebraMap ℚ R (↑(w⁻¹) : ℚ)) * PowerSeries.X
      let y : PowerSeries R := PowerSeries.C ρ * aInv
      let rootPhase : PowerSeries R :=
        PowerSeries.C (-ρ * ↑(z⁻¹ : Rˣ)) *
          PowerSeries.subst y (PowerSeries.mk fun k : ℕ =>
            if k = 0 then (0 : ℚ) else (-1 : ℚ) ^ (k + 1) / ((k : ℚ) * (k + 1 : ℕ)))
      PowerSeries.subst rootPhase (PowerSeries.exp R) *
        PowerSeries.subst y (PowerSeries.binomialSeries R (-1 / 2 : ℚ)) *
        PowerSeries.subst
          (PowerSeries.C (z : R) * aInv * PowerSeries.invOfUnit (1 + y) 1)
          bernoulliStirlingStationaryExpansion := by
  rw [weightedStationaryNormalFactor_eq]
  simp [Finset.univ_unique]

theorem weightedStationaryIntegrand_shift {R : Type*} [CommRing R] [Algebra ℚ R]
    (c q : ℚ) (ρs : R) (z : Rˣ) (NF : PowerSeries R) (M : ℤ) (P : PowerSeries R) :
    PowerSeries.rescale Polynomial.X (PowerSeries.exp (Polynomial R)) *
        weightedStationaryIntegrand c q ρs z NF M P =
      weightedStationaryIntegrand c q ρs z NF (M - 1) P := by
  have key : ∀ a b : R, a = b + 1 →
      PowerSeries.rescale Polynomial.X (PowerSeries.exp (Polynomial R)) *
          PowerSeries.rescale (Polynomial.C b * Polynomial.X) (PowerSeries.exp (Polynomial R)) =
        PowerSeries.rescale (Polynomial.C a * Polynomial.X) (PowerSeries.exp (Polynomial R)) := by
    intro a b h
    rw [PowerSeries.exp_mul_exp_eq_exp_add, h, map_add, map_one, add_mul, one_mul, add_comm]
  rw [weightedStationaryIntegrand_eq, weightedStationaryIntegrand_eq,
    show ∀ x a b d : PowerSeries (Polynomial R), x * (a * b * d) = a * (x * b) * d from
    fun _ _ _ _ => by ring, key]
  push_cast
  ring

end HodgeAtoms
