module

public import TauCeti.RingTheory.NovikovSeries.Multiplication
public import Mathlib.RingTheory.MvPowerSeries.Basic

public section

namespace HodgeAtoms

/-- The polynomial-coefficient and finite homogeneous subrings of the same
energy-completed Novikov ring, with their membership criteria and inclusion. -/
structure CoefficientRingsData
    (M : Type*) [AddCommMonoid M] (I : Type*) [Fintype I] (K : Type*) [CommRing K]
    (energy : M →+ ℝ) (curveDegree : M →+ ℤ) (variableWeight : I → ℤ) where
  /-- The subring of series whose coefficients are polynomials. -/
  polynomial : Subring (TauCeti.NovikovSeries (MvPowerSeries I K) M energy)
  /-- The subring of finite sums of weighted homogeneous polynomial-coefficient series. -/
  finiteHomogeneous : Subring (TauCeti.NovikovSeries (MvPowerSeries I K) M energy)
  /-- Membership in the polynomial-coefficient subring is tested at each curve class. -/
  polynomial_mem_iff (a : TauCeti.NovikovSeries (MvPowerSeries I K) M energy) :
    a ∈ polynomial ↔ ∀ β, a.coeff β ∈
      (MvPolynomial.coeToMvPowerSeries.ringHom : MvPolynomial I K →+* MvPowerSeries I K).range
  /-- Membership in the finite homogeneous subring is witnessed by a finite sum, with
  polynomial coefficients and a single total weight for each summand. -/
  finiteHomogeneous_mem_iff (a : TauCeti.NovikovSeries (MvPowerSeries I K) M energy) :
    a ∈ finiteHomogeneous ↔
      ∃ (n : ℕ) (summand : Fin n → TauCeti.NovikovSeries (MvPowerSeries I K) M energy)
        (weight : Fin n → ℤ),
        (∀ j,
          (∀ β, (summand j).coeff β ∈
            (MvPolynomial.coeToMvPowerSeries.ringHom :
              MvPolynomial I K →+* MvPowerSeries I K).range) ∧
          (∀ β (J : I →₀ ℕ), MvPowerSeries.coeff J ((summand j).coeff β) ≠ 0 →
            curveDegree β + J.sum (fun v n => (n : ℤ) * variableWeight v) = weight j)) ∧
        a = ∑ j, summand j
  /-- The finite homogeneous subring is contained in the polynomial-coefficient subring. -/
  finiteHomogeneous_le_polynomial : finiteHomogeneous ≤ polynomial

end HodgeAtoms
