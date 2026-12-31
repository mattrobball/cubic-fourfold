module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Polynomial.Monic
public import Mathlib.Data.Complex.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

public section

open scoped BigOperators

namespace HodgeAtoms

/-- If the unit variable evaluates to zero, every positive-weight monomial
vanishes when the other variables have nonpositive weights. Apply this to the
subleading coefficients of a monic polynomial. -/
@[blueprint "ROOT.nonempty.general_nonrational.initial_resultant.specialization_images.base_image.positive_weight_evaluation"]
theorem specializeGradedCharpoly
    {R K U : Type} [CommRing R] [CommRing K] [Algebra ℂ K] [Fintype U]
    (P : Polynomial R) (d : ℕ) (hmonic : P.Monic) (hdegree : P.natDegree = d)
    (specialize : R →+* K) (bulk : Option U → K) (hunit : bulk none = 0)
    (weight : U → ℤ) (hweight : ∀ u, weight u ≤ 0)
    (p : ℕ → MvPolynomial (Option U) ℂ)
    (heval : ∀ j, specialize (P.coeff j) = MvPolynomial.eval₂ (algebraMap ℂ K) bulk (p j))
    (hpositive : ∀ j < d, ∀ ex ∈ (p j).support,
      0 < 2 * (ex none : ℤ) + ∑ u, weight u * (ex (some u) : ℤ)) :
    P.map specialize = Polynomial.X ^ d := by
  classical
  apply Polynomial.ext
  intro j
  simp only [Polynomial.coeff_map, Polynomial.coeff_X_pow]
  rcases lt_trichotomy j d with hlt | heq | hgt
  · rw [ite_eq_right hlt.ne, heval, MvPolynomial.eval₂_eq]
    apply Finset.sum_eq_zero
    intro ex hex
    have hwt := hpositive j hlt ex hex
    have hsum : (∑ u, weight u * (ex (some u) : ℤ)) ≤ 0 := by
      apply Finset.sum_nonpos
      intro u _
      exact mul_nonpos_of_nonpos_of_nonneg (hweight u) (Int.natCast_nonneg _)
    have hnone : ex none ≠ 0 := by
      intro h
      rw [h, Nat.cast_zero, mul_zero, zero_add] at hwt
      exact not_lt_of_ge hsum hwt
    have hprod : (∏ u ∈ ex.support, bulk u ^ ex u) = 0 := by
      apply Finset.prod_eq_zero (i := none) (Finsupp.mem_support_iff.mpr hnone)
      rw [hunit, zero_pow hnone]
    rw [hprod, mul_zero]
  · rw [ite_eq_left heq, heq, ← hdegree, hmonic.coeff_natDegree, map_one]
  · rw [ite_eq_right hgt.ne', Polynomial.coeff_eq_zero_of_natDegree_lt (hdegree.symm ▸ hgt),
      map_zero]

end HodgeAtoms
