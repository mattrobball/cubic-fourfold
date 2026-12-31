module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Polynomial.Taylor

public section

namespace HodgeAtoms

/-- Substituting `X - c` for `X` in a polynomial over a commutative ring keeps
a unit leading coefficient a unit: the substitution is the Taylor shift by
`-c`, which preserves the leading coefficient. -/
theorem isUnit_leadingCoeff_comp_X_sub_C {K : Type*} [CommRing K] (s : Polynomial K) (c : K)
    (h : IsUnit s.leadingCoeff) :
    IsUnit (s.comp (Polynomial.X - Polynomial.C c)).leadingCoeff := by
  have hcomp : s.comp (Polynomial.X - Polynomial.C c) = Polynomial.taylor (-c) s := by
    rw [Polynomial.taylor_apply, sub_eq_add_neg, map_neg]
  rw [hcomp, Polynomial.leadingCoeff_taylor]
  exact h

/-- Mapping coefficients along a ring homomorphism commutes with forming
`X - c`. -/
theorem map_X_sub_C {R S : Type*} [Ring R] [Ring S] (f : R →+* S) (c : R) :
    (Polynomial.X - Polynomial.C c).map f = Polynomial.X - Polynomial.C (f c) := by
  ext k
  simp [Polynomial.coeff_map]

end HodgeAtoms
