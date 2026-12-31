module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Algebra.Polynomial.Eval.Coeff

public section

open Polynomial

namespace HodgeAtoms.Stack

/-- A natural automorphism of rings on affine tests fixes the scalars.
It suffices to compare constants, evaluation at zero and the homotheties
of the affine line. This works over rings with nilpotents as well. -/
theorem polynomialScaleEquiv_fixed {R : Type*} [CommRing R]
    (f : R ≃+* R) (g : R[X] ≃+* R[X])
    (hc : ∀ r, g (C r) = C (f r))
    (hz : ∀ p, (g p).eval 0 = f (p.eval 0))
    (hs : ∀ r p, g (p.comp (X * C r)) = (g p).comp (X * C r))
    (r : R) : f r = r := by
  have h : X ∣ g X := by
    rw [X_dvd_iff, coeff_zero_eq_eval_zero, hz, eval_X, map_zero]
  have h' : X ∣ g.symm X := by
    rw [X_dvd_iff, coeff_zero_eq_eval_zero]
    apply f.injective
    rw [← hz, g.apply_symm_apply, eval_X, map_zero]
  obtain ⟨p, hp⟩ := h
  obtain ⟨q, hq⟩ := h'
  have unit : p.eval 0 * (g q).eval 0 = 1 := by
    have e : X * (p * g q) = X := by
      rw [← mul_assoc, ← hp, ← map_mul, ← hq, g.apply_symm_apply]
    have e' := congrArg (fun l : R[X] => l.coeff 1) e
    change (X * (p * g q)).coeff (0 + 1) = X.coeff 1 at e'
    rw [coeff_X_mul, coeff_X_one, coeff_zero_eq_eval_zero, eval_mul] at e'
    exact e'
  have he := hs r X
  rw [X_comp, map_mul, hc, hp, mul_comp, X_comp, mul_assoc, mul_assoc] at he
  have he' := congrArg (fun l : R[X] => l.coeff 1) he
  change (X * (p * C (f r))).coeff (0 + 1) =
    (X * (C r * p.comp (X * C r))).coeff (0 + 1) at he'
  rw [coeff_X_mul, coeff_X_mul, coeff_zero_eq_eval_zero, coeff_zero_eq_eval_zero,
    eval_mul, eval_mul, eval_C, eval_C, eval_comp, eval_mul, eval_X, zero_mul] at he'
  calc
    f r = (p.eval 0 * (g q).eval 0) * f r := by rw [unit, one_mul]
    _ = (p.eval 0 * f r) * (g q).eval 0 := mul_right_comm _ _ _
    _ = r := by rw [he', mul_assoc, unit, mul_one]

end HodgeAtoms.Stack
