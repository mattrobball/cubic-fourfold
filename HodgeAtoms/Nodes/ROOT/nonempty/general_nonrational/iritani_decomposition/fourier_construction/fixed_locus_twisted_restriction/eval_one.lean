module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Data.Complex.Basic

public section

namespace HodgeAtoms

/-- Evaluation of polynomials at one is multiplicative over any ring. -/
@[blueprint "HodgeAtoms.polynomial_eval_one_mul"]
theorem polynomial_eval_one_mul {H : Type*} [Ring H] (p q : Polynomial H) :
    (p * q).eval 1 = p.eval 1 * q.eval 1 :=
  map_mul (Polynomial.eval₂RingHom' (RingHom.id H) 1 fun a => Commute.one_right a) p q

/-- A polynomial with rescaled variable, multiplied by a multiple of the variable, has at one the
corresponding multiple of the value of the polynomial at the scale. -/
@[blueprint "HodgeAtoms.polynomial_eval_one_scaled"]
theorem polynomial_eval_one_scaled {H : Type*} [Ring H] [Algebra ℂ H] (p : Polynomial H) (c d : ℂ) :
    (Polynomial.C (algebraMap ℂ H d) * Polynomial.X *
      p.comp (Polynomial.C (algebraMap ℂ H c) * Polynomial.X)).eval 1 =
      d • p.eval (algebraMap ℂ H c) := by
  let σ : Polynomial H →+* H :=
    Polynomial.eval₂RingHom' (RingHom.id H) 1 fun a => Commute.one_right a
  have hσ (x : Polynomial H) : σ x = x.eval 1 := rfl
  have hC (a : ℂ) : (Polynomial.C (algebraMap ℂ H a) * Polynomial.X).eval 1 = algebraMap ℂ H a := by
    rw [polynomial_eval_one_mul, Polynomial.eval_C, Polynomial.eval_X, mul_one]
  have hid : σ.comp Polynomial.C = RingHom.id H := by
    ext a
    exact Polynomial.eval_C
  have hcomp : (p.comp (Polynomial.C (algebraMap ℂ H c) * Polynomial.X)).eval 1 =
      p.eval (algebraMap ℂ H c) := by
    rw [← hσ, Polynomial.comp, Polynomial.hom_eval₂, hid, hσ, hC]
    rfl
  rw [polynomial_eval_one_mul, hC, hcomp, Algebra.smul_def]

end HodgeAtoms
