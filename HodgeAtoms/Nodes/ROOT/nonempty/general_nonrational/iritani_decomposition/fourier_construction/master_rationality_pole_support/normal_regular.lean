module

public import HodgeAtoms.Nodes.change.borel_loop_expansion_at_infinity
public import Mathlib.Algebra.Regular.Defs
import HodgeAtoms.Nodes.change.borel_loop_expansion_at_infinity.pullback
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.borelLambda.api

public section

namespace HodgeAtoms

/-- Every polynomial in the equivariant parameter is central. -/
theorem borelLambda_aeval_commute
    (F : Type) [TopologicalSpace F] [MulAction ℂˣ F] [ContinuousSMul ℂˣ F]
    (a : Polynomial ℂ) (x : BorelCohomologyRing F ℂ) :
    Commute (Polynomial.aeval (borelLambda F ℂ) a) x := by
  let ev := Polynomial.aeval (R := ℂ) (borelLambda F ℂ)
  change ev a * x = x * ev a
  induction a using Polynomial.induction_on with
  | C c =>
    dsimp only [ev]
    rw [Polynomial.aeval_C, Algebra.commutes]
  | add a b ha hb => rw [map_add, add_mul, ha, hb, mul_add]
  | monomial n c ih =>
    rw [pow_succ, ← mul_assoc, map_mul, mul_assoc]
    have hX : ev Polynomial.X = borelLambda F ℂ := Polynomial.aeval_X _
    rw [hX, borelLambda_comm, ← mul_assoc, ih, mul_assoc]

/-- The normal class on a fixed component can have a nilpotent correction.
An equation p(λ)x = xd then iterates to p(λ)^m x = 0. -/
theorem borelLambda_aeval_sub_nilpotent_isRightRegular
    (F : Type) [TopologicalSpace F] [MulAction ℂˣ F] [ContinuousSMul ℂˣ F]
    (htriv : ∀ (t : ℂˣ) (x : F), t • x = x)
    (p : Polynomial ℂ) (hp : p ≠ 0) (d : BorelCohomologyRing F ℂ)
    (m : ℕ) (hd : d ^ m = 0) :
    IsRightRegular (Polynomial.aeval (borelLambda F ℂ) p - d) := by
  let ev := Polynomial.aeval (R := ℂ) (borelLambda F ℂ)
  have hc := borelLambda_aeval_commute F
  intro a b h
  change a * (ev p - d) = b * (ev p - d) at h
  let x := a - b
  have hx : ev p * x = x * d := by
    rw [(hc p x).eq, ← sub_eq_zero, ← mul_sub]
    exact (sub_mul a b (ev p - d)).trans (sub_eq_zero.mpr h)
  have hi (n : ℕ) : ev (p ^ n) * x = x * d ^ n := by
    induction n with
    | zero => rw [pow_zero, map_one, one_mul, pow_zero, mul_one]
    | succ n ih => rw [pow_succ, map_mul, mul_assoc, hx, ← mul_assoc, ih, pow_succ, mul_assoc]
  apply sub_eq_zero.mp
  exact borelLambda_aeval_mul_eq_zero F htriv (p ^ m) (pow_ne_zero m hp) x
    ((hi m).trans (by rw [hd, mul_zero]))

end HodgeAtoms
