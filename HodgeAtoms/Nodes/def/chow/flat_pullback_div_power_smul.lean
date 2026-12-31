module
public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.AlgebraicCycle.Principal
public import TauCeti.AlgebraicGeometry.Chow.Basic
public section

open AlgebraicGeometry Order TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Chow

universe u

namespace HodgeAtoms.Chow

/-- Mapping the divisor of a power by the algebraic cycle map, weighted by height on source and
target, multiplies the image of the principal cycle by the exponent. -/
@[blueprint "flat_pullback_div_power_smul"]
theorem cyclesPushforward_div_pow_smul {T X : Scheme.{u}} [IsIntegral T]
    [IsLocallyNoetherian T] (i : T ⟶ X) [IsClosedImmersion i] (φ : T.functionFieldˣ)
    (m : ℕ) :
    AlgebraicCycle.map i height height (AlgebraicCycle.div (φ ^ m)) =
      (m : ℤ) • AlgebraicCycle.map i height height (AlgebraicCycle.div φ) := by
  induction m with
  | zero =>
    rw [pow_zero, AlgebraicCycle.div_one, Nat.cast_zero, zero_smul]
    have h := AlgebraicCycle.map_add i height height (0 : AlgebraicCycle T ℤ) 0
    simpa using h
  | succ m ih =>
    rw [pow_succ, AlgebraicCycle.div_mul, AlgebraicCycle.map_add, ih, Nat.cast_succ,
      add_smul, one_smul]

end HodgeAtoms.Chow
