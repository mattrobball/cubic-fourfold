module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_normalized_twist.twist_class
public section
namespace HodgeAtoms.QRR

/-- The twisting parameter is the scalar extension of the rational
weight used by the Chow flow, with no constant term. -/
theorem twistParameter_rational (α : ℤ) (k : ℕ) :
    twistParameter α k = if k = 0 then 0 else
      (((-1 : ℚ)^k * ((k-1).factorial : ℚ) * (α : ℚ)⁻¹ ^ k : ℚ) : ℂ) := by
  rw [twistParameter.eq_def]
  simp only [Rat.cast_mul, Rat.cast_pow, Rat.cast_neg, Rat.cast_one, Rat.cast_natCast,
    Rat.cast_inv, Rat.cast_intCast, inv_pow]

end HodgeAtoms.QRR
