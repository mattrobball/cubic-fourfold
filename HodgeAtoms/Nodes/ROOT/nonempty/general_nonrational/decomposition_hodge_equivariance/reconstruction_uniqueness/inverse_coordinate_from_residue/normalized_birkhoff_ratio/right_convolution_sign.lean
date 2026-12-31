module
public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.RingTheory.SuperMvPowerSeries.Basic
public import Mathlib.Basic.Complex.Basic
import HodgeAtoms.Nodes.«def».iritani.novikov_super_inverse.graded
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.descendant_ratio_unit_expansion.unit_column

public section
namespace HodgeAtoms
open TauCeti

/-- Moving the input bulk variables past the intermediate basis vector
converts the left convolution sign to the right matrix multiplication sign. -/
theorem descendant_signed_convolution_factor {J : Type} [LinearOrder J] [Fintype J]
    (p : J → ZMod 2) (m u : J →₀ ℕ) (i r : ℕ) (hs : OddSquarefree p (m + u))
    (hpar : (oddDegree p m : ZMod 2) = i + (r : ZMod 2)) :
    (-1 : ℂ) ^ koszulExponent p u m * (-1 : ℂ) ^ (oddDegree p u * r) =
      (-1 : ℂ) ^ koszulExponent p m u * (-1 : ℂ) ^ (oddDegree p u * i) := by
  rw [← pow_add, ← pow_add]
  apply neg_one_pow_eq_of_modEq_two
  apply (ZMod.natCast_eq_natCast_iff' _ _ 2).mp
  have hc := congrArg (fun n : ℕ => (n : ZMod 2)) (koszulExponent_add_swap p hs)
  simp only [Nat.cast_add, Nat.cast_mul, hpar] at hc ⊢
  have htwo (x : ZMod 2) : x + x = 0 := by
    rw [← two_mul, show (2 : ZMod 2) = 0 by decide, zero_mul]
  apply add_left_cancel (a := (koszulExponent p m u : ZMod 2))
  rw [← add_assoc, hc, ← add_assoc _ _ (_ * (i : ZMod 2)), htwo, zero_add,
    add_mul, add_assoc, mul_comm (r : ZMod 2), htwo, add_zero, mul_comm]
end HodgeAtoms
