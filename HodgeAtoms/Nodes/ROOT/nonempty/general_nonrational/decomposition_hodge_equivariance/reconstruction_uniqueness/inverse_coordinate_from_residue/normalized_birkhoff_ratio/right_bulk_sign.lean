module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.fourier_left_bulk_coefficient
public import TauCeti.RingTheory.SuperMvPowerSeries.Basic
public import Mathlib.Basic.Complex.Basic
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.koszul.api
import HodgeAtoms.Nodes.«def».iritani.fourier_left_bulk_coefficient.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.cross_exponent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.right_convolution_sign
import Mathlib.Tactic.Ring

public section
namespace HodgeAtoms
open TauCeti

/-- A left Fourier derivative on a homogeneous column differs from the
right derivative by a sign depending only on the variable and column. -/
theorem descendant_signed_bulk_factor {J : Type} [LinearOrder J] [Fintype J]
    (θ : J → ℤ) (p : J → ZMod 2) (hp : ∀ a, Odd (θ a) ↔ p a = 1)
    (m : J →₀ ℕ) (a : J) (i j : ℕ) (hs : OddSquarefree p (m + Finsupp.single a 1))
    (hpar : (oddDegree p (m + Finsupp.single a 1) : ZMod 2) = i + (j : ZMod 2)) :
    (fourierLeftBulkCoefficient θ a m : ℂ) *
      (-1 : ℂ) ^ (oddDegree p (m + Finsupp.single a 1) * i) =
    (-1 : ℂ) ^ (oddDegree p (Finsupp.single a 1) * (j + 1)) *
      (-1 : ℂ) ^ (oddDegree p m * i) * ((m a : ℂ) + 1) *
      (-1 : ℂ) ^ koszulExponent p m (Finsupp.single a 1) := by
  let u := Finsupp.single a 1
  have hnr : ¬ ∃ t, Odd (θ t) ∧ 1 < m t + Finsupp.single a 1 t := by
    rintro ⟨t, ht, hgt⟩
    exact not_lt.mpr ((oddSquarefree_iff.mp hs) t ((hp t).mp ht)) hgt
  have hleft : (fourierLeftBulkCoefficient θ a m : ℂ) =
      (-1 : ℂ) ^ koszulExponent p u m * ((m a : ℂ) + 1) := by
    rw [fourierLeftBulkCoefficient_of_not_repeated θ a m hnr,
      ← bulkCrossExp_eq_koszulExponent θ p hp, bulkCrossExp_single_left, bulkBeforeExp_def]
    push_cast
    <;> rfl
  have htwo (x : ZMod 2) : x + x = 0 := by
    rw [← two_mul, show (2 : ZMod 2) = 0 by decide, zero_mul]
  have hpm : (oddDegree p m : ZMod 2) = ((j + oddDegree p u : ℕ) : ZMod 2) + i := by
    rw [map_add, Nat.cast_add] at hpar
    rw [Nat.cast_add]
    calc
      _ = (oddDegree p m : ZMod 2) + oddDegree p u + oddDegree p u := by
        rw [add_assoc, htwo, add_zero]
      _ = _ := by rw [hpar]; ac_rfl
  have he := descendant_signed_convolution_factor p m u (j + oddDegree p u) i hs hpm
  have hu : oddDegree p u * (j + oddDegree p u) = oddDegree p u * (j + 1) := by
    simp only [u, oddDegree_single]
    split <;> simp
  rw [hu] at he
  rw [hleft, map_add, add_mul, pow_add]
  change _ = (-1 : ℂ) ^ (oddDegree p u * (j + 1)) * _ * _ * (-1 : ℂ) ^ koszulExponent p m u
  calc
    _ = ((-1 : ℂ) ^ koszulExponent p u m * (-1 : ℂ) ^ (oddDegree p u * i)) *
        (-1 : ℂ) ^ (oddDegree p m * i) * ((m a : ℂ) + 1) := by ac_rfl
    _ = _ := by rw [he]; ac_rfl
end HodgeAtoms
