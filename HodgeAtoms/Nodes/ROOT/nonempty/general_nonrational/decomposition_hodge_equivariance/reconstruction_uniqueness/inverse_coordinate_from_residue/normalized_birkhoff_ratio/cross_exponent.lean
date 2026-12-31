module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.koszul
public import TauCeti.RingTheory.SuperMvPowerSeries.Basic
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.koszul.api

public section
namespace HodgeAtoms
open TauCeti

/-- Sorting the two Fourier words counts the same crossings as the signed series product. -/
theorem bulkCrossExp_eq_koszulExponent {J : Type} [LinearOrder J] (θ : J → ℤ)
    (p : J → ZMod 2) (hp : ∀ a, Odd (θ a) ↔ p a = 1) (u m : J →₀ ℕ) :
    bulkCrossExp θ u m = koszulExponent p u m := by
  rw [bulkCrossExp_def, koszulExponent_apply]
  refine Finsupp.sum_congr fun j _ => ?_
  simp only [Finsupp.sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [hp, and_assoc, and_left_comm, and_comm]
  split <;> simp [mul_comm]
end HodgeAtoms
