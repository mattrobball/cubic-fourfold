module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.super_monomials
import all HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.super_monomials

public section

namespace HodgeAtoms

open scoped Classical in
/-- Unfolding equation for `superMonomial` over a general ring. -/
theorem superMonomial_def_ring {I R : Type*} [LinearOrder I] [Ring R] (x : I → R) (P : I →₀ ℕ) :
    superMonomial x P = ((P.toMultiset.sort (· ≤ ·)).map x).prod := by
  rfl

end HodgeAtoms
