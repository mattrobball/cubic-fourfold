module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_series_finiteness.equivariant_genus_zero_j_function

public section

namespace HodgeAtoms

/-- At the even unit there is no sign for moving bulk coordinates across
the first insertion. This identifies every coefficient, including the origin. -/
@[blueprint "fundamental_solution_unit_eq_j"]
theorem fundamentalSolutionUnitEqJ {A H D I : Type*} [CommRing A] [Algebra ℚ A]
    [AddCommGroup H] [Module A H] [Zero D] [LinearOrder I]
    (pairing : H ≃ₗ[A] Module.Dual A H) (unit : H) (bulk : I → H) (odd : I → Bool)
    (correlator : D → ℕ → List H → Module.Dual A H) (d : D) (m : I →₀ ℕ) (j : ℕ) :
    genusZeroFundamentalSolution pairing bulk odd correlator unit false d m j =
      equivariantGenusZeroJFunction pairing unit bulk odd correlator d m j := by
  cases j <;> simp [genusZeroFundamentalSolution, equivariantGenusZeroJFunction]

end HodgeAtoms
