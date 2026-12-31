module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.quantum_product.poincare_basis
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.equivariance_clause_public.blowupDecompositionComponents
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_restrictions.coefficient_equivariance.betti_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.quantum_product.poincare_basis.api

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory TauCeti.AlgebraicGeometry
open scoped DirectSum TensorProduct

namespace HodgeAtoms

/-- The complex basis attached to a rational Betti basis is its image under the comparison. -/
theorem quantumPoincareBasis_fst_eq_eulerBettiComparison
    (Y : SmoothProjectiveComplexVariety) {J : Type} [Fintype J] [DecidableEq J]
    (φ : Module.Basis J ℚ
      (⨁ n : ℕ, Singular.Cohomology ℚ (TopCat.of (ComplexPoint Y.over)) n)) (i : J) :
    (quantumPoincareBasis Y φ).1 i = eulerBettiComparison Y (1 ⊗ₜ[ℚ] φ i) := by
  rw [quantumPoincareBasis_fst_apply]
  simp only [eulerBettiComparison.eq_def, LinearEquiv.trans_apply, LinearEquiv.baseChange_tmul]

end HodgeAtoms
