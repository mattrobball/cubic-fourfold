module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.quantum_product.poincare_basis
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.quantum_product.poincare_basis.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_operator.restricted_product.complex_betti_transport_public.complexBettiToTauCeti
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_product_hodge_equivariance.bulk_correlator_insertion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.complexify
public import HodgeAtoms.Nodes.def.ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.euler_betti_naturality

public section
open AlgebraicGeometry AlgebraicTopology CategoryTheory
open scoped DirectSum TensorProduct Classical

namespace HodgeAtoms

/-- The ordinary solution's complex columns are both the bulk insertions and
the transported quantum Poincaré basis. -/
theorem quantumPoincareBasis_fundamentalSolution
    (Y : SmoothProjectiveComplexVariety) {J : Type} [Fintype J] [DecidableEq J]
    (φ : Module.Basis J ℚ
      (⨁ n : ℕ, Singular.Cohomology ℚ (TopCat.of (ComplexPoint Y.over)) n)) (j : J) :
    let T := TopCat.of (ComplexPoint Y.over)
    let b := DirectSum.map (rationalToComplexCohomology T)
      (DirectSum.congrLinearEquiv (fun n =>
        (cochainModelComparison ℚ T n).symm.toLinearEquiv.symm) (φ j))
    b = bulkCorrelatorInsertion Y φ j ∧
      b = complexBettiToTauCeti T ((quantumPoincareBasis Y φ).1 j) := by
  intro T b
  have hb : b = eulerBettiRationalPhi Y (φ j) := by
    refine DFinsupp.ext fun n => ?_
    unfold b
    rw [DirectSum.map_apply, DirectSum.coe_congrLinearEquiv, DirectSum.lmap_apply,
      eulerBettiRationalPhi_apply]
    rfl
  have he : (quantumPoincareBasis Y φ).1 j =
      eulerBettiComparison Y ((1 : ℂ) ⊗ₜ[ℚ] φ j) := by
    rw [quantumPoincareBasis_fst_apply]
    simp only [eulerBettiComparison.eq_def, LinearEquiv.trans_apply,
      LinearEquiv.baseChange_tmul]
  rw [hb, he, ← complexBettiToTauCeti_eulerBettiComparison_one_tmul_phi]
  exact ⟨complexBettiToTauCeti_eulerBettiComparison_one_tmul Y φ j, rfl⟩

end HodgeAtoms
