module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_flow.diagonal_pairing
public import HodgeAtoms.Nodes.«def».qrr_flow.koszul_split
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.correlator_perm
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.ordinary_fs_inputs_exist
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.change_coeff
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.rational_integration
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.cohomology_parity
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_fundamental_equivariance.descendant_correlator_hodge_invariance.descendant_correlators.perm
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.rational_structure.pairing_compatibility
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.rational_integration_eq_mixed_kronecker
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.tau_ceti_poincare_pairing.api
public noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicTopology
open scoped DirectSum
namespace HodgeAtoms
open QRR

theorem qrrFlowGRRComplexTrace (Y : SmoothProjectiveComplexVariety)
    (v u : OrdinaryCohomologyRing (ComplexPoint Y.over) ℚ) :
    let TY : TopCat.{0} := TopCat.of (ComplexPoint Y.over)
    let H : ℕ → Type := fun r =>
      ↥(TY.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) r)
    let N := TopologicalSpace.dim Y.over.left
    letI : SmoothOfRelativeDimension N Y.over.hom :=
      inferInstanceAs (SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left) Y.over.hom)
    let eQ : ∀ j, H j ≃ₗ[ℚ] AlgebraicTopology.Singular.Cohomology ℚ TY j := fun j =>
      ((Iso.refl _).trans
        ((HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℕ) j).mapIso
          (Classical.choose (betti_hc_cochain_comparison ℚ) TY))).toLinearEquiv
    let integral : (⨁ r : ℕ, H r) →ₗ[ℚ] ℚ :=
      (rationalIntegration N Y.over).comp (DirectSum.congrLinearEquiv eQ).toLinearMap
    let ι := DirectSum.map (rationalToComplexCohomology TY)
    cohomologyForm Y (ι v * ι u) = (integral (v * u) : ℂ) := by
  classical
  letI : SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left) Y.structureMap :=
    inferInstanceAs (SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left) Y.over.hom)
  have hcomp : (cochainModelComparison ℂ (TopCat.of (ComplexPoint Y.over))
        (2 * TopologicalSpace.dim Y.over.left)).hom
      ((DirectSum.lmap (fun n => (complexBettiCompare (TopCat.of (ComplexPoint Y.over)) n).toLinearMap)
        (DirectSum.map (rationalToComplexCohomology (TopCat.of (ComplexPoint Y.over))) (v * u)))
        (2 * TopologicalSpace.dim Y.over.left))
    = rationalToComplexCohomology (TopCat.of (ComplexPoint Y.over))
        (2 * TopologicalSpace.dim Y.over.left) ((v * u) (2 * TopologicalSpace.dim Y.over.left)) := by
    rw [DirectSum.lmap_apply, DirectSum.map_apply]
    simp [complexBettiCompare.eq_def]
  have hRat := rationalIntegration_eq_mixedKroneckerPairing Y
    (TopologicalSpace.dim Y.over.left) (v * u)
  dsimp only at hRat
  dsimp only
  rw [QRR.cohomologyForm_mul, tauCetiPoincarePairing_apply, ← rationalToComplexMap_mul,
    integration_eq_mixedKroneckerPairing, hcomp, liebermanRationalStructurePairingCompatibility]
  exact_mod_cast hRat.symm

end HodgeAtoms
