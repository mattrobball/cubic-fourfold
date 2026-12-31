module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.tau_ceti_poincare_pairing
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.tau_ceti_poincare_pairing
public section

open CategoryTheory AlgebraicGeometry AlgebraicTopology.Singular
open scoped DirectSum Manifold ContDiff

namespace HodgeAtoms

/-- The apply rule for `tauCetiPoincarePairing`. -/
@[blueprint "HodgeAtoms.tauCetiPoincarePairing_apply"]
theorem tauCetiPoincarePairing_apply (N : ℕ)
    (Y : Over (Spec (CommRingCat.of ℂ)))
    [SmoothOfRelativeDimension N Y.hom]
    [IsProjective Y.hom] [ConnectedSpace Y.left]
    (u w : DirectSum ℕ (fun k =>
      (TopCat.of (ComplexPoint Y)).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k)) :
    tauCetiPoincarePairing N Y u w =
      integration N Y
        (DirectSum.lmap (fun n => (complexBettiCompare (TopCat.of (ComplexPoint Y)) n).toLinearMap)
          (u * w)) := by
  rfl

end HodgeAtoms
