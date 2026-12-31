module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.DirectSum.Internal
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.tau_ceti_poincare_pairing
import HodgeAtoms.Nodes.«def».qrr_normalized_twist.geometry
public import HodgeAtoms.Nodes.«def».qrr_normalized_twist.geometry_public.CohomologyRing
import all HodgeAtoms.Nodes.«def».qrr_normalized_twist.geometry_public.CohomologyRing

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicTopology TauCeti.AlgebraicGeometry
open scoped DirectSum TensorProduct

namespace HodgeAtoms.QRR

variable (F : SmoothProjectiveComplexVariety)











theorem tauCetiPoincarePairing_dualVectors {I : Type} [Fintype I] [DecidableEq I]
    (φ : Module.Basis I ℂ (CohomologyRing F)) (i j : I) :
    tauCetiPoincarePairing (TopologicalSpace.dim F.over.left) F.over (φ j) (dualVectors F φ i) =
      if j = i then 1 else 0 := by
  rw [tauCetiPoincarePairing_eq_canonical]
  have h := LinearMap.BilinForm.apply_dualBasis_left
    (B := LinearMap.flip (canonicalPoincarePairing F).1) ((canonicalPoincarePairing F).2.flip)
    (φ.map (complexBettiToTauCeti (TopCat.of (ComplexPoint F.over))).symm) i j
  rw [LinearMap.flip_apply, Module.Basis.map_apply] at h
  refine Eq.trans ?_ h
  exact congrArg _ (LinearEquiv.symm_apply_apply _ _)

end HodgeAtoms.QRR
