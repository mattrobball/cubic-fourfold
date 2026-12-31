module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.ordinary_j_displacement
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.ordinary_j_displacement

public section

open CategoryTheory AlgebraicGeometry AlgebraicTopology TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module
open scoped DirectSum

namespace HodgeAtoms.QRR

/-- Unfolding equation for `ordinaryJFunction_jet`: its `(k, b)` entry is the `(k : ℤ), b`
coordinate of the input loop `t`. -/
theorem ordinaryJFunction_jet_apply
    (F : SmoothProjectiveComplexVariety)
    (𝒜 : InvertibleSheaf F.over.left) (h𝒜 : IsAmple F.over.left 𝒜)
    {J : Type} [LinearOrder J] (pos : J → ℕ) (hpos : StrictMono pos) (degx : J → ℤ)
    {L : ℕ} [NeZero L]
    (φ : Module.Basis (Fin L) ℂ (CohomologyRing F)) (deg : Fin L → ℕ)
    (hφ : ∀ i, φ i ∈ DirectSum.summand ℂ (cohomologyPart F) (deg i))
    (t : (qrrAdmissibleCompletion F 𝒜 h𝒜 pos hpos degx).admissibleInputs)
    (k : ℕ) (b : Fin L) :
    ordinaryJFunction_jet F 𝒜 h𝒜 pos hpos degx φ deg hφ t k b =
      qrrLoopCoeffFamily F 𝒜 pos degx φ deg hφ t.1 (k : ℤ) b := by
  rfl

end HodgeAtoms.QRR
