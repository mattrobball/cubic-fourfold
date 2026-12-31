module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.Basic
public import TauCeti.Geometry.Manifold.Instances.Projectivization
public import TauCeti.Topology.ComplexProjectiveSpace.Projectivization
import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.Projectivization

public section

open Filter Set TauCeti
open scoped Manifold ContDiff LinearAlgebra.Projectivization Topology

namespace HodgeAtoms

/-- The line spanned by a sphere-quotient point gives the analytic identification of the
two projective-space realizations. -/
@[blueprint "ROOT.nonempty.general_nonrational.cubic_cohomology.complex_points_kahler.projectivization_holomorphic"]
theorem complexPointsKahler_projectivizationHolomorphic (n : ℕ) :
    let e := ComplexProjectiveSpace.homeomorphProjectivization n
    ContMDiff 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) ω e ∧
      ContMDiff 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) ω e.symm :=
  ⟨TauCeti.ComplexProjectiveSpace.contMDiff_homeomorphProjectivization (n := n) ω,
    TauCeti.ComplexProjectiveSpace.contMDiff_homeomorphProjectivization_symm (n := n) ω⟩

end HodgeAtoms
