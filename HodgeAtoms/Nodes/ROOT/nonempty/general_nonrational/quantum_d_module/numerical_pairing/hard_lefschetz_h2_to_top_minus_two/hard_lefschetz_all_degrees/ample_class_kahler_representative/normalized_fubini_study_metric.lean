module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Geometry.Symplectic.Manifold.Kahler
public import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.Basic
public import TauCeti.Topology.ComplexProjectiveSpace.Projectivization
public import SymplecticGeometry.Geometry.Manifold.Projectivization.FubiniStudy.Kahler

@[expose] public section

open scoped BigOperators Manifold

namespace HodgeAtoms

/-- The Fubini–Study Kähler form in the normalization with fundamental form
`(i / (2π)) ∂∂̄ log (1 + ∑ |zⱼ|²)` in homogeneous-ratio coordinates. -/
@[blueprint "normalized_fubini_study_metric"]
def IsNormalizedFubiniStudyMetric {n : ℕ}
    (G : TauCeti.SmoothTwoForm 𝓘(ℝ, Fin n → ℂ) (TauCeti.ComplexProjectiveSpace n)) : Prop :=
  TauCeti.RoughForm.mapCoeff Complex.ofRealCLM
    (G : TauCeti.RoughForm 𝓘(ℝ, Fin n → ℂ) (TauCeti.ComplexProjectiveSpace n) ℝ 2) =
    TauCeti.RoughForm.mapCoeff Complex.ofRealCLM
    (TauCeti.mpullback 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, Fin n → ℂ)
      (TauCeti.ComplexProjectiveSpace.homeomorphProjectivization n)
      (((Real.pi)⁻¹ • SymplecticGeometry.fubiniStudyForm n :
        TauCeti.SmoothTwoForm 𝓘(ℝ, Fin n → ℂ) _) :
        TauCeti.RoughForm 𝓘(ℝ, Fin n → ℂ) _ ℝ 2))

end HodgeAtoms
