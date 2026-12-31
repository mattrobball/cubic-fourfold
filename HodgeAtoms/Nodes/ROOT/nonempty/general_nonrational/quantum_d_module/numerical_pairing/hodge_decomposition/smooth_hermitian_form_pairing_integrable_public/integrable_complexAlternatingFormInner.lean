module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Geometry.Manifold.VectorField.Pullback
public import TauCeti.Geometry.Manifold.Complex.Orientation
import TauCeti.Geometry.Manifold.DifferentialForm.MapCoeff
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.hodge_decomposition.smoothFormL2Integral_public.complexAlternatingFormInner
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.hodge_decomposition.smooth_hermitian_form_pairing_integrable

@[expose] public section

open Bundle MeasureTheory
open scoped Manifold ContDiff TensorProduct TauCeti.ComplexManifold

namespace HodgeAtoms


universe u v

section ContinuousPairing

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type v} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
variable (g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E
    (fun x : X => TangentSpace 𝓘(ℝ, E) x))


end ContinuousPairing

section IntegrablePairing

variable {E X : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ω X]
  [T2Space X] [SecondCountableTopology X] [CompactSpace X]

variable (g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E
    (fun x : X => TangentSpace 𝓘(ℝ, E) x))

attribute [local instance] borel

/-- The pointwise Hermitian form of smooth forms is integrable against Riemannian volume. -/
@[blueprint "smooth_hermitian_form_pairing_integrable"]
theorem integrable_complexAlternatingFormInner (k : ℕ) (α β : TauCeti.SmoothForm 𝓘(ℝ, E) X ℂ k) :
    letI : BorelSpace X := BorelSpace.mk rfl
    letI : RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ, E) x) :=
      ⟨g.toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle E (fun x : X => TangentSpace 𝓘(ℝ, E) x) :=
      ⟨⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩⟩
    Integrable (fun x => complexAlternatingFormInner k (α.1 x) (β.1 x))
      (TauCeti.riemannianVolume 𝓘(ℝ, E) X) :=
  letI : BorelSpace X := BorelSpace.mk rfl
  (continuous_complexAlternatingFormInner g k α β).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

end IntegrablePairing

end HodgeAtoms
