module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Geometry.Symplectic.Manifold.Kahler
public import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.Basic
public import Mathlib.Geometry.Manifold.Immersion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_cohomology.complex_points_kahler.projectivization_holomorphic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.hodge_decomposition.kahler_metric.immersion_pullback_kahler_metric.native_kahler_pullback
import SymplecticGeometry.Geometry.Manifold.Projectivization.FubiniStudy.Kahler
import TauCeti.Geometry.Manifold.Diffeomorph.Basic

@[expose] public section

open scoped Manifold ContDiff TauCeti.ComplexManifold
open TauCeti SymplecticGeometry

namespace HodgeAtoms

/-- A finite-dimensional Hausdorff second-countable complex manifold `Y` admits a Kähler
form if it has a holomorphic immersion into complex projective `n`-space.
The construction pulls back the Fubini–Study metric along the immersion. -/
@[blueprint "immersion_pullback_kahler_metric"]
theorem immersionPullbackKahlerMetric
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (Y : Type) [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℂ, E) ω Y]
    (n : ℕ) (f : Y → TauCeti.ComplexProjectiveSpace n)
    (hf : MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, Fin n → ℂ) f)
    (himm : Manifold.IsImmersion 𝓘(ℂ, E) 𝓘(ℂ, Fin n → ℂ) ω f) :
    ∃ σ : TauCeti.SmoothTwoForm 𝓘(ℝ, E) Y,
      σ.IsKahler (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E Y) := by
  let e : ComplexProjectiveSpace n ≃ₘ^ω⟮𝓘(ℂ, Fin n → ℂ), 𝓘(ℂ, Fin n → ℂ)⟯
      Projectivization ℂ (Fin (n + 1) → ℂ) :=
    ⟨(ComplexProjectiveSpace.homeomorphProjectivization n).toEquiv,
      (complexPointsKahler_projectivizationHolomorphic n).1,
      (complexPointsKahler_projectivizationHolomorphic n).2⟩
  have hhol : MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, Fin n → ℂ) (e ∘ f) :=
    (e.contMDiff.mdifferentiable (by simp)).comp hf
  have hinj (x : Y) : Function.Injective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, Fin n → ℂ) (e ∘ f) x) :=
    (e.mfderiv_diffeomorph_comp_injective_iff (by simp)).2 (himm.mfderiv_injective (by simp) x)
  have hK := nativeKahlerFormPullbackImmersion (e ∘ f) hhol hinj
    (fubiniStudyForm n) isKahler_fubiniStudyForm
  exact ⟨_, hK⟩

end HodgeAtoms
