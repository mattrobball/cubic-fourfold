module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
public import Mathlib.Analysis.Normed.Module.Alternating.Uncurry.Fin
public import SymplecticGeometry.Geometry.Symplectic.Manifold.AlmostComplex.Metric
public import TauCeti.Geometry.Manifold.DifferentialForm.MapCoeff
public import TauCeti.Geometry.Symplectic.Manifold.Kahler
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.smooth_form_type_pq.complex_form_bundle.underlying_real_tangent

@[expose] public section

open Bundle
open scoped Manifold ContDiff Bundle

universe u v

namespace HodgeAtoms

variable (n : ℕ) {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] (hn : Module.finrank ℂ E = n)
  (X : Type v) [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ω X]

@[blueprint "ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.hodge_decomposition.kahler_metric.hermitian_condition"]
def isHermitianMetric :
    letI : IsManifold 𝓘(ℝ, E) ∞ X :=
      (HodgeAtoms.underlyingRealTangent n hn X).property.1
    letI : IsManifold 𝓘(ℝ, E) 1 X :=
      IsManifold.of_le (m := 1) (n := ∞) (by norm_num)
    (g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E
      (fun x : X => TangentSpace 𝓘(ℝ, E) x)) → Prop := by
  letI : IsManifold 𝓘(ℝ, E) ∞ X :=
    (HodgeAtoms.underlyingRealTangent n hn X).property.1
  letI : IsManifold 𝓘(ℝ, E) 1 X :=
    IsManifold.of_le (m := 1) (n := ∞) (by norm_num)
  exact fun g => ∀ (x : X) (v w : TangentSpace 𝓘(ℝ, E) x),
    letI : Module ℂ (TangentSpace 𝓘(ℝ, E) x) :=
      (HodgeAtoms.underlyingRealTangent n hn X).1 x
    g.inner x (Complex.I • v) (Complex.I • w) = g.inner x v w


end HodgeAtoms

end
