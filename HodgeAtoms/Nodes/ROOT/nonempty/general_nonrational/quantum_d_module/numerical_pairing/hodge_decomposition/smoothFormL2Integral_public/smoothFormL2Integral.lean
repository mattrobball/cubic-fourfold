module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.LinearAlgebra.BilinearForm.Complexification
public import TauCeti.Geometry.Manifold.Riemannian.FormMetric
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Volume
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.hodge_decomposition.smoothFormL2Integral_public.complexAlternatingFormInner

@[expose] public section

open Bundle MeasureTheory Set
open scoped Manifold ContDiff TensorProduct

namespace HodgeAtoms

section Pointwise

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]





end Pointwise

universe u v w

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type v} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type w} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
  [SecondCountableTopology X]

attribute [local instance] borel

/-- The pointwise Hermitian form integrated over the volume of the supplied metric. -/
noncomputable def smoothFormL2Integral [CompactSpace X] [T2Space X]
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : X => TangentSpace I x)) (k : ℕ)
    (α β : TauCeti.SmoothForm I X ℂ k) : ℂ :=
  letI : BorelSpace X := BorelSpace.mk rfl
  letI : RiemannianBundle (fun x : X => TangentSpace I x) :=
    ⟨g.toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle E (fun x : X => TangentSpace I x) :=
    ⟨⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩⟩
  ∫ x, complexAlternatingFormInner k (α.1 x) (β.1 x) ∂TauCeti.riemannianVolume I X

end HodgeAtoms
