module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Geometry.Manifold.VectorField.Pullback
public import TauCeti.Geometry.Manifold.Complex.Orientation
import TauCeti.Geometry.Manifold.DifferentialForm.MapCoeff
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.hodge_decomposition.smoothFormL2Integral_public.complexAlternatingFormInner
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.hodge_decomposition.smoothFormL2Integral_public.complexAlternatingFormInner.api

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

/-- For Tau Ceti smooth complex-valued forms, the pointwise Hermitian pairing induced by a
    `Bundle.ContMDiffRiemannianMetric` on the real tangent bundle is continuous. -/
theorem continuous_complexAlternatingFormInner (k : ℕ) (α β : TauCeti.SmoothForm 𝓘(ℝ, E) X ℂ k) :
    letI : RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ, E) x) :=
      ⟨g.toRiemannianMetric⟩
    Continuous (fun x => complexAlternatingFormInner k (α.1 x) (β.1 x)) := by
  let : RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ, E) x) :=
    ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (fun x : X => TangentSpace 𝓘(ℝ, E) x) :=
    ⟨⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩⟩
  let : IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E
      (fun x : X => TangentSpace 𝓘(ℝ, E) x) := inferInstance
  let : IsManifold 𝓘(ℝ, E) (∞ + 1) X := by
    simpa using (inferInstance : IsManifold 𝓘(ℝ, E) ∞ X)
  let a := α
  let b := β
  have hr := (a.mapCoeff Complex.reCLM).isSmoothForm
  have hi := (a.mapCoeff Complex.imCLM).isSmoothForm
  have hbr := (b.mapCoeff Complex.reCLM).isSmoothForm
  have hbi := (b.mapCoeff Complex.imCLM).isSmoothForm
  have hrr := (hr.contMDiff_alternatingFormInner hbr).continuous
  have hii := (hi.contMDiff_alternatingFormInner hbi).continuous
  have hri := (hr.contMDiff_alternatingFormInner hbi).continuous
  have hir := (hi.contMDiff_alternatingFormInner hbr).continuous
  simp only [complexAlternatingFormInner_apply]
  convert Complex.equivRealProdCLM.symm.continuous.comp
    ((hrr.add hii).prodMk (hri.sub hir)) using 1
  funext x
  have coeff (L : ℂ →L[ℝ] ℝ) (θ : TauCeti.SmoothForm 𝓘(ℝ, E) X ℂ k) :
      (TauCeti.SmoothForm.mapCoeff L θ).1 x =
        L.compContinuousAlternatingMap (θ.1 x) := by
    rw [TauCeti.SmoothForm.coe_mapCoeff]
    change TauCeti.RoughForm.mapCoeff L θ.1 x = _
    apply ContinuousAlternatingMap.ext
    intro v
    exact TauCeti.RoughForm.mapCoeff_apply L θ.1 x v
  apply Complex.ext <;>
    simp only [Function.comp_apply, Complex.equivRealProdCLM_symm_apply_re,
      Complex.equivRealProdCLM_symm_apply_im, Pi.add_apply, Pi.sub_apply, a, b, coeff]

end ContinuousPairing

section IntegrablePairing





end IntegrablePairing

end HodgeAtoms
