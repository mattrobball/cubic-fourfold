module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Geometry.Symplectic.Manifold.Kahler
public import TauCeti.Geometry.Manifold.Complex.Analytic
import TauCeti.Geometry.Manifold.MFDeriv.RestrictScalars

public section

open scoped Manifold ContDiff TauCeti.ComplexManifold
open TauCeti TauCeti.SmoothAlmostComplexStructure

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  {Y M : Type*} [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℂ, E) ω Y]
  [TopologicalSpace M] [ChartedSpace F M] [IsManifold 𝓘(ℂ, F) ω M]

/-- The native pullback of a Kähler form along a holomorphic immersion is Kähler. -/
@[blueprint "immersion_pullback_kahler_metric.native_kahler_pullback"]
theorem HodgeAtoms.nativeKahlerFormPullbackImmersion (f : Y → M)
    (hf : MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, F) f)
    (hi : ∀ x, Function.Injective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, F) f x))
    (σ : SmoothTwoForm 𝓘(ℝ, F) M) (hσ : σ.IsKahler (ofComplexManifold F M)) :
    let hs : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f :=
      by
        simpa only [modelWithCornersSelf_restrictScalars] using
          (hf.contMDiff : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, F) (∞ : ℕ∞ω) f).restrictScalars ℝ
    SmoothTwoForm.IsKahler (SmoothForm.mpullback f hs σ) (ofComplexManifold E Y) := by
  intro hs
  have hj := isPseudoholomorphic_ofComplexManifold_iff.2 hf
  have hcomm := fun x ↦ (hj.isPseudoholomorphicAt (x := x)).mfderiv_apply_commute
  have hinj : ∀ x, Function.Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f x) :=
    fun x u v huv ↦ hi x <|
      ((hf x).mfderiv_modelWithCornersSelf_restrictScalars_apply ℝ (show E from u)).symm.trans
        (huv.trans ((hf x).mfderiv_modelWithCornersSelf_restrictScalars_apply ℝ (show E from v)))
  apply SmoothTwoForm.isKahler_ofComplexManifold_iff.2
  refine ⟨hσ.isClosed.mpullback f hs, ⟨?_, ?_⟩⟩
  · apply SmoothTwoForm.invariant_iff.2
    intro x v w
    rw [SmoothForm.eval₂_mpullback, hcomm, hcomm, SmoothForm.eval₂_mpullback]
    exact hσ.compatible.invariant.apply (f x) _ _
  · apply SmoothTwoForm.tames_iff.2
    intro x v hv
    rw [SmoothForm.eval₂_mpullback, hcomm]
    exact SmoothTwoForm.tames_iff.1 hσ.compatible.tames (f x) _
      (fun hz ↦ hv (hinj x (hz.trans (map_zero _).symm)))
