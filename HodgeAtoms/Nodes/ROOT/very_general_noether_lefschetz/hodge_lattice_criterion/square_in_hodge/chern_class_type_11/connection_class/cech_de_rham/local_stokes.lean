module

public import TauCeti.Geometry.Manifold.SmoothSingular.Stokes
public import Mathlib.Analysis.Complex.Basic
import SymplecticGeometry.Geometry.Manifold.SmoothSingular.Integral

public section

open CategoryTheory TauCeti MeasureTheory
open scoped Manifold ContDiff

namespace HodgeAtoms

variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {Y : Type} [TopologicalSpace Y] [ChartedSpace H Y]

/-- Local Stokes on a smooth triangle, with the integral evaluated on the
given form agreeing with the derivative along the image. -/
theorem cechDeRham_triangleStokes [IsManifold I 2 Y]
    (σ : SmoothSimplex I Y 2) (ψ : RoughForm I Y ℂ 1) (Ω : RoughForm I Y ℂ 2)
    (hs : ∀ x, ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] ℂ)) ∞
      (fun y => Bundle.TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] ℂ) y (ψ y)) (σ.toContinuousMap x))
    (hd : ∀ x, mextDeriv ψ (σ.toContinuousMap x) = Ω (σ.toContinuousMap x)) :
    let K := (smoothSingularSubcomplex I Y : SSet)
    σ.integral Ω = SmoothSimplex.integral (K.δ 0 σ) ψ -
      SmoothSimplex.integral (K.δ 1 σ) ψ + SmoothSimplex.integral (K.δ 2 σ) ψ := by
  intro K
  refine (σ.integral_congr hd).symm.trans ?_
  refine (σ.integral_mextDeriv_of_contMDiffAt (φ := ψ)
    (fun x => (hs x).of_le (by simp))).trans ?_
  rw [Fin.sum_univ_three]
  simp [K, sub_eq_add_neg]

/-- Integrating the difference of two primitives along an edge in an overlap
gives the negative change of the potential between its barycentric endpoints. -/
theorem cechDeRham_edgeStokes [IsManifold I 1 Y]
    (σ : SmoothSimplex I Y 1) (ψ χ : RoughForm I Y ℂ 1) (f : Y → ℂ)
    (hψ : ∀ x, ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] ℂ)) ∞
      (fun y => Bundle.TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] ℂ) y (ψ y)) (σ.toContinuousMap x))
    (hχ : ∀ x, ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] ℂ)) ∞
      (fun y => Bundle.TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] ℂ) y (χ y)) (σ.toContinuousMap x))
    (hf : ∀ x, ContMDiffAt I 𝓘(ℝ, ℂ) ∞ f (σ.toContinuousMap x))
    (h : ∀ x, let y := σ.toContinuousMap x
      χ y - ψ y + mextDeriv (RoughForm.ofFunction I f) y = 0) :
    let τ := (TopCat.of Y).toSSetObjEquiv _ σ.val
    σ.integral χ - σ.integral ψ =
      -(f (τ (Convexity.StdSimplex.single 1)) - f (τ (Convexity.StdSimplex.single 0))) := by
  intro τ
  have hi (φ : RoughForm I Y ℂ 1)
      (hφ : ∀ x, ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] ℂ)) ∞
        (fun y => Bundle.TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] ℂ) y (φ y)) (σ.toContinuousMap x)) :
      IntegrableOn (fun x => mpullbackWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) I
        σ.extension (fullSimplex 1) φ x fun i => EuclideanSpace.single i 1) (fullSimplex 1) :=
    ((ContinuousAlternatingMap.apply ℝ _ ℂ _).continuous.comp_continuousOn
      (σ.contDiffOn_mpullbackWithin_of_contMDiffAt (φ := φ) (n := 0)
        (fun x => (hφ x).of_le (by simp)) σ.extension_coe).continuousOn).integrableOn_compact
        (isCompact_fullSimplex 1)
  have hsub : σ.integral (χ - ψ) = σ.integral χ - σ.integral ψ := by
    simp only [SmoothSimplex.integral_def, map_sub, Pi.sub_apply]
    exact MeasureTheory.integral_sub (hi χ hχ) (hi ψ hψ)
  have hdiff : σ.integral (χ - ψ) = σ.integral (-mextDeriv (RoughForm.ofFunction I f)) :=
    σ.integral_congr (fun x => eq_neg_of_add_eq_zero_left (h x))
  have h1 : fullSimplexEquivStdSimplex 1
      ⟨EuclideanSpace.single 0 1, single_one_mem_fullSimplex 0⟩ =
      Convexity.StdSimplex.single 1 := by
    apply (fullSimplexEquivStdSimplex 1).symm.injective
    rw [Homeomorph.symm_apply_apply]
    apply Subtype.ext
    ext i
    fin_cases i
    simp [fullSimplexEquivStdSimplex_symm_apply, Convexity.StdSimplex.weights_single]
  have h0 : fullSimplexEquivStdSimplex 1 ⟨0, zero_mem_fullSimplex 1⟩ =
      Convexity.StdSimplex.single 0 := by
    apply (fullSimplexEquivStdSimplex 1).symm.injective
    rw [Homeomorph.symm_apply_apply]
    apply Subtype.ext
    ext i
    fin_cases i
    simp [fullSimplexEquivStdSimplex_symm_apply, Convexity.StdSimplex.weights_single]
  rw [← hsub, hdiff, SmoothSimplex.integral_neg,
    σ.integral_mextDeriv_ofFunction_of_contMDiffAt (f := f) (fun x => (hf x).of_le (by simp)),
    SmoothSimplex.toContinuousMap_apply, SmoothSimplex.toContinuousMap_apply, h1, h0]

end HodgeAtoms
