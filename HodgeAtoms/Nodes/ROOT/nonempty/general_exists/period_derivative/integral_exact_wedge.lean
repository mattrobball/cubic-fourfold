module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.TopForm
public import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Smooth.Basic
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Leibniz
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.BoundarylessStokes

public section

open TauCeti Bundle
open scoped Manifold ContDiff

namespace HodgeAtoms

variable {E H X F₁ F₂ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace X] [ChartedSpace H X]
  [IsManifold I ∞ X] [BoundarylessManifold I X] [T2Space X] [CompactSpace X]
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]

/-- On a compact oriented manifold without boundary, the wedge of an exact form with a closed
form has integral zero, for any pairing of the coefficients. -/
@[blueprint "nl_integral_exact_wedge_closed"]
theorem integralTopForm_mextDeriv_wedgeWith_eq_zero {j l : ℕ}
    (o : Manifold.Orientation I X (Fin (j + 1 + l))) (μ : F₁ →L[ℝ] F₂ →L[ℝ] ℝ)
    (η : SmoothForm I X F₁ j) (β : SmoothForm I X F₂ l) (hβ : mextDeriv β.val = 0) :
    integralTopForm o (RoughForm.wedgeWith μ (mextDeriv η.val) β.val) = 0 := by
  have : IsManifold I 1 X := IsManifold.of_le (n := ∞) (by simp)
  have h : j + 1 + l = j + l + 1 := by omega
  have hL : mextDeriv (RoughForm.wedgeWith μ η.val β.val) =
      LinearEquiv.cast (R := ℝ) (M := fun q ↦ RoughForm I X ℝ q) h
        (RoughForm.wedgeWith μ (mextDeriv η.val) β.val) := by
    funext x
    ext v
    rw [SmoothForm.mextDeriv_wedgeWith_apply, hβ, RoughForm.wedgeWith_zero_right,
      RoughForm.cast_apply]
    simp
  have hS : integralTopForm (o.reindex (finCongr h))
      (mextDeriv (RoughForm.wedgeWith μ η.val β.val)) = 0 :=
    integralTopForm_mextDeriv_eq_zero (n := j + l) _
      ((SmoothForm.wedgeWith μ η β).isSmoothForm.of_le (by simp) |> fun h => by
        simpa only [SmoothForm.coe_wedgeWith] using h)
      (HasCompactSupport.of_compactSpace _)
  rw [hL, integralTopForm_reindex_finCongr] at hS
  simpa using hS

end HodgeAtoms
