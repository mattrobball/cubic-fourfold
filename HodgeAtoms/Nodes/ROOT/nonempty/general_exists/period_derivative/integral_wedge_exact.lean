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

/-- On a compact oriented manifold without boundary, the wedge of a closed form with an exact
form has integral zero, for any pairing of the coefficients. -/
@[blueprint "nl_integral_closed_wedge_exact"]
theorem integralTopForm_wedgeWith_mextDeriv_eq_zero {k l : ℕ}
    (o : Manifold.Orientation I X (Fin (k + (l + 1)))) (μ : F₁ →L[ℝ] F₂ →L[ℝ] ℝ)
    (β : SmoothForm I X F₁ k) (hβ : mextDeriv β.val = 0) (η : SmoothForm I X F₂ l) :
    integralTopForm o (RoughForm.wedgeWith μ β.val (mextDeriv η.val)) = 0 := by
  have : IsManifold I 1 X := IsManifold.of_le (n := ∞) (by simp)
  have hL : mextDeriv (RoughForm.wedgeWith μ β.val η.val) =
      (-1 : ℝ) ^ k • RoughForm.wedgeWith μ β.val (mextDeriv η.val) := by
    funext x
    ext v
    rw [SmoothForm.mextDeriv_wedgeWith_apply, hβ, RoughForm.wedgeWith_zero_left]
    simp
  have hS : integralTopForm o (mextDeriv (RoughForm.wedgeWith μ β.val η.val)) = 0 :=
    integralTopForm_mextDeriv_eq_zero (n := k + l) o
      ((SmoothForm.wedgeWith μ β η).isSmoothForm.of_le (by simp) |> fun h => by
        simpa only [SmoothForm.coe_wedgeWith] using h)
      (HasCompactSupport.of_compactSpace _)
  rw [hL, integralTopForm_smul] at hS
  exact (mul_eq_zero.1 hS).resolve_left (pow_ne_zero _ (by norm_num))

end HodgeAtoms
