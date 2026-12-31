module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Geometry.Manifold.DeRham.ComplexCoefficients
public import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Leibniz

@[expose] public section

open scoped Manifold ContDiff

namespace HodgeAtoms

universe u v

/-- The wedge of two closed complex-valued smooth forms is closed. -/
@[blueprint "ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.square_in_hodge.cup_type_additive.de_rham_multiplicative.wedge_closed"]
theorem deRhamWedgeClosed
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [FiniteDimensional ℝ E]
    (Y : Type v) [TopologicalSpace Y] [ChartedSpace E Y]
    [IsManifold 𝓘(ℂ, E) ω Y] [IsManifold 𝓘(ℝ, E) ∞ Y]
    (k l : ℕ)
    (alpha : TauCeti.complexClosedForms 𝓘(ℝ, E) Y k)
    (beta : TauCeti.complexClosedForms 𝓘(ℝ, E) Y l) :
    TauCeti.SmoothForm.wedgeWith (ContinuousLinearMap.mul ℝ ℂ) alpha.1 beta.1 ∈
      TauCeti.complexClosedForms 𝓘(ℝ, E) Y (k + l) := by
  have : IsManifold 𝓘(ℝ, E) 2 Y := IsManifold.of_le (m := 2) (n := ∞) (by norm_num)
  have hα := (TauCeti.mem_complexClosedForms 𝓘(ℝ, E) alpha.1).mp alpha.2
  have hβ := (TauCeti.mem_complexClosedForms 𝓘(ℝ, E) beta.1).mp beta.2
  rw [TauCeti.mem_complexClosedForms, TauCeti.SmoothForm.mextDerivₗ_wedgeWith, hα, hβ]
  simp only [map_zero, LinearMap.zero_apply, smul_zero, add_zero]

end HodgeAtoms
