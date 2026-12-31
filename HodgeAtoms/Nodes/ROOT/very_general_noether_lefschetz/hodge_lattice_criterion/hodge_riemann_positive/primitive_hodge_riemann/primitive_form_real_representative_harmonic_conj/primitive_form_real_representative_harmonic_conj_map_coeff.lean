module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Geometry.Manifold.DeRham.ComplexCoefficients
public import TauCeti.Geometry.Manifold.DifferentialForm.MapCoeff
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.smooth_form_type_pq.smooth_forms_of_type_pq_public.smoothKFormsToSmoothFormEquiv

public section

open scoped Manifold ContDiff

/-- The identification with native smooth forms transports conjugation on closed-form values
to the native coefficient map. -/
@[blueprint "primitive_form_real_representative_harmonic_conj_map_coeff"]
theorem HodgeAtoms.primitiveHarmonicConj_mapCoeff
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [FiniteDimensional ℝ E]
    (Y : Type) [TopologicalSpace Y] [ChartedSpace E Y]
    [IsManifold 𝓘(ℂ, E) ω Y] [IsManifold 𝓘(ℝ, E) ∞ Y]
    (k : ℕ) (φ ψ : TauCeti.complexClosedForms 𝓘(ℝ, E) Y k)
    (hψ : ∀ (y : Y) (u : Fin k → TangentSpace 𝓘(ℝ, E) y),
      (ψ.1.1 y) u = starRingEnd ℂ ((φ.1.1 y) u)) :
    ψ.1 = TauCeti.SmoothForm.mapCoeff (Complex.conjCLE : ℂ →L[ℝ] ℂ) φ.1 := by
  have hconj (z : ℂ) : starRingEnd ℂ z = Complex.conjCLE z :=
    (starRingEnd_apply z).trans
      ((congrFun Complex.star_def z).trans (Complex.conjCLE_apply z).symm)
  ext y v
  rw [TauCeti.SmoothForm.coe_mapCoeff, TauCeti.RoughForm.mapCoeff_apply]
  exact (hψ y v).trans (hconj _)

/-- Pointwise conjugation of the values of smooth complex forms corresponds, through the
identification with native smooth forms, to the coefficient map for complex conjugation. -/
theorem HodgeAtoms.primitiveHarmonicConj_mapCoeff_smooth
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [FiniteDimensional ℝ E]
    (Y : Type) [TopologicalSpace Y] [ChartedSpace E Y]
    [IsManifold 𝓘(ℂ, E) ω Y] [IsManifold 𝓘(ℝ, E) ∞ Y]
    (k : ℕ) (φ ψ : (HodgeAtoms.smoothKForms (E := E) Y).1 k)
    (hψ : ∀ (y : Y) (u : Fin k → TangentSpace 𝓘(ℝ, E) y),
      (ψ.1 y) u = starRingEnd ℂ ((φ.1 y) u)) :
    HodgeAtoms.smoothKFormsToSmoothFormEquiv (E := E) Y k ψ =
      TauCeti.SmoothForm.mapCoeff (Complex.conjCLE : ℂ →L[ℝ] ℂ)
        (HodgeAtoms.smoothKFormsToSmoothFormEquiv (E := E) Y k φ) := by
  have hconj (z : ℂ) : starRingEnd ℂ z = Complex.conjCLE z :=
    (starRingEnd_apply z).trans
      ((congrFun Complex.star_def z).trans (Complex.conjCLE_apply z).symm)
  ext y v
  rw [TauCeti.SmoothForm.coe_mapCoeff, TauCeti.RoughForm.mapCoeff_apply]
  exact (hψ y v).trans (hconj _)
