module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Geometry.Manifold.DeRham.ComplexCoefficients
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.smooth_form_type_pq.smooth_forms_of_type_pq_public.smoothKFormsToSmoothFormEquiv

/-!
# Closed smooth forms of type `(p,q)`

This is the kernel of the complex-linear exterior derivative `TauCeti.complexMextDerivₗ` on the
subspace of smooth forms of type `(p,q)` of degree `p+q`, i.e. the forms of type `(p,q)` whose
exterior derivative vanishes.
-/

@[expose] public section

open scoped Manifold ContDiff

universe u v

/-- The complex subspace of closed smooth forms of type `(p,q)`, defined as the kernel of
`TauCeti.complexMextDerivₗ` on the subspace of smooth forms of type `(p,q)`. -/
@[blueprint "def.ROOT.nonempty.noether_lefschetz_general.hodge_component.smooth_form_type_pq.closed_forms_of_type_pq"]
noncomputable def HodgeAtoms.closedFormsOfTypePQ
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (Y : Type v) [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℂ, E) ω Y]
    (p q : ℕ) :
    Submodule ℂ ((letI : IsManifold 𝓘(ℝ, E) ∞ Y := (HodgeAtoms.underlyingRealTangent (Module.finrank ℂ E) rfl Y).2.1; ((TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E Y).typeForms p q).comap (HodgeAtoms.smoothKFormsToSmoothFormEquiv (E := E) Y (p + q)).toLinearMap)) := by
  letI : IsManifold 𝓘(ℝ, E) ∞ Y :=
    (HodgeAtoms.underlyingRealTangent (Module.finrank ℂ E) rfl Y).2.1
  exact LinearMap.ker
    ((TauCeti.complexMextDerivₗ 𝓘(ℝ, E) (p + q)).comp
      ((HodgeAtoms.smoothKFormsToSmoothFormEquiv (E := E) Y (p + q)).toLinearMap.comp
        (((TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E Y).typeForms p q).comap
          (HodgeAtoms.smoothKFormsToSmoothFormEquiv (E := E) Y (p + q)).toLinearMap).subtype))
