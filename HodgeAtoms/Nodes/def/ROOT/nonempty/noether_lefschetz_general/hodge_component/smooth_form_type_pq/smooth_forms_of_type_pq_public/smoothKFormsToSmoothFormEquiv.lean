module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.smooth_form_type_pq.smooth_k_forms
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.smooth_form_type_pq.exterior_derivative.to_tau_ceti_smooth_form
public import TauCeti.Geometry.Manifold.DifferentialForm.AlmostComplexType
public import TauCeti.Geometry.Manifold.Complex.AlmostComplexStructure
import TauCeti.Topology.Algebra.Module.FiniteDimension


/-!
# Smooth forms of type `(p,q)` on a complex manifold

For a complex manifold `Y` modelled on a finite-dimensional complex normed space `E`, the space
`A^{p,q}(Y)` is the Tau Ceti `(p,q)`-form submodule
`TauCeti.SmoothAlmostComplexStructure.typeForms` of the smooth almost complex structure
`TauCeti.SmoothAlmostComplexStructure.ofComplexManifold` of `Y`, transported across the
identification of the Tau Ceti smooth `ℂ`-valued forms with `A^{p+q}(Y)` of the node
`smooth_k_forms` (the node `complex_valued_forms_is_smooth_form`). Its membership is the pointwise
TauCeti type condition (`HodgeAtoms.mem_smoothFormsOfTypePQ_iff`), and
the chart description is the node `smooth_forms_of_type_pq.chart_description` below.
-/

@[expose] public section

open scoped Manifold ContDiff BigOperators

universe u v w

/- Multiplication by `i` as a real-linear endomorphism of a complex vector space
is the Mathlib expression `(LinearMap.lsmul ℂ V Complex.I).restrictScalars ℝ`
(linearity in complex scalar multiplication restricted to real scalars). -/

/-- The canonical `ℂ`-linear equivalence between `A^k(Y) = (HodgeAtoms.smoothKForms Y).1 k`
and the Tau Ceti smooth `ℂ`-valued `k`-forms `TauCeti.SmoothForm 𝓘(ℝ, E) Y ℂ k` on the
underlying real manifold of the complex manifold `Y`. Its forward map is
`HodgeAtoms.toTauCetiSmoothForm` on the underlying real manifold. Its inverse re-packs a Tau Ceti
smooth form as a member of `A^k(Y)` via the node `complex_valued_forms_is_smooth_form`
(`HodgeAtoms.mem_complexValuedForms_iff_isSmoothForm` and `TauCeti.SmoothForm.isSmoothForm`).
Both directions are the identity on the underlying pointwise sections. -/
noncomputable def HodgeAtoms.smoothKFormsToSmoothFormEquiv
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (Y : Type v) [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℂ, E) ω Y]
    (k : ℕ) :
    (letI : IsManifold 𝓘(ℝ, E) ∞ Y :=
      (HodgeAtoms.underlyingRealTangent (Module.finrank ℂ E) rfl Y).2.1;
      (HodgeAtoms.smoothKForms (E := E) Y).1 k ≃ₗ[ℂ]
        TauCeti.SmoothForm 𝓘(ℝ, E) Y ℂ k) := by
  letI : IsManifold 𝓘(ℝ, E) ∞ Y :=
    (HodgeAtoms.underlyingRealTangent (Module.finrank ℂ E) rfl Y).2.1
  exact {
    __ := HodgeAtoms.toTauCetiSmoothForm 𝓘(ℝ, E) Y k
    invFun := fun φ => ⟨φ.1, by
      change φ.1 ∈ (HodgeAtoms.complexValuedForms 𝓘(ℝ, E) Y).1 k
      exact (HodgeAtoms.mem_complexValuedForms_iff_isSmoothForm 𝓘(ℝ, E) Y k φ.1).mpr
        φ.isSmoothForm⟩
    left_inv := fun η => Subtype.ext rfl
    right_inv := fun φ => Subtype.ext rfl
  }



