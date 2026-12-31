module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.de_rham_class
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.de_rham_class.singular_cohomology_complexification
public import TauCeti.Geometry.Manifold.DeRham.ComplexCoefficients
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.de_rham_class.api
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.de_rham_classChild1.api
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.de_rham_class.complex_de_rham_comparison.api

public section

open scoped Manifold ContDiff TensorProduct

namespace HodgeAtoms

/-- The de Rham class of a closed real form, viewed with complex coefficients, is the
complexification of its native real de Rham image. -/
@[blueprint "de_rham_class_of_real"]
theorem deRhamClass_ofReal
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [FiniteDimensional ℝ E] (M : Type) [TopologicalSpace M] [T2Space M] [SigmaCompactSpace M]
    [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ω M] [IsManifold 𝓘(ℝ, E) ∞ M] (k : ℕ)
    (α : TauCeti.closedForms 𝓘(ℝ, E) M k) :
    (deRhamClass (E := E) M).1 k (TauCeti.closedForms.ofReal 𝓘(ℝ, E) α) =
      singularCohomologyComplexification (TopCat.of M) k
        (1 ⊗ₜ[ℝ] TauCeti.deRhamHom 𝓘(ℝ, E) M k
          (TauCeti.deRhamCohomology.mk 𝓘(ℝ, E) k α)) := by
  rw [deRhamClass_fst_eq_deRhamClassMap, deRhamClassMap_eq]
  change complexDeRhamComparison 𝓘(ℝ, E) M k
    (TauCeti.complexDeRhamCohomology.mk 𝓘(ℝ, E) k
      (TauCeti.closedForms.ofReal 𝓘(ℝ, E) α)) = _
  rw [← TauCeti.complexDeRhamCohomology.ofReal_mk, complexDeRhamComparison_ofReal]

end HodgeAtoms
