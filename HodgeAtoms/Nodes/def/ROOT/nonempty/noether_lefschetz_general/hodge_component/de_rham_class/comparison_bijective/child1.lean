module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.de_rham_class.compact_singular_homology_finite_dimensional
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.de_rham_class.complex_de_rham_comparison
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.de_rham_class.singular_cohomology_complexification_bijective
public import SymplecticGeometry.Geometry.Manifold.DeRham.SmoothFamily.GoodCover

@[expose] public section

open scoped ContDiff Manifold

/-- The complex de Rham integration comparison is bijective in every degree. -/
@[blueprint "def.ROOT.nonempty.noether_lefschetz_general.hodge_component.de_rham_class.comparison_bijective.child1"]
theorem HodgeAtoms.integrationComparison_bijective_degrees
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [FiniteDimensional ℝ E]
    (Y : Type) [TopologicalSpace Y] [T2Space Y] [ChartedSpace E Y]
    [IsManifold 𝓘(ℂ, E) ω Y] [IsManifold 𝓘(ℝ, E) ∞ Y] [CompactSpace Y] :
    ∀ k, Function.Bijective (HodgeAtoms.complexDeRhamComparison 𝓘(ℝ, E) Y k) := by
  intro k
  let _ := HodgeAtoms.compact_singularHomology_finiteDimensional 𝓘(ℝ, E) Y k
  let realEquiv := LinearEquiv.ofBijective (TauCeti.deRhamHom 𝓘(ℝ, E) Y k)
    (TauCeti.bijective_deRhamHom 𝓘(ℝ, E) Y k)
  exact (HodgeAtoms.singularCohomologyComplexification_bijective (TopCat.of Y) k).comp
    ((realEquiv.baseChange ℝ ℂ _ _).bijective.comp
      (TauCeti.complexDeRhamCohomology.complexificationEquiv 𝓘(ℝ, E) k).symm.bijective)
