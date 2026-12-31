module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.de_rham_class.singular_cohomology_complexification
public import TauCeti.Geometry.Manifold.DeRham.ComplexCoefficients
public import TauCeti.Geometry.Manifold.SmoothSingular.SingularCohomology

@[expose] public section

open scoped ContDiff Manifold

/-- The complex de Rham comparison is the complexification of TauCeti's real de Rham
homomorphism, with the source and target identified by their coefficient-change maps. -/
@[blueprint "complex_de_rham_comparison"]
noncomputable def HodgeAtoms.complexDeRhamComparison
    {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) (M : Type) [TopologicalSpace M]
    [ChartedSpace H M] [T2Space M] [SigmaCompactSpace M] [IsManifold I ∞ M] (k : ℕ) :
    TauCeti.complexDeRhamCohomology I M k →ₗ[ℂ]
      (TopCat.of M).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k :=
  (HodgeAtoms.singularCohomologyComplexification (TopCat.of M) k).comp
    (((TauCeti.deRhamHom I M k).baseChange ℂ).comp
      (TauCeti.complexDeRhamCohomology.complexificationEquiv I k).symm.toLinearMap)
