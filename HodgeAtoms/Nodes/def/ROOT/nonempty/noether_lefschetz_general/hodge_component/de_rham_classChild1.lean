module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.de_rham_class.complex_de_rham_comparison
public import TauCeti.Geometry.Manifold.DeRham.ComplexCoefficients
public section
open CategoryTheory
open scoped Manifold ContDiff
/-- The complex-linear map from closed forms to singular cohomology obtained by the native de Rham class projection followed by the complexified comparison. -/
@[blueprint "def.ROOT.nonempty.noether_lefschetz_general.hodge_component.de_rham_class.child1"]
noncomputable def HodgeAtoms.deRhamClassMap
    {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    (Y : Type) [TopologicalSpace Y] [T2Space Y] [SigmaCompactSpace Y] [ChartedSpace H Y]
    [IsManifold I ∞ Y] :
    ∀ k : ℕ, TauCeti.complexClosedForms I Y k →ₗ[ℂ]
        (TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k).obj
        (Opposite.op (TopCat.of Y)) :=
  fun k => (HodgeAtoms.complexDeRhamComparison I Y k).comp
    (TauCeti.complexDeRhamCohomology.mk I k)
