module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.de_rham_class
public import HodgeAtoms.Nodes.«def».singular_cohomology_coefficient_change.ulift_comparison

@[expose] public section

open CategoryTheory
open scoped ContDiff Manifold

namespace HodgeAtoms

/-- The de Rham Hodge component transported to singular cohomology with lifted coefficients. -/
@[blueprint "hodge_component_lifted_coefficients"]
noncomputable def hodgeComponentULift
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [FiniteDimensional ℝ E]
    (Y : Type) [TopologicalSpace Y] [T2Space Y] [ChartedSpace E Y]
    [IsManifold 𝓘(ℂ, E) ω Y] [IsManifold 𝓘(ℝ, E) ∞ Y] [CompactSpace Y]
    (p q : ℕ) :
    Submodule ℂ ((TopCat.of Y).singularCohomology (ModuleCat.of ℂ (ULift ℂ)) ℂ
      (ModuleCat.of ℂ (ULift ℂ)) (p + q)) :=
  ((deRhamClass (E := E) Y).2 p q).map
    (((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) (p + q)).mapIso
      (singularCochainULiftIso ℂ (TopCat.of Y)).1).inv.hom)

end HodgeAtoms
