module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».cech_to_sheaf_cohomology_comparison
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.sheaf_singular_comparison.comparison.singular_to_sheaf
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.sheaf_singular_comparison.comparison_public.singularToConstantSheafCohomology_bijective
public import Oka.Topology.Sheaves.Cohomology.Basic

public section

open CategoryTheory Limits Opposite TopologicalSpace
open scoped Manifold ContDiff

attribute [local instance 2000] ModuleCat.Algebra.instLinear

namespace HodgeAtoms

/-- The integral singular class whose sheaf image is the given Čech class. -/
@[blueprint "cech_de_rham_canonical"]
theorem cechDeRham_canonical {n : ℕ} (Y : Type) [TopologicalSpace Y]
    [T2Space Y] [SecondCountableTopology Y] [ChartedSpace (Fin n → ℂ) Y]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω Y]
    {κ : Type} (U : κ → Opens Y) (hU : IsOpenCover U) :
    let X := TopCat.of Y
    let F := TopCat.Sheaf.const X (AddCommGrpCat.of ℤ)
    ∀ z : ((cechComplexFunctor U).obj F.obj).cycles 2,
      ∃ γ : AlgebraicTopology.Singular.Cohomology ℤ X 2,
        SheafSingular.singularToConstantSheafCohomology n Y 2 γ =
          cechToSheafCohomologyComparison X κ U hU F 2
            (((cechComplexFunctor U).obj F.obj).homologyπ 2 z) := by
  intro X F z
  obtain ⟨γ, hγ⟩ :=
    (SheafSingular.singularToConstantSheafCohomology_bijective n Y 2).2
      (cechToSheafCohomologyComparison X κ U hU F 2
        (((cechComplexFunctor U).obj F.obj).homologyπ 2 z))
  exact ⟨γ, hγ⟩

end HodgeAtoms
