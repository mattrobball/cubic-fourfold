module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».cech_to_sheaf_cohomology_comparison
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.sheaf_singular_comparison.comparison.singular_to_sheaf
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.de_rham_class
public import HodgeAtoms.Nodes.ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.square_in_hodge.chern_class_type_11.integer_to_complex
public import Other.AlgebraicTopology.Sheaf.MapOfLocalStalks
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.sheaf_singular_comparison.comparison_public.singularToConstantSheafCohomology_bijective
import Oka.Topology.Sheaves.Cohomology.Basic

public section

open CategoryTheory Limits Opposite TopologicalSpace
open scoped Manifold ContDiff

attribute [local instance 2000] ModuleCat.Algebra.instLinear

namespace HodgeAtoms

/-- The Čech–de Rham comparison at the level of cohomology classes: if the
de Rham class of `Ω` is `2πi` times the complex class obtained from the
Čech class of `z` via any singular representative, then the same holds for
the given representative `γ`. No local primitives are mentioned. -/
@[blueprint "cech_de_rham_comparison"]
theorem cechDeRham_comparison {n : ℕ} (Y : Type) [TopologicalSpace Y]
    [T2Space Y] [SecondCountableTopology Y] [SigmaCompactSpace Y] [ChartedSpace (Fin n → ℂ) Y]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω Y] [IsManifold 𝓘(ℝ, Fin n → ℂ) ∞ Y]
    {κ : Type} (U : κ → Opens Y) (hU : IsOpenCover U)
    (Ω : (closedForms (Fin n → ℂ) Y).1 (1 + 1))
    (γ : AlgebraicTopology.Singular.Cohomology ℤ (TopCat.of Y) 2) :
    let X := TopCat.of Y
    let F := TopCat.Sheaf.const X (AddCommGrpCat.of ℤ)
    ∀ z : ((cechComplexFunctor U).obj F.obj).cycles 2,
      (∃ δ : AlgebraicTopology.Singular.Cohomology ℤ X 2,
        SheafSingular.singularToConstantSheafCohomology n Y 2 δ =
          cechToSheafCohomologyComparison X κ U hU F 2
            (((cechComplexFunctor U).obj F.obj).homologyπ 2 z) ∧
        (deRhamClass (E := Fin n → ℂ) Y).1 (1 + 1) Ω =
          (2 * Real.pi * Complex.I) •
            ((integerToComplexCohomology X 2).hom ((cochainModelComparison ℤ X 2).hom δ) :
              (TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (1 + 1)).obj
                (op X))) →
      SheafSingular.singularToConstantSheafCohomology n Y 2 γ =
        cechToSheafCohomologyComparison X κ U hU F 2
          (((cechComplexFunctor U).obj F.obj).homologyπ 2 z) →
      (deRhamClass (E := Fin n → ℂ) Y).1 (1 + 1) Ω =
        (2 * Real.pi * Complex.I) •
          ((integerToComplexCohomology X 2).hom ((cochainModelComparison ℤ X 2).hom γ) :
            (TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (1 + 1)).obj
              (op X)) := by
  intro X F z htotal hγ
  obtain ⟨δ, hδ, hdRham⟩ := htotal
  have hδγ : δ = γ :=
    (SheafSingular.singularToConstantSheafCohomology_bijective n Y 2).1
      (hδ.trans hγ.symm)
  subst hδγ
  exact hdRham

end HodgeAtoms
