module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».cech_to_sheaf_cohomology_comparison
import HodgeAtoms.Nodes.ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.square_in_hodge.chern_class_type_11.connection_class.cech_de_rham.transport
public import HodgeAtoms.Nodes.ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.square_in_hodge.chern_class_type_11.integer_to_complex
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.de_rham_class
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.sheaf_singular_comparison.comparison.singular_to_sheaf
public import Oka.Topology.Sheaves.Cohomology.Basic

public section

open CategoryTheory Limits Opposite TopologicalSpace
open scoped Manifold ContDiff

attribute [local instance 2000] ModuleCat.Algebra.instLinear

namespace HodgeAtoms

/-- The same sign transport, starting from the Čech-to-sheaf disjunction. -/
@[blueprint "cech_de_rham_transport_sign"]
theorem cechDeRham_transportSign {n : ℕ} (Y : Type) [TopologicalSpace Y] [T2Space Y]
    [SecondCountableTopology Y] [SigmaCompactSpace Y] [ChartedSpace (Fin n → ℂ) Y]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω Y] [IsManifold 𝓘(ℝ, Fin n → ℂ) ∞ Y]
    {κ : Type} (U : κ → Opens Y) (hU : IsOpenCover U)
    (Ω : (closedForms (Fin n → ℂ) Y).1 (1 + 1))
    (c γ : AlgebraicTopology.Singular.Cohomology ℤ (TopCat.of Y) 2) :
    let X := TopCat.of Y
    let F := TopCat.Sheaf.const X (AddCommGrpCat.of ℤ)
    ∀ z : ((cechComplexFunctor U).obj F.obj).cycles 2,
      SheafSingular.singularToConstantSheafCohomology n Y 2 γ =
          cechToSheafCohomologyComparison X κ U hU F 2
            (((cechComplexFunctor U).obj F.obj).homologyπ 2 z) →
      (let a := cechToSheafCohomologyComparison X κ U hU F 2
            (((cechComplexFunctor U).obj F.obj).homologyπ 2 z)
        let b := SheafSingular.singularToConstantSheafCohomology n Y 2 c
        a = b ∨ a = -b) →
      (deRhamClass (E := Fin n → ℂ) Y).1 (1 + 1) Ω =
          (2 * Real.pi * Complex.I) •
            ((integerToComplexCohomology X 2).hom
              ((cochainModelComparison ℤ X 2).hom γ) :
              (TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ
                (ModuleCat.of ℂ ℂ) (1 + 1)).obj (op X)) →
      ∃ u : ℂ, (u = 2 * Real.pi * Complex.I ∨ u = -(2 * Real.pi * Complex.I)) ∧
        (deRhamClass (E := Fin n → ℂ) Y).1 (1 + 1) Ω =
          u • ((integerToComplexCohomology X 2).hom
            ((cochainModelComparison ℤ X 2).hom c) :
            (TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ
              (ModuleCat.of ℂ ℂ) (1 + 1)).obj (op X)) := by
  intro X F z hγ hsign hclass
  have hsign' :
      SheafSingular.singularToConstantSheafCohomology n Y 2 γ =
        SheafSingular.singularToConstantSheafCohomology n Y 2 c ∨
      SheafSingular.singularToConstantSheafCohomology n Y 2 γ =
        -SheafSingular.singularToConstantSheafCohomology n Y 2 c := by
    rcases hsign with hpos | hneg
    · exact Or.inl (hγ.trans hpos)
    · exact Or.inr (hγ.trans hneg)
  exact cechDeRham_transport Y Ω c γ hsign' hclass

end HodgeAtoms
