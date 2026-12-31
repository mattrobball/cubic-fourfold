module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.de_rham_class
public import HodgeAtoms.Nodes.ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.square_in_hodge.chern_class_type_11.integer_to_complex
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.sheaf_singular_comparison.comparison.singular_to_sheaf
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.sheaf_singular_comparison.comparison_public.singularToConstantSheafCohomology_bijective
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
public import Oka.Topology.Sheaves.Cohomology.Basic

public section

open CategoryTheory Opposite
open scoped Manifold ContDiff

attribute [local instance 2000] ModuleCat.Algebra.instLinear

namespace HodgeAtoms

/-- Moving the sign across the sheaf comparison and the coefficient change. -/
@[blueprint "cech_de_rham_transport"]
theorem cechDeRham_transport {n : ℕ} (Y : Type) [TopologicalSpace Y] [T2Space Y]
    [SecondCountableTopology Y] [SigmaCompactSpace Y] [ChartedSpace (Fin n → ℂ) Y]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω Y] [IsManifold 𝓘(ℝ, Fin n → ℂ) ∞ Y]
    (Ω : (closedForms (Fin n → ℂ) Y).1 (1 + 1))
    (c γ : AlgebraicTopology.Singular.Cohomology ℤ (TopCat.of Y) 2)
    (hsign : SheafSingular.singularToConstantSheafCohomology n Y 2 γ =
        SheafSingular.singularToConstantSheafCohomology n Y 2 c ∨
      SheafSingular.singularToConstantSheafCohomology n Y 2 γ =
        -SheafSingular.singularToConstantSheafCohomology n Y 2 c)
    (hclass : (deRhamClass (E := Fin n → ℂ) Y).1 (1 + 1) Ω =
        (2 * Real.pi * Complex.I) •
          ((integerToComplexCohomology (TopCat.of Y) 2).hom
            ((cochainModelComparison ℤ (TopCat.of Y) 2).hom γ) :
            (TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (1 + 1)).obj
              (op (TopCat.of Y)))) :
    ∃ u : ℂ, (u = 2 * Real.pi * Complex.I ∨ u = -(2 * Real.pi * Complex.I)) ∧
      (deRhamClass (E := Fin n → ℂ) Y).1 (1 + 1) Ω =
        u • ((integerToComplexCohomology (TopCat.of Y) 2).hom
          ((cochainModelComparison ℤ (TopCat.of Y) 2).hom c) :
          (TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (1 + 1)).obj
            (op (TopCat.of Y))) := by
  let e := AddEquiv.ofBijective (SheafSingular.singularToConstantSheafCohomology n Y 2)
    (SheafSingular.singularToConstantSheafCohomology_bijective n Y 2)
  rcases hsign with hpos | hneg
  · refine ⟨2 * Real.pi * Complex.I, Or.inl rfl, ?_⟩
    have hγc : γ = c := e.injective <| by
      rw [AddEquiv.ofBijective_apply, AddEquiv.ofBijective_apply]
      exact hpos
    rw [hγc] at hclass
    exact hclass
  · refine ⟨-(2 * Real.pi * Complex.I), Or.inr rfl, ?_⟩
    have hγc : γ = -c := e.injective <| by
      rw [AddEquiv.ofBijective_apply, AddEquiv.ofBijective_apply, map_neg]
      exact hneg
    rw [hγc] at hclass
    have himage :
        ((integerToComplexCohomology (TopCat.of Y) 2).hom
          ((cochainModelComparison ℤ (TopCat.of Y) 2).hom (-c))) =
        -((integerToComplexCohomology (TopCat.of Y) 2).hom
          ((cochainModelComparison ℤ (TopCat.of Y) 2).hom c)) := by
      rw [map_neg, map_neg]
    rw [hclass, himage, smul_neg, neg_smul]

end HodgeAtoms
