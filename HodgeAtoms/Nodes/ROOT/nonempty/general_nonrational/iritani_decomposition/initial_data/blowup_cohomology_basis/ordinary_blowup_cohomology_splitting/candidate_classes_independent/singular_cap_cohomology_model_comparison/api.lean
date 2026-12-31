module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.candidate_classes_independent.singular_cap_cohomology_model_comparison
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.candidate_classes_independent.singular_cap_cohomology_model_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.poincare_cup_product_nondegenerate.canonical_cohomology_cap_evaluation_comparison.betti_hc_cochain_comparison_unique
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.poincare_cup_product_nondegenerate.canonical_cohomology_cap_evaluation_comparison.betti_hc_cochain_iso

public section

open CategoryTheory MonoidalCategory AlgebraicTopology.Singular

universe u

namespace HodgeAtoms

/-- The Alexander-Whitney cap intertwines the two singular cohomology models along
the canonical cochain comparison `bettiHcCochainIso`: the chosen comparison in
`singularCapCohomologyModelComparison` is rewritten to the canonical one by
uniqueness. -/
theorem singularCapCohomologyModelComparison_bettiHcCochainIso (K : Type u) [Field K]
    (Y : TopCat.{u}) (p q : ℕ)
    (α : Y.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) p)
    (z : Homology K Y (p + q)) :
    (Y.singularCap K (λ_ (ModuleCat.of K K)).inv (λ_ (ModuleCat.of K K)).hom
        p q (p + q) rfl α).hom z =
      standardCapCohomologyLinear K Y p q
        (((HomologicalComplex.homologyFunctor (ModuleCat K) (ComplexShape.up ℕ) p).mapIso
          (bettiHcCochainIso K Y)).hom.hom α) z := by
  have h := singularCapCohomologyModelComparison K Y p q α z
  have hc := betti_hc_cochain_comparison_unique K Y _
    ((Classical.choose_spec (betti_hc_cochain_comparison K)).1 Y)
  rw [hc] at h
  exact h

end HodgeAtoms
