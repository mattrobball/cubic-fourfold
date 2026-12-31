module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.poincare_cup_product_nondegenerate.canonical_cohomology_cap_evaluation_comparison.betti_hc_cochain_comparison

public section

open CategoryTheory

namespace HodgeAtoms

/-- The chosen comparison between the two models of rational singular cohomology commutes with
pullback along a continuous map. -/
theorem chosenBettiComparison_naturality {X Y : TopCat.{0}} (f : X ⟶ Y) (n : ℕ)
    (y : Y.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) n) :
    ((HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℕ) n).mapIso
        (Classical.choose (betti_hc_cochain_comparison ℚ) X)).toLinearEquiv
      ((TopCat.singularCohomologyMap f n).hom y) =
    AlgebraicTopology.Singular.cohomologyMap ℚ n f
      (((HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℕ) n).mapIso
        (Classical.choose (betti_hc_cochain_comparison ℚ) Y)).toLinearEquiv y) := by
  have h := ((Classical.choose_spec (betti_hc_cochain_comparison ℚ)).2.2.2.2 n).1 f
  exact (LinearMap.congr_fun h y).symm

end HodgeAtoms
