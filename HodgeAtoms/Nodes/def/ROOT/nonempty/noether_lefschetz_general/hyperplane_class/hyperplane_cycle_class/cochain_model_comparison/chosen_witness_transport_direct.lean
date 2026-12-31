module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.poincare_cup_product_nondegenerate.canonical_cohomology_cap_evaluation_comparison.betti_hc_cochain_comparison
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison.chosen_witness_transport_eq
public import HodgeConjecture.Lemmas.AlgebraicTopology.Singular.Cohomology
public import TauCeti.AlgebraicTopology.Cohomology.Basic
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison

@[expose] public section

open CategoryTheory AlgebraicTopology.Singular

namespace HodgeAtoms

/-- The degreewise TauCeti-to-HodgeConjecture transports agree without the `Iso.refl`
wrapper: the one induced by the `Classical.choose (betti_hc_cochain_comparison ℚ)` witness
and the one induced by `(cochainModelComparison ℚ T j).symm`. -/
@[blueprint "HodgeAtoms.chosenWitnessTransportDirect"]
theorem chosenWitnessTransportDirect (T : TopCat.{0}) (j : ℕ)
    (γ : ↥(T.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) j)) :
    ((HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℕ) j).mapIso
      (Classical.choose (betti_hc_cochain_comparison ℚ) T)).toLinearEquiv γ =
      (cochainModelComparison ℚ T j).symm.toLinearEquiv γ := by
  have hEq := chosenWitnessTransportEq T j γ
  simpa using hEq

end HodgeAtoms
