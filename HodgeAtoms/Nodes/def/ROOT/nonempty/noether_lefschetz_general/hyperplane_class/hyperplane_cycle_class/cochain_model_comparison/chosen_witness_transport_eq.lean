module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.poincare_cup_product_nondegenerate.canonical_cohomology_cap_evaluation_comparison.betti_hc_cochain_comparison
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison
public import HodgeConjecture.Lemmas.AlgebraicTopology.Singular.Cohomology
public import TauCeti.AlgebraicTopology.Cohomology.Basic

@[expose] public section

open CategoryTheory AlgebraicTopology.Singular

namespace HodgeAtoms

/-- The degreewise TauCeti-to-HodgeConjecture transports agree: the one induced by the
`Classical.choose (betti_hc_cochain_comparison ℚ)` witness and the one induced by
`(cochainModelComparison ℚ T j).symm`. Both are the same map on every class, since the two
cochain witnesses have the same components. -/
@[blueprint "def.ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison.chosen_witness_transport_eq"]
theorem chosenWitnessTransportEq (T : TopCat.{0}) (j : ℕ)
    (γ : ↥(T.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) j)) :
    ((Iso.refl _).trans
      ((HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℕ) j).mapIso
        (Classical.choose (betti_hc_cochain_comparison ℚ) T))).toLinearEquiv γ =
      (cochainModelComparison ℚ T j).symm.toLinearEquiv γ := by
  have hhom : (Classical.choose (betti_hc_cochain_comparison ℚ) T).hom =
      (bettiHcCochainIso ℚ T).hom :=
    HomologicalComplex.hom_ext _ _ fun j =>
      ModuleCat.hom_ext <| LinearMap.ext fun φ => by
        rw [(Classical.choose_spec (betti_hc_cochain_comparison ℚ)).1 T j φ]
        rfl
  show HomologicalComplex.homologyMap (Classical.choose (betti_hc_cochain_comparison ℚ) T).hom
        j γ =
      HomologicalComplex.homologyMap (bettiHcCochainIso ℚ T).hom j γ
  rw [hhom]

end HodgeAtoms
