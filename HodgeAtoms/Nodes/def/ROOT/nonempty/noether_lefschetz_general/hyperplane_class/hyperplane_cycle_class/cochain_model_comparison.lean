module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.poincare_cup_product_nondegenerate.canonical_cohomology_cap_evaluation_comparison.betti_hc_cochain_iso

/-!
# Comparison of HodgeConjecture's and Tau Ceti's singular cohomology

For a commutative ring `K`, the two cochain complexes identify degreewise by
`ModuleCat.homLinearEquiv`. The induced isomorphism on cohomology sends a cocycle class to
the class of the cocycle with the same value on every singular simplex.
-/

@[expose] public section

open CategoryTheory AlgebraicTopology.Singular

attribute [local instance 2000] ModuleCat.Algebra.instLinear

namespace HodgeAtoms

universe u

/-- The isomorphism from HodgeConjecture's degree-`k` singular cohomology of `T` with
coefficients in `K` to Tau Ceti's, induced by identifying each linear cochain with its
corresponding module morphism. -/
@[blueprint "def.ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison"]
noncomputable def cochainModelComparison (K : Type u) [CommRing K] (T : TopCat.{u})
    (k : ℕ) :
    Cohomology K T k ≅ T.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) k :=
  HomologicalComplex.homologyMapIso (bettiHcCochainIso K T).symm k

end HodgeAtoms
