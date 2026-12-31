module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Definitions.AlgebraicTopology.Singular.Cohomology
public import HodgeConjecture.Lemmas.AlgebraicTopology.Singular.Cohomology
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.poincare_cup_product_nondegenerate.canonical_cohomology_cap_evaluation_comparison.betti_hc_cochain_comparison
public import TauCeti.AlgebraicTopology.Cohomology.Kronecker

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.poincare_cup_product_nondegenerate.canonical_cohomology_cap_evaluation_comparison.betti_hc_cochain_comparison_unique
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.projective_line_chern_euler_degree.serre_one_chern_pairing.rational_hodge_tau_ceti_kronecker_comparison
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison.api

public section

universe u

open CategoryTheory AlgebraicTopology.Singular HomologicalComplex

namespace HodgeAtoms

/-- Dual evaluation via the Betti comparison equals Kronecker evaluation. -/
@[blueprint "native_kronecker_dual_evaluation"]
theorem nativeKroneckerDualEvaluation (K : Type u) [Field K] (T : TopCat.{u}) :
    let e : ∀ j : ℕ,
        (TauCeti.singularCohomologyFunctor (ModuleCat.of K K) K
          (ModuleCat.of K K) j).obj (Opposite.op T) ≃ₗ[K] Cohomology K T j :=
      fun j =>
        ((Iso.refl _).trans
          ((HomologicalComplex.homologyFunctor (ModuleCat K) (ComplexShape.up ℕ) j).mapIso
            (Classical.choose (betti_hc_cochain_comparison K) T))).toLinearEquiv
    ∀ (n : ℕ)
        (γ : (TauCeti.singularCohomologyFunctor (ModuleCat.of K K) K
          (ModuleCat.of K K) n).obj (Opposite.op T))
        (w : Homology K T n),
        cohomologyEquivDualHomology K T n (e n γ) w = (T.singularKronecker K n γ).hom w := by
  intro e n γ w
  have hc := betti_hc_cochain_comparison_unique K T
    (Classical.choose (betti_hc_cochain_comparison K) T)
    (fun j φ => (Classical.choose_spec (betti_hc_cochain_comparison K)).1 T j φ)
  have hγ : (cochainModelComparison K T n).hom (e n γ) = γ := by
    dsimp only [e]
    rw [hc, cochainModelComparison_eq_homologyMapIso]
    exact ConcreteCategory.congr_hom
      (HomologicalComplex.homologyMapIso (bettiHcCochainIso K T) n).hom_inv_id γ
  rw [rationalHodgeTauCetiKroneckerComparison, hγ]

end HodgeAtoms
