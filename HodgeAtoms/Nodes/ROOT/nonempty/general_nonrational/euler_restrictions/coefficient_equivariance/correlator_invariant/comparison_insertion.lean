module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_restrictions.coefficient_equivariance.betti_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_product_hodge_equivariance.bulk_correlator_insertion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_operator.restricted_product.complex_betti_transport_public.complexBettiToTauCeti
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_product_hodge_equivariance.bulk_correlator_insertion.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.euler_part.betti_round_trip
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.complex_coefficients
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison.api

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory
open scoped DirectSum TensorProduct

namespace HodgeAtoms

/-- The Betti comparison sends the rational class `1 ⊗ φ_j` to the complex insertion of `φ_j`. -/
@[blueprint "euler_betti_comparison_insertion"]
theorem complexBettiToTauCeti_eulerBettiComparison_one_tmul
    (Y : SmoothProjectiveComplexVariety) {J : Type}
    (φ : J → ⨁ r : ℕ, Singular.Cohomology ℚ (TopCat.of (ComplexPoint Y.over)) r) (j : J) :
    complexBettiToTauCeti (TopCat.of (ComplexPoint Y.over))
        (eulerBettiComparison Y ((1 : ℂ) ⊗ₜ[ℚ] φ j)) =
      bulkCorrelatorInsertion Y φ j := by
  let T : TopCat := TopCat.of (ComplexPoint Y.over)
  let liftQ := DirectSum.congrLinearEquiv fun r : ℕ =>
    ((HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℕ) r).mapIso
      (bettiHcCochainIso ℚ T).symm).toLinearEquiv.trans
      (actualComplexPointSingularCohomologyULiftIso Y.over ℚ r).symm.toLinearEquiv
  have h1 : eulerBettiComparison Y ((1 : ℂ) ⊗ₜ[ℚ] φ j) =
      complexPointULiftToBetti Y.over
        ((smoothProjectiveTotalBettiCoefficientComparison Y.over).1
          ((1 : ℂ) ⊗ₜ[ℚ] liftQ (φ j))) := by
    simp only [eulerBettiComparison.eq_def, liftQ, T, LinearEquiv.trans_apply,
      LinearEquiv.baseChange_tmul]
  have h2 := (smoothProjectiveTotalBettiCoefficientComparison Y.over).2 1 (liftQ (φ j))
  rw [one_smul] at h2
  rw [h1, complexBettiToTauCeti_complexPointULiftToBetti, h2, bulkCorrelatorInsertion_eq_def]
  refine DFinsupp.ext fun r => ?_
  have hcc := congrArg Prod.fst (complexCoefficients (ComplexPoint Y.over) r).2.1
  have hcmp : (cochainModelComparison ℚ T r).hom ((φ j) r) =
      ((HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℕ) r).mapIso
        (bettiHcCochainIso ℚ T).symm).toLinearEquiv ((φ j) r) := by
    rw [cochainModelComparison_eq_homologyMapIso]
    rfl
  simp only [DirectSum.coe_congrLinearEquiv, DirectSum.lmap_apply, DirectSum.map_apply, liftQ,
    LinearEquiv.coe_toLinearMap]
  rw [hcc]
  exact congrArg (fun y => (actualComplexPointSingularCohomologyULiftIso Y.over ℂ r).hom
    (((rationalToComplexBettiCoefficients T).1.2.1 r).hom
      ((actualComplexPointSingularCohomologyULiftIso Y.over ℚ r).inv y))) hcmp.symm

end HodgeAtoms
