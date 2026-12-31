module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_operator.complexified_tangent_chern_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.weight_one_chern_class.complex_integral_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.weight_one_chern_class.complex_integral_class.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.poincare_cup_product_nondegenerate.canonical_cohomology_cap_evaluation_comparison.betti_hc_cochain_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.comparison_helpers
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.complexify.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.surface_hodge_rank.ample_class_cup_degree.intersection_cup_pairing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.tangent_first_chern_classChild1.api

public section

open CategoryTheory AlgebraicGeometry AlgebraicTopology

namespace HodgeAtoms

/-- The complexified first Chern class of the tangent bundle, read in plain complex singular
cohomology, is the complex image of the integral first Chern class of the tangent bundle. -/
theorem complexifiedTangentChernClass_eq_complexIntegralClass (Y : SmoothProjectiveComplexVariety) :
    letI : SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left) Y.over.hom :=
      inferInstanceAs (SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left) Y.over.hom)
    complexifiedTangentChernClass Y =
      ((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) 2).mapIso
        (bettiHcCochainIso ℂ (TopCat.of (ComplexPoint Y.over)))).toLinearEquiv
        (complexIntegralClass (TopCat.of (ComplexPoint Y.over)) 2
          (tangentFirstChernClass Y.over (TopologicalSpace.dim Y.over.left)).1) := by
  classical
  show complexifiedTangentChernClass Y = _
  rw [complexIntegralClass_eq]
  unfold complexifiedTangentChernClass
  dsimp only
  rw [chosen_betti_hc_cochain_comparison_eq ℂ (TopCat.of (ComplexPoint Y.over)),
    chosen_betti_hc_cochain_comparison_eq ℚ (TopCat.of (ComplexPoint Y.over))]
  simp only [Iso.refl_trans]
  change (((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) 2).mapIso
        (bettiHcCochainIso ℂ (TopCat.of (ComplexPoint Y.over)))).toLinearEquiv
      ((actualComplexPointSingularCohomologyULiftIso Y.over ℂ 2).toLinearEquiv
        ((complexCoefficients (ComplexPoint Y.over) 2).1.1
          ((actualComplexPointSingularCohomologyULiftIso Y.over ℚ 2).toLinearEquiv.symm
            (((HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℕ) 2).mapIso
                  (bettiHcCochainIso ℚ (TopCat.of (ComplexPoint Y.over)))).toLinearEquiv.symm
              (tangentFirstChernClass Y.over (TopologicalSpace.dim Y.over.left)).2.1))))) = _
  set cHC := (tangentFirstChernClass Y.over (TopologicalSpace.dim Y.over.left)).2.1 with hcHC
  have h1 : (actualComplexPointSingularCohomologyULiftIso Y.over ℂ 2).toLinearEquiv
        ((complexCoefficients (ComplexPoint Y.over) 2).1.1
          ((actualComplexPointSingularCohomologyULiftIso Y.over ℚ 2).toLinearEquiv.symm
            (((HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℕ) 2).mapIso
              (bettiHcCochainIso ℚ (TopCat.of (ComplexPoint Y.over)))).toLinearEquiv.symm cHC))) =
      rationalToComplexCohomology (TopCat.of (ComplexPoint Y.over)) 2
        (((HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℕ) 2).mapIso
          (bettiHcCochainIso ℚ (TopCat.of (ComplexPoint Y.over)))).toLinearEquiv.symm cHC) :=
    complexCoefficients_actualIso_eq_rationalToComplex Y.over 2 _
  rw [h1]
  rw [show (((HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℕ) 2).mapIso
        (bettiHcCochainIso ℚ (TopCat.of (ComplexPoint Y.over)))).toLinearEquiv.symm cHC) =
      (cochainModelComparison ℚ (TopCat.of (ComplexPoint Y.over)) 2).hom cHC from rfl]
  rw [show cHC = integralToRationalCohomology (TopCat.of (ComplexPoint Y.over)) 2
      (tangentFirstChernClass Y.over (TopologicalSpace.dim Y.over.left)).1 from rfl]
  rw [rationalToComplexCohomology_cochainModelComparison_integralToRational]
  rw [complexIntegralClass_eq]

end HodgeAtoms
