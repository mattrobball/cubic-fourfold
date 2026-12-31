module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.weight_one_chern_class.complex_integral_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_classes.singular_cohomology_ulift_equiv
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.weight_one_chern_class.complex_integral_class.api
import HodgeAtoms.Nodes.ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.square_in_hodge.complex_coefficient_cup
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_classes.singular_cohomology_ulift_equiv.api

open CategoryTheory

public section

noncomputable section

namespace HodgeAtoms

/-- The complex image of an integral class read from a ULift integral class through the
ULift equivalence and the inverse cochain model comparison is the direct change of
coefficients along `ℤ → ℂ` of the ULift class, read through the complex ULift comparison.
The proof expands `complexIntegralClass`, cancels the cochain comparison, and applies the
factorization of the integral-to-complex coefficient map from
`complexCoefficientCupMultiplicative` to the regular integral class, cancelling the
integral ULift isomorphism. -/
@[blueprint "complex_integral_class_ulift_coeff_change"]
theorem complexIntegralClass_inv_cochainModelComparison_uliftEquiv
    (X : TopCat.{0}) (d : ℕ)
    (z : X.singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
      (ModuleCat.of ℤ (ULift.{0} ℤ)) d) :
    complexIntegralClass X d
        (((cochainModelComparison ℤ X d).inv).hom
          (singularCohomologyULiftEquiv ℤ X d z)) =
      (HomologicalComplex.homologyMapIso (singularCochainULiftIso ℂ X).1 d).hom
        (((singularCoefficientChange (Int.castRingHom ℂ) X).1.2 d).hom z) := by
  have hco : ((cochainModelComparison ℤ X d).hom).hom
        (((cochainModelComparison ℤ X d).inv).hom
          (singularCohomologyULiftEquiv ℤ X d z)) =
      singularCohomologyULiftEquiv ℤ X d z :=
    ConcreteCategory.congr_hom (cochainModelComparison ℤ X d).inv_hom_id _
  have hrat : ((rationalToComplexBettiCoefficients X).val.2.1 d) =
      (singularCoefficientChange (algebraMap ℚ ℂ) X).1.2 d :=
    (rationalToComplexBettiCoefficients X).2.2.1 d
  have hz : ((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℤ) (ComplexShape.up ℕ) d).mapIso
        (singularCochainULiftIso ℤ X).1).inv.hom
        (singularCohomologyULiftEquiv ℤ X d z) = z := by
    have h := ConcreteCategory.congr_hom
      (((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℤ) (ComplexShape.up ℕ) d).mapIso
        (singularCochainULiftIso ℤ X).1).hom_inv_id) z
    simp only [ModuleCat.comp_apply] at h
    exact h
  have key : (HomologicalComplex.homologyMapIso (singularCochainULiftIso ℂ X).1 d).hom
        (((singularCoefficientChange (algebraMap ℚ ℂ) X).1.2 d).hom
          ((HomologicalComplex.homologyMapIso (singularCochainULiftIso ℚ X).1 d).inv.hom
            ((integralCoefficientMap X d).hom (singularCohomologyULiftEquiv ℤ X d z)))) =
      (HomologicalComplex.homologyMapIso (singularCochainULiftIso ℂ X).1 d).hom
        (((singularCoefficientChange (Int.castRingHom ℂ) X).1.2 d).hom z) := by
    have k := (_root_.complexCoefficientCupMultiplicative X).1 d
      (singularCohomologyULiftEquiv ℤ X d z)
    exact k.trans (congrArg _ (congrArg _ hz))
  rw [complexIntegralClass_eq, hco, hrat]
  exact key

end HodgeAtoms
