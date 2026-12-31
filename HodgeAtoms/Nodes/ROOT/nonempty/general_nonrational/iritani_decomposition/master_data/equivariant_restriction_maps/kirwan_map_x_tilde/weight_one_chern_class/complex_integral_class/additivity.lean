module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.weight_one_chern_class.complex_integral_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.weight_one_chern_class.complex_integral_class.api

public section

open CategoryTheory

namespace HodgeAtoms

/-- The complex image of a sum of integral singular classes is the sum of the
complex images. -/
theorem complexIntegralClass_add (Y : TopCat.{0}) (k : ℕ)
    (a b : AlgebraicTopology.Singular.Cohomology ℤ Y k) :
    complexIntegralClass Y k (a + b) =
      complexIntegralClass Y k a + complexIntegralClass Y k b := by
  rw [complexIntegralClass_eq, complexIntegralClass_eq, complexIntegralClass_eq]
  have e1 : (cochainModelComparison ℤ Y k).hom (a + b) =
      (cochainModelComparison ℤ Y k).hom a + (cochainModelComparison ℤ Y k).hom b :=
    map_add ((cochainModelComparison ℤ Y k).hom.hom) a b
  rw [e1]
  have e2' : (integralCoefficientMap Y k).hom
        ((cochainModelComparison ℤ Y k).hom a + (cochainModelComparison ℤ Y k).hom b) =
      (integralCoefficientMap Y k).hom ((cochainModelComparison ℤ Y k).hom a) +
        (integralCoefficientMap Y k).hom ((cochainModelComparison ℤ Y k).hom b) :=
    map_add (integralCoefficientMap Y k).hom _ _
  rw [e2']
  have e3 : (HomologicalComplex.homologyMapIso
        (singularCochainULiftIso ℚ Y).1 k).inv
        ((integralCoefficientMap Y k).hom ((cochainModelComparison ℤ Y k).hom a) +
          (integralCoefficientMap Y k).hom ((cochainModelComparison ℤ Y k).hom b)) =
      (HomologicalComplex.homologyMapIso (singularCochainULiftIso ℚ Y).1 k).inv
        ((integralCoefficientMap Y k).hom ((cochainModelComparison ℤ Y k).hom a)) +
      (HomologicalComplex.homologyMapIso (singularCochainULiftIso ℚ Y).1 k).inv
        ((integralCoefficientMap Y k).hom ((cochainModelComparison ℤ Y k).hom b)) :=
    map_add ((HomologicalComplex.homologyMapIso
      (singularCochainULiftIso ℚ Y).1 k).inv.hom) _ _
  rw [e3]
  have e4 : ((rationalToComplexBettiCoefficients Y).val.2.1 k).hom
        ((HomologicalComplex.homologyMapIso (singularCochainULiftIso ℚ Y).1 k).inv
            ((integralCoefficientMap Y k).hom ((cochainModelComparison ℤ Y k).hom a)) +
          (HomologicalComplex.homologyMapIso (singularCochainULiftIso ℚ Y).1 k).inv
            ((integralCoefficientMap Y k).hom ((cochainModelComparison ℤ Y k).hom b))) =
      ((rationalToComplexBettiCoefficients Y).val.2.1 k).hom
          ((HomologicalComplex.homologyMapIso (singularCochainULiftIso ℚ Y).1 k).inv
            ((integralCoefficientMap Y k).hom ((cochainModelComparison ℤ Y k).hom a))) +
        ((rationalToComplexBettiCoefficients Y).val.2.1 k).hom
          ((HomologicalComplex.homologyMapIso (singularCochainULiftIso ℚ Y).1 k).inv
            ((integralCoefficientMap Y k).hom ((cochainModelComparison ℤ Y k).hom b))) :=
    map_add (((rationalToComplexBettiCoefficients Y).val.2.1 k).hom) _ _
  rw [e4]
  have e5 : (HomologicalComplex.homologyMapIso
        (singularCochainULiftIso ℂ Y).1 k).hom
        (((rationalToComplexBettiCoefficients Y).val.2.1 k).hom
            ((HomologicalComplex.homologyMapIso (singularCochainULiftIso ℚ Y).1 k).inv
              ((integralCoefficientMap Y k).hom ((cochainModelComparison ℤ Y k).hom a))) +
          ((rationalToComplexBettiCoefficients Y).val.2.1 k).hom
            ((HomologicalComplex.homologyMapIso (singularCochainULiftIso ℚ Y).1 k).inv
              ((integralCoefficientMap Y k).hom ((cochainModelComparison ℤ Y k).hom b)))) =
      (HomologicalComplex.homologyMapIso (singularCochainULiftIso ℂ Y).1 k).hom
          (((rationalToComplexBettiCoefficients Y).val.2.1 k).hom
            ((HomologicalComplex.homologyMapIso (singularCochainULiftIso ℚ Y).1 k).inv
              ((integralCoefficientMap Y k).hom ((cochainModelComparison ℤ Y k).hom a)))) +
        (HomologicalComplex.homologyMapIso (singularCochainULiftIso ℂ Y).1 k).hom
          (((rationalToComplexBettiCoefficients Y).val.2.1 k).hom
            ((HomologicalComplex.homologyMapIso (singularCochainULiftIso ℚ Y).1 k).inv
              ((integralCoefficientMap Y k).hom ((cochainModelComparison ℤ Y k).hom b)))) :=
    map_add ((HomologicalComplex.homologyMapIso
      (singularCochainULiftIso ℂ Y).1 k).hom.hom) _ _
  rw [e5]

end HodgeAtoms
