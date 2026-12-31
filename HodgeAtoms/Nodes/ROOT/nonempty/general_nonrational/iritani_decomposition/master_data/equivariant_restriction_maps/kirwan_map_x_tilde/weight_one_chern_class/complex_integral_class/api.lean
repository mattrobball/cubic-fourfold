module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.weight_one_chern_class.complex_integral_class
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.weight_one_chern_class.complex_integral_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.section_divisor_class_independent.fiber_divisor_resolved_class.analytic_chern_helpers
import HodgeAtoms.Nodes.«def».singular_cohomology_coefficient_change.naturality
import HodgeAtoms.Nodes.«def».singular_cohomology_coefficient_change.ulift_naturality

public section

open CategoryTheory

namespace HodgeAtoms

/-- The complex image of the negation of an integral singular class is the negation
of its complex image. -/
theorem complexIntegralClass_neg (Y : TopCat.{0}) (k : ℕ)
    (a : AlgebraicTopology.Singular.Cohomology ℤ Y k) :
    complexIntegralClass Y k (-a) = -complexIntegralClass Y k a := by
  have e1 : (cochainModelComparison ℤ Y k).hom (-a) =
      -(cochainModelComparison ℤ Y k).hom a :=
    map_neg ((cochainModelComparison ℤ Y k).hom.hom) a
  have e2 : ∀ x, (integralCoefficientMap Y k).hom (-x) =
      -(integralCoefficientMap Y k).hom x := fun x =>
    map_neg (integralCoefficientMap Y k).hom x
  simp only [complexIntegralClass]
  rw [e1, e2]
  have e3 : (HomologicalComplex.homologyMapIso
        (singularCochainULiftIso ℚ Y).1 k).inv
        (-(integralCoefficientMap Y k).hom ((cochainModelComparison ℤ Y k).hom a)) =
      -(HomologicalComplex.homologyMapIso (singularCochainULiftIso ℚ Y).1 k).inv
        ((integralCoefficientMap Y k).hom ((cochainModelComparison ℤ Y k).hom a)) :=
    map_neg ((HomologicalComplex.homologyMapIso
      (singularCochainULiftIso ℚ Y).1 k).inv.hom) _
  rw [e3]
  have e4 : ((rationalToComplexBettiCoefficients Y).val.2.1 k).hom
        (-(HomologicalComplex.homologyMapIso (singularCochainULiftIso ℚ Y).1 k).inv
          ((integralCoefficientMap Y k).hom ((cochainModelComparison ℤ Y k).hom a))) =
      -((rationalToComplexBettiCoefficients Y).val.2.1 k).hom
        ((HomologicalComplex.homologyMapIso (singularCochainULiftIso ℚ Y).1 k).inv
          ((integralCoefficientMap Y k).hom ((cochainModelComparison ℤ Y k).hom a))) :=
    map_neg (((rationalToComplexBettiCoefficients Y).val.2.1 k).hom) _
  rw [e4]
  have e5 : (HomologicalComplex.homologyMapIso
        (singularCochainULiftIso ℂ Y).1 k).hom
        (-((rationalToComplexBettiCoefficients Y).val.2.1 k).hom
          ((HomologicalComplex.homologyMapIso (singularCochainULiftIso ℚ Y).1 k).inv
            ((integralCoefficientMap Y k).hom ((cochainModelComparison ℤ Y k).hom a)))) =
      -(HomologicalComplex.homologyMapIso (singularCochainULiftIso ℂ Y).1 k).hom
        (((rationalToComplexBettiCoefficients Y).val.2.1 k).hom
          ((HomologicalComplex.homologyMapIso (singularCochainULiftIso ℚ Y).1 k).inv
            ((integralCoefficientMap Y k).hom ((cochainModelComparison ℤ Y k).hom a)))) :=
    map_neg ((HomologicalComplex.homologyMapIso
      (singularCochainULiftIso ℂ Y).1 k).hom.hom) _
  rw [e5]

/-- The complex image of an integral singular class is natural in the space:
pulling back along a continuous map after taking the complex image is taking the
complex image after pulling back the integral class. -/
theorem complexIntegralClass_singularCohomologyMap {A B : TopCat.{0}} (g : A ⟶ B)
    (k : ℕ) (a : AlgebraicTopology.Singular.Cohomology ℤ B k) :
    (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
        (M := ModuleCat.of ℂ ℂ) g k).hom (complexIntegralClass B k a) =
      complexIntegralClass A k (AlgebraicTopology.Singular.cohomologyMap ℤ k g a) := by
  have h1 := integralCoefficientMap_cochainModelComparison_natural k g a
  have h2m : (TopCat.singularCohomologyMap (R := ModuleCat.of ℚ ℚ) (k := ℚ)
          (M := ModuleCat.of ℚ ℚ) g k) ≫
        ((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℚ) (ComplexShape.up ℕ) k).mapIso
          (singularCochainULiftIso ℚ A).1).inv =
      ((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℚ) (ComplexShape.up ℕ) k).mapIso
          (singularCochainULiftIso ℚ B).1).inv ≫
        TopCat.singularCohomologyMap (R := ModuleCat.of ℚ (ULift ℚ)) (k := ℚ)
          (M := ModuleCat.of ℚ (ULift ℚ)) g k := by
    have h := (singularCochainULiftIso_naturality ℚ g).2 k
    rw [Iso.comp_inv_eq, Category.assoc, h, ← Category.assoc, Iso.inv_hom_id,
      Category.id_comp]
  have e2 : (HomologicalComplex.homologyMapIso (singularCochainULiftIso ℚ A).1 k).inv
        ((TopCat.singularCohomologyMap (R := ModuleCat.of ℚ ℚ) (k := ℚ)
            (M := ModuleCat.of ℚ ℚ) g k)
          ((integralCoefficientMap B k).hom ((cochainModelComparison ℤ B k).hom a))) =
      (TopCat.singularCohomologyMap (R := ModuleCat.of ℚ (ULift ℚ)) (k := ℚ)
          (M := ModuleCat.of ℚ (ULift ℚ)) g k)
        ((HomologicalComplex.homologyMapIso (singularCochainULiftIso ℚ B).1 k).inv
          ((integralCoefficientMap B k).hom ((cochainModelComparison ℤ B k).hom a))) := by
    have h := congrArg (fun F => F ((integralCoefficientMap B k).hom
      ((cochainModelComparison ℤ B k).hom a))) h2m
    exact h
  have hforget : (HomologicalComplex.homologyMapIso (singularCochainULiftIso ℚ A).1 k).inv
        (((forget₂ (ModuleCat ℚ) AddCommGrpCat).map
          (TopCat.singularCohomologyMap (R := ModuleCat.of ℚ ℚ) (k := ℚ)
            (M := ModuleCat.of ℚ ℚ) g k)).hom
          ((integralCoefficientMap B k).hom ((cochainModelComparison ℤ B k).hom a))) =
      (HomologicalComplex.homologyMapIso (singularCochainULiftIso ℚ A).1 k).inv
        ((TopCat.singularCohomologyMap (R := ModuleCat.of ℚ ℚ) (k := ℚ)
            (M := ModuleCat.of ℚ ℚ) g k)
          ((integralCoefficientMap B k).hom ((cochainModelComparison ℤ B k).hom a))) := rfl
  have h3m : (TopCat.singularCohomologyMap (R := ModuleCat.of ℚ (ULift ℚ)) (k := ℚ)
          (M := ModuleCat.of ℚ (ULift ℚ)) g k) ≫
        ((rationalToComplexBettiCoefficients A).val.2.1 k) =
      ((rationalToComplexBettiCoefficients B).val.2.1 k) ≫
        (ModuleCat.restrictScalars (algebraMap ℚ ℂ)).map
          (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ (ULift ℂ)) (k := ℂ)
            (M := ModuleCat.of ℂ (ULift ℂ)) g k) :=
    (singularCoefficientChange_naturality (algebraMap ℚ ℂ) g).2 k
  have e3 : ((rationalToComplexBettiCoefficients A).val.2.1 k)
        ((TopCat.singularCohomologyMap (R := ModuleCat.of ℚ (ULift ℚ)) (k := ℚ)
            (M := ModuleCat.of ℚ (ULift ℚ)) g k)
          ((HomologicalComplex.homologyMapIso (singularCochainULiftIso ℚ B).1 k).inv
            ((integralCoefficientMap B k).hom ((cochainModelComparison ℤ B k).hom a)))) =
      ((ModuleCat.restrictScalars (algebraMap ℚ ℂ)).map
          (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ (ULift ℂ)) (k := ℂ)
            (M := ModuleCat.of ℂ (ULift ℂ)) g k))
        (((rationalToComplexBettiCoefficients B).val.2.1 k)
          ((HomologicalComplex.homologyMapIso (singularCochainULiftIso ℚ B).1 k).inv
            ((integralCoefficientMap B k).hom ((cochainModelComparison ℤ B k).hom a)))) := by
    have h := congrArg (fun F => F ((HomologicalComplex.homologyMapIso
      (singularCochainULiftIso ℚ B).1 k).inv
        ((integralCoefficientMap B k).hom ((cochainModelComparison ℤ B k).hom a)))) h3m
    exact h
  have hR : ((ModuleCat.restrictScalars (algebraMap ℚ ℂ)).map
        (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ (ULift ℂ)) (k := ℂ)
          (M := ModuleCat.of ℂ (ULift ℂ)) g k))
      (((rationalToComplexBettiCoefficients B).val.2.1 k)
        ((HomologicalComplex.homologyMapIso (singularCochainULiftIso ℚ B).1 k).inv
          ((integralCoefficientMap B k).hom ((cochainModelComparison ℤ B k).hom a)))) =
    (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ (ULift ℂ)) (k := ℂ)
        (M := ModuleCat.of ℂ (ULift ℂ)) g k)
      (((rationalToComplexBettiCoefficients B).val.2.1 k)
        ((HomologicalComplex.homologyMapIso (singularCochainULiftIso ℚ B).1 k).inv
          ((integralCoefficientMap B k).hom ((cochainModelComparison ℤ B k).hom a)))) := rfl
  have h4m := (singularCochainULiftIso_naturality ℂ g).2 k
  have e4 : (HomologicalComplex.homologyMapIso (singularCochainULiftIso ℂ A).1 k).hom
        ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ (ULift ℂ)) (k := ℂ)
            (M := ModuleCat.of ℂ (ULift ℂ)) g k)
          (((rationalToComplexBettiCoefficients B).val.2.1 k)
            ((HomologicalComplex.homologyMapIso (singularCochainULiftIso ℚ B).1 k).inv
              ((integralCoefficientMap B k).hom ((cochainModelComparison ℤ B k).hom a))))) =
      (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
          (M := ModuleCat.of ℂ ℂ) g k)
        ((HomologicalComplex.homologyMapIso (singularCochainULiftIso ℂ B).1 k).hom
          (((rationalToComplexBettiCoefficients B).val.2.1 k)
            ((HomologicalComplex.homologyMapIso (singularCochainULiftIso ℚ B).1 k).inv
              ((integralCoefficientMap B k).hom ((cochainModelComparison ℤ B k).hom a))))) := by
    have h := congrArg (fun F => F (((rationalToComplexBettiCoefficients B).val.2.1 k)
      ((HomologicalComplex.homologyMapIso (singularCochainULiftIso ℚ B).1 k).inv
        ((integralCoefficientMap B k).hom ((cochainModelComparison ℤ B k).hom a))))) h4m
    exact h
  simp only [complexIntegralClass]
  rw [h1, hforget, e2, e3, hR, e4]

/-- The canonical expansion of the complex image of an integral singular class:
the cochain-model comparison and the integral-to-rational coefficient map, lifted
to ULift rational coefficients, changed to complex coefficients, and read in plain
complex singular cohomology. -/
theorem complexIntegralClass_eq (Y : TopCat.{0}) (k : ℕ)
    (a : AlgebraicTopology.Singular.Cohomology ℤ Y k) :
    complexIntegralClass Y k a =
      (HomologicalComplex.homologyMapIso (singularCochainULiftIso ℂ Y).1 k).hom
        (((rationalToComplexBettiCoefficients Y).val.2.1 k)
          ((HomologicalComplex.homologyMapIso (singularCochainULiftIso ℚ Y).1 k).inv
            ((integralCoefficientMap Y k).hom ((cochainModelComparison ℤ Y k).hom a)))) := by
  rfl

end HodgeAtoms
