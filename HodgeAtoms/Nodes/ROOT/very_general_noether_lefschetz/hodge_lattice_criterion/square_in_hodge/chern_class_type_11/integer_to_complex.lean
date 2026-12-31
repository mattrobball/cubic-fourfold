module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».singular_cohomology_coefficient_change
public import HodgeAtoms.Nodes.«def».singular_cohomology_coefficient_change.ulift_comparison
public import Mathlib.Analysis.Complex.Basic

public section

open CategoryTheory

attribute [local instance 2000] ModuleCat.Algebra.instLinear

namespace HodgeAtoms

/-- The map `H^k(T; ℤ) → H^k(T; ℂ)` on singular cohomology induced by the inclusion `ℤ → ℂ`,
read through the comparison of the plain and `ULift` singular cochain models. -/
noncomputable def integerToComplexCohomology (T : TopCat.{0}) (k : ℕ) :
    T.singularCohomology (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) k ⟶
      (ModuleCat.restrictScalars.{0} (Int.castRingHom ℂ)).obj
        (T.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k) :=
  ((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℤ) (ComplexShape.up ℕ) k).mapIso
      (HodgeAtoms.singularCochainULiftIso ℤ T).1).inv ≫
    (HodgeAtoms.singularCoefficientChange (Int.castRingHom ℂ) T).1.2 k ≫
      (ModuleCat.restrictScalars.{0} (Int.castRingHom ℂ)).map
        ((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℂ) (ComplexShape.up ℕ)
          k).mapIso (HodgeAtoms.singularCochainULiftIso ℂ T).1).hom

/-- Evaluate the integer-to-complex singular cohomology map through the two
plain and ULift comparisons and the coefficient homomorphism `ℤ → ℂ`. -/
theorem integerToComplexCohomology_apply
    (T : TopCat.{0}) (n : ℕ)
    (z : T.singularCohomology (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) n) :
    (integerToComplexCohomology T n).hom z =
      (((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℤ) (ComplexShape.up ℕ) n).mapIso
          (singularCochainULiftIso ℤ T).1).inv ≫
        (singularCoefficientChange (Int.castRingHom ℂ) T).1.2 n ≫
          (ModuleCat.restrictScalars.{0} (Int.castRingHom ℂ)).map
            ((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℂ) (ComplexShape.up ℕ)
              n).mapIso (singularCochainULiftIso ℂ T).1).hom).hom z := by
  rfl

end HodgeAtoms
