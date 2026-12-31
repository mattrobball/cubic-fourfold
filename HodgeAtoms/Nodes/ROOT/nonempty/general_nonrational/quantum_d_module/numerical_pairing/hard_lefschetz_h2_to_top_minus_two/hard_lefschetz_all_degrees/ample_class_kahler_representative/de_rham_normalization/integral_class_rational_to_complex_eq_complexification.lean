module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.complexify
public import HodgeAtoms.Nodes.«def».singular_cohomology_coefficient_change
public import HodgeAtoms.Nodes.«def».singular_cohomology_coefficient_change.ulift_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.complexify.api
import HodgeAtoms.Nodes.«def».singular_cohomology_coefficient_change.tower

public section

open CategoryTheory AlgebraicTopology

namespace HodgeAtoms

/-- Coefficient tower collapse for an integral singular cohomology class: first
changing coefficients from the integers to the rationals and then to the complex
numbers by `rationalToComplexCohomology` agrees with changing coefficients
directly from the integers to the complex numbers, in the lifted (`ULift`)
cohomology model transported to plain complex cohomology. -/
@[blueprint "integral_class_rational_to_complex_eq_complexification"]
theorem integralClassRationalToComplexTower (X : TopCat.{0}) (n : ℕ)
    (e : X.singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
      (ModuleCat.of ℤ (ULift.{0} ℤ)) n) :
    rationalToComplexCohomology X n
        (((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℚ) (ComplexShape.up ℕ) n).mapIso
            (singularCochainULiftIso ℚ X).1).hom
          (((singularCoefficientChange (Int.castRingHom ℚ) X).1.2 n).hom e)) =
      (((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℂ) (ComplexShape.up ℕ) n).mapIso
          (singularCochainULiftIso ℂ X).1).hom
        (((singularCoefficientChange (Int.castRingHom ℂ) X).1.2 n).hom e)) := by
  have hRing : (algebraMap ℚ ℂ).comp (Int.castRingHom ℚ) = Int.castRingHom ℂ := by
    ext z
    simp
  rw [rationalToComplexCohomology_apply]
  simp only [ModuleCat.comp_apply, ModuleCat.restrictScalars.map_apply]
  have hInv : (((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℚ)
        (ComplexShape.up ℕ) n).mapIso (singularCochainULiftIso ℚ X).1).inv).hom
      ((((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℚ)
        (ComplexShape.up ℕ) n).mapIso (singularCochainULiftIso ℚ X).1).hom
        (((singularCoefficientChange (Int.castRingHom ℚ) X).1.2 n).hom e))) =
      ((singularCoefficientChange (Int.castRingHom ℚ) X).1.2 n).hom e :=
    Iso.hom_inv_id_apply _ _
  rw [hInv, singularCoefficientChange_tower X n (Int.castRingHom ℚ) (algebraMap ℚ ℂ) e,
    hRing]

end HodgeAtoms
