module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.complexify
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.complexify.api
import HodgeAtoms.Nodes.«def».singular_cohomology_coefficient_change.ulift_naturality
import HodgeAtoms.Nodes.«def».singular_cohomology_coefficient_change.naturality

public section

open CategoryTheory

namespace HodgeAtoms

/-- Rational-to-complex cohomology change commutes with pullback along every continuous
map of spaces in universe `0`, in every degree. -/
@[blueprint "ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.complexify.naturality"]
theorem rationalToComplexCohomology_naturality {X Y : TopCat.{0}} (g : X ⟶ Y) (n : ℕ)
    (y : Y.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) n) :
    (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
        (M := ModuleCat.of ℂ ℂ) g n).hom (rationalToComplexCohomology Y n y) =
      rationalToComplexCohomology X n
        ((TopCat.singularCohomologyMap (R := ModuleCat.of ℚ ℚ) (k := ℚ)
          (M := ModuleCat.of ℚ ℚ) g n).hom y) := by
  have hULiftNatQ :
      TopCat.singularCohomologyMap (R := ModuleCat.of ℚ (ULift.{0} ℚ)) (k := ℚ)
          (M := ModuleCat.of ℚ (ULift.{0} ℚ)) g n ≫
        ((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℚ) (ComplexShape.up ℕ) n).mapIso
          (singularCochainULiftIso ℚ X).1).hom =
      ((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℚ) (ComplexShape.up ℕ) n).mapIso
          (singularCochainULiftIso ℚ Y).1).hom ≫
        TopCat.singularCohomologyMap (R := ModuleCat.of ℚ ℚ) (k := ℚ)
          (M := ModuleCat.of ℚ ℚ) g n :=
    (singularCochainULiftIso_naturality ℚ g).2 n
  have hULiftNatC :
      TopCat.singularCohomologyMap (R := ModuleCat.of ℂ (ULift.{0} ℂ)) (k := ℂ)
          (M := ModuleCat.of ℂ (ULift.{0} ℂ)) g n ≫
        ((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℂ) (ComplexShape.up ℕ) n).mapIso
          (singularCochainULiftIso ℂ X).1).hom =
      ((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℂ) (ComplexShape.up ℕ) n).mapIso
          (singularCochainULiftIso ℂ Y).1).hom ≫
        TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
          (M := ModuleCat.of ℂ ℂ) g n :=
    (singularCochainULiftIso_naturality ℂ g).2 n
  have hULiftInvQ :
      TopCat.singularCohomologyMap (R := ModuleCat.of ℚ ℚ) (k := ℚ)
          (M := ModuleCat.of ℚ ℚ) g n ≫
        ((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℚ) (ComplexShape.up ℕ) n).mapIso
          (singularCochainULiftIso ℚ X).1).inv =
      ((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℚ) (ComplexShape.up ℕ) n).mapIso
          (singularCochainULiftIso ℚ Y).1).inv ≫
        TopCat.singularCohomologyMap (R := ModuleCat.of ℚ (ULift.{0} ℚ)) (k := ℚ)
          (M := ModuleCat.of ℚ (ULift.{0} ℚ)) g n := by
    rw [Iso.comp_inv_eq, Category.assoc, hULiftNatQ, Iso.inv_hom_id_assoc]
  have hCoeffNat :
      TopCat.singularCohomologyMap (R := ModuleCat.of ℚ (ULift.{0} ℚ)) (k := ℚ)
          (M := ModuleCat.of ℚ (ULift.{0} ℚ)) g n ≫
        (singularCoefficientChange (algebraMap ℚ ℂ) X).1.2 n =
      (singularCoefficientChange (algebraMap ℚ ℂ) Y).1.2 n ≫
        (ModuleCat.restrictScalars.{0} (algebraMap ℚ ℂ)).map
          (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ (ULift.{0} ℂ)) (k := ℂ)
            (M := ModuleCat.of ℂ (ULift.{0} ℂ)) g n) :=
    (singularCoefficientChange_naturality (algebraMap ℚ ℂ) g).2 n
  rw [rationalToComplexCohomology_apply X n, rationalToComplexCohomology_apply Y n]
  have hMapEq :
      ((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℚ) (ComplexShape.up ℕ) n).mapIso
            (singularCochainULiftIso ℚ Y).1).inv ≫
          (singularCoefficientChange (algebraMap ℚ ℂ) Y).1.2 n ≫
          (ModuleCat.restrictScalars.{0} (algebraMap ℚ ℂ)).map
            ((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℂ) (ComplexShape.up ℕ) n).mapIso
              (singularCochainULiftIso ℂ Y).1).hom ≫
          (ModuleCat.restrictScalars.{0} (algebraMap ℚ ℂ)).map
            (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
              (M := ModuleCat.of ℂ ℂ) g n) =
        TopCat.singularCohomologyMap (R := ModuleCat.of ℚ ℚ) (k := ℚ)
            (M := ModuleCat.of ℚ ℚ) g n ≫
          ((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℚ) (ComplexShape.up ℕ) n).mapIso
            (singularCochainULiftIso ℚ X).1).inv ≫
          (singularCoefficientChange (algebraMap ℚ ℂ) X).1.2 n ≫
          (ModuleCat.restrictScalars.{0} (algebraMap ℚ ℂ)).map
            ((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℂ) (ComplexShape.up ℕ) n).mapIso
              (singularCochainULiftIso ℂ X).1).hom := by
    calc _
        = ((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℚ) (ComplexShape.up ℕ) n).mapIso
              (singularCochainULiftIso ℚ Y).1).inv ≫
            (singularCoefficientChange (algebraMap ℚ ℂ) Y).1.2 n ≫
            (ModuleCat.restrictScalars.{0} (algebraMap ℚ ℂ)).map
              (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ (ULift.{0} ℂ)) (k := ℂ)
                  (M := ModuleCat.of ℂ (ULift.{0} ℂ)) g n ≫
                ((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℂ) (ComplexShape.up ℕ) n).mapIso
                  (singularCochainULiftIso ℂ X).1).hom) := by
          rw [← Functor.map_comp, ← hULiftNatC]
      _ = ((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℚ) (ComplexShape.up ℕ) n).mapIso
              (singularCochainULiftIso ℚ Y).1).inv ≫
            ((singularCoefficientChange (algebraMap ℚ ℂ) Y).1.2 n ≫
              (ModuleCat.restrictScalars.{0} (algebraMap ℚ ℂ)).map
                (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ (ULift.{0} ℂ)) (k := ℂ)
                  (M := ModuleCat.of ℂ (ULift.{0} ℂ)) g n)) ≫
            (ModuleCat.restrictScalars.{0} (algebraMap ℚ ℂ)).map
              ((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℂ) (ComplexShape.up ℕ) n).mapIso
                (singularCochainULiftIso ℂ X).1).hom := by
          rw [Functor.map_comp, Category.assoc]
      _ = (((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℚ) (ComplexShape.up ℕ) n).mapIso
              (singularCochainULiftIso ℚ Y).1).inv ≫
            TopCat.singularCohomologyMap (R := ModuleCat.of ℚ (ULift.{0} ℚ)) (k := ℚ)
              (M := ModuleCat.of ℚ (ULift.{0} ℚ)) g n) ≫
            (singularCoefficientChange (algebraMap ℚ ℂ) X).1.2 n ≫
            (ModuleCat.restrictScalars.{0} (algebraMap ℚ ℂ)).map
              ((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℂ) (ComplexShape.up ℕ) n).mapIso
                (singularCochainULiftIso ℂ X).1).hom := by
          rw [← hCoeffNat, Category.assoc, Category.assoc]
      _ = _ := by
          rw [← hULiftInvQ, Category.assoc]
  exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hMapEq) y

end HodgeAtoms
