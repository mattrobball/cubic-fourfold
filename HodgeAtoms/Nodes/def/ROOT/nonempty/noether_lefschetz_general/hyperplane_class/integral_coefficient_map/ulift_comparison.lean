module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.integral_coefficient_map
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.integral_coefficient_map.api

public section

open CategoryTheory AlgebraicTopology TauCeti

namespace HodgeAtoms

/-- The integral-to-rational coefficient map after the comparison of lifted with plain integral
coefficients is the comparison of lifted with plain rational coefficients after the change of
coefficients along `ℤ → ℚ`. -/
theorem integralCoefficientMap_ulift {X : TopCat.{0}} (k : ℕ)
    (a : X.singularCohomology (ModuleCat.of ℤ (ULift ℤ)) ℤ (ModuleCat.of ℤ (ULift ℤ)) k) :
    (integralCoefficientMap X k).hom
        (((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℤ) (ComplexShape.up ℕ) k).mapIso
          (singularCochainULiftIso ℤ X).1).hom a) =
      ((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℚ) (ComplexShape.up ℕ) k).mapIso
        (singularCochainULiftIso ℚ X).1).hom
        ((singularCoefficientChange (Int.castRingHom ℚ) X).1.2 k a) := by
  have step1 : ((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℤ) (ComplexShape.up ℕ) k).mapIso
        (singularCochainULiftIso ℤ X).1).hom ≫ integralCoefficientMap X k =
      HomologicalComplex.homologyMap
          ((singularCoefficientChange (Int.castRingHom ℚ) X).1.1 ≫
            ((ModuleCat.restrictScalars (Int.castRingHom ℚ)).mapHomologicalComplex
              (ComplexShape.up ℕ)).map (singularCochainULiftIso ℚ X).1.hom) k ≫
        (((X.singularCochainComplex (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ)).sc k).mapHomologyIso
          (ModuleCat.restrictScalars (Int.castRingHom ℚ))).hom := by
    have hUZ : ((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℤ)
          (ComplexShape.up ℕ) k).mapIso (singularCochainULiftIso ℤ X).1).hom =
        HomologicalComplex.homologyMap (singularCochainULiftIso ℤ X).1.hom k := rfl
    rw [integralCoefficientMap_eq, ← Category.assoc, hUZ,
      ← HomologicalComplex.homologyMap_comp]
    congr 1
    exact congrArg (fun F => HomologicalComplex.homologyMap F k)
      (by rw [← Category.assoc, Iso.hom_inv_id, Category.id_comp])
  have step3 : HomologicalComplex.homologyMap
        (((ModuleCat.restrictScalars (Int.castRingHom ℚ)).mapHomologicalComplex
          (ComplexShape.up ℕ)).map (singularCochainULiftIso ℚ X).1.hom) k ≫
        (((X.singularCochainComplex (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ)).sc k).mapHomologyIso
          (ModuleCat.restrictScalars (Int.castRingHom ℚ))).hom =
      (((X.singularCochainComplex (ModuleCat.of ℚ (ULift ℚ)) ℚ
          (ModuleCat.of ℚ (ULift ℚ))).sc k).mapHomologyIso
          (ModuleCat.restrictScalars (Int.castRingHom ℚ))).hom ≫
        (ModuleCat.restrictScalars (Int.castRingHom ℚ)).map
          (HomologicalComplex.homologyMap (singularCochainULiftIso ℚ X).1.hom k) :=
    ShortComplex.mapHomologyIso_hom_naturality
      (S₁ := ((X.singularCochainComplex (ModuleCat.of ℚ (ULift ℚ)) ℚ
        (ModuleCat.of ℚ (ULift ℚ))).sc k))
      (S₂ := ((X.singularCochainComplex (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ)).sc k))
      ((HomologicalComplex.shortComplexFunctor (ModuleCat.{0} ℚ) (ComplexShape.up ℕ) k).map
        (singularCochainULiftIso ℚ X).1.hom)
      (ModuleCat.restrictScalars (Int.castRingHom ℚ))
  have hleft := congrArg (fun F => F.hom a) step1
  rw [HomologicalComplex.homologyMap_comp] at hleft
  have hmid := congrArg (fun F => F.hom
    (HomologicalComplex.homologyMap
      ((singularCoefficientChange (Int.castRingHom ℚ) X).1.1) k a)) step3
  have hchange := (singularCoefficientChange (Int.castRingHom ℚ) X).2.2 k
  simp only [ModuleCat.comp_apply] at hleft hmid
  rw [hchange]
  exact hleft.trans (hmid.trans (by rfl))

end HodgeAtoms
