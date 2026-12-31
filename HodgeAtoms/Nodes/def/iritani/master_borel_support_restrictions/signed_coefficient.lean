module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».singular_cohomology_coefficient_change
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_classes.singular_cohomology_ulift_equiv
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_classes.singular_cohomology_ulift_equiv.api
public import SymplecticGeometry.AlgebraicTopology.Cohomology.IntegralCohomologyULift
public import Mathlib.Analysis.Complex.Basic

public noncomputable section

open CategoryTheory

namespace HodgeAtoms

/-- A sign on an integral class cancels the same sign after extension to complex
coefficients, with the result expressed using the comparison for integral cup products. -/
theorem signed_coefficient_image (X : TopCat.{0}) (d k : ℕ)
    (x : X.singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) d) :
    (-1 : ℂ) ^ k • singularCohomologyULiftEquiv ℂ X d
      (((singularCoefficientChange (Int.castRingHom ℂ) X).1.2 d).hom ((-1 : ℤ) ^ k • x)) =
      ((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℂ) (ComplexShape.up ℕ) d).mapIso
        (singularCochainULiftIso ℂ X).1).hom
          (((singularCoefficientChange (Int.castRingHom ℂ) X).1.2 d).hom
            ((X.uliftIntegralCohomologyIso d).inv ((X.uliftIntegralCohomologyIso d).hom x))) := by
  let c : X.singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
      (ModuleCat.of ℤ (ULift.{0} ℤ)) d →+ X.singularCohomology (ModuleCat.of ℂ ℂ) ℂ
        (ModuleCat.of ℂ ℂ) d :=
    (singularCohomologyULiftEquiv ℂ X d).toLinearMap.toAddMonoidHom.comp
      (((singularCoefficientChange (Int.castRingHom ℂ) X).1.2 d).hom.toAddMonoidHom)
  have cancel : (-1 : ℂ) ^ k • c ((-1 : ℤ) ^ k • x) = c x := by
    rw [map_zsmul c, ← Int.cast_smul_eq_zsmul ℂ, Int.cast_pow, Int.cast_neg, Int.cast_one,
      smul_smul, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_smul]
  refine cancel.trans ?_
  rw [Iso.hom_inv_id_apply]
  exact singularCohomologyULiftEquiv_apply ℂ X d
    (((singularCoefficientChange (Int.castRingHom ℂ) X).1.2 d).hom x)

end HodgeAtoms
