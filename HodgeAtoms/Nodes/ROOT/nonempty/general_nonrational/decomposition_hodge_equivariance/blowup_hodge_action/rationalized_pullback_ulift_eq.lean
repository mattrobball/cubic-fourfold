module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».singular_cohomology_coefficient_change
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_classes.singular_cohomology_ulift_equiv
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.integral_coefficient_map
import HodgeAtoms.Nodes.«def».singular_cohomology_coefficient_change.ulift_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_classes.singular_cohomology_ulift_equiv.api
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.integral_coefficient_map.api
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.integral_coefficient_map.ulift_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.smooth_cubic.coefficients.rational_line
import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.smooth_cubic.coefficient_naturality

public section

noncomputable section

open CategoryTheory

attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance 2000] ModuleCat.Algebra.instLinear
open scoped TensorProduct DirectSum

set_option backward.isDefEq.respectTransparency false

namespace HodgeAtoms

theorem rationalized_pullback_ulift_eq {X Y : TopCat.{0}} (f : X ⟶ Y)
    (e : Y.singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
      (ModuleCat.of ℤ (ULift.{0} ℤ)) 2)
    (w : X.singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
      (ModuleCat.of ℤ (ULift.{0} ℤ)) 2)
    (he : (TopCat.singularCohomologyMap (R := ModuleCat.of ℤ (ULift.{0} ℤ)) (k := ℤ)
      (M := ModuleCat.of ℤ (ULift.{0} ℤ)) f 2).hom e = w) :
    (TopCat.singularCohomologyMap (R := ModuleCat.of ℚ ℚ) (k := ℚ)
        (M := ModuleCat.of ℚ ℚ) f 2).hom
      (HodgeAtoms.singularCohomologyULiftEquiv ℚ Y 2
        ((HodgeAtoms.singularCoefficientChange (Int.castRingHom ℚ) Y).1.2 2 e)) =
    (HodgeAtoms.integralCoefficientMap X 2).hom
      (HodgeAtoms.singularCohomologyULiftEquiv ℤ X 2 w) := by
  let EUZ (T : TopCat.{0}) :=
    ((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℤ) (ComplexShape.up ℕ) 2).mapIso
      (HodgeAtoms.singularCochainULiftIso ℤ T).1).hom
  have heRat : HodgeAtoms.singularCohomologyULiftEquiv ℚ Y 2
        ((HodgeAtoms.singularCoefficientChange (Int.castRingHom ℚ) Y).1.2 2 e) =
      (HodgeAtoms.integralCoefficientMap Y 2).hom (EUZ Y e) :=
    (HodgeAtoms.integralCoefficientMap_ulift (X := Y) 2 e).symm
  have hcoeffCP : (HodgeAtoms.integralCoefficientMap Y 2).hom (EUZ Y e) =
      HodgeAtoms.coefficientMap (Int.castRingHom ℚ) Y 2 (EUZ Y e) :=
    HodgeAtoms.integralCoefficientMap_eq_coefficientMap Y 2 _
  have hcommCP := HodgeAtoms.singularCohomologyMap_coefficientMap
    (Int.castRingHom ℚ) f 2 (EUZ Y e)
  have hmapCP : (TopCat.singularCohomologyMap (R := ModuleCat.of ℤ ℤ) (k := ℤ)
        (M := ModuleCat.of ℤ ℤ) f 2).hom (EUZ Y e) =
      (TopCat.singularCohomologyMap (R := ModuleCat.of ℤ ℤ) (k := ℤ)
        (M := ModuleCat.of ℤ ℤ) f 2).hom
          (HodgeAtoms.singularCohomologyULiftEquiv ℤ Y 2 e) := by
    rfl
  have hnatCP := HodgeAtoms.singularCohomologyULiftEquiv_map ℤ f 2 e
  have hcoeffY : HodgeAtoms.coefficientMap (Int.castRingHom ℚ) X 2
        (HodgeAtoms.singularCohomologyULiftEquiv ℤ X 2 w) =
      (HodgeAtoms.integralCoefficientMap X 2).hom
        (HodgeAtoms.singularCohomologyULiftEquiv ℤ X 2 w) :=
    (HodgeAtoms.integralCoefficientMap_eq_coefficientMap X 2 _).symm
  calc
    (TopCat.singularCohomologyMap (R := ModuleCat.of ℚ ℚ) (k := ℚ)
        (M := ModuleCat.of ℚ ℚ) f 2).hom
        (HodgeAtoms.singularCohomologyULiftEquiv ℚ Y 2
          ((HodgeAtoms.singularCoefficientChange (Int.castRingHom ℚ) Y).1.2 2 e)) =
      (TopCat.singularCohomologyMap (R := ModuleCat.of ℚ ℚ) (k := ℚ)
        (M := ModuleCat.of ℚ ℚ) f 2).hom ((HodgeAtoms.integralCoefficientMap Y 2).hom (EUZ Y e)) :=
        congrArg (fun x => (TopCat.singularCohomologyMap (R := ModuleCat.of ℚ ℚ) (k := ℚ)
          (M := ModuleCat.of ℚ ℚ) f 2).hom x) heRat
    _ = (TopCat.singularCohomologyMap (R := ModuleCat.of ℚ ℚ) (k := ℚ)
          (M := ModuleCat.of ℚ ℚ) f 2).hom
          (HodgeAtoms.coefficientMap (Int.castRingHom ℚ) Y 2 (EUZ Y e)) :=
        congrArg (fun x => (TopCat.singularCohomologyMap (R := ModuleCat.of ℚ ℚ) (k := ℚ)
          (M := ModuleCat.of ℚ ℚ) f 2).hom x) hcoeffCP
    _ = HodgeAtoms.coefficientMap (Int.castRingHom ℚ) X 2
          ((TopCat.singularCohomologyMap (R := ModuleCat.of ℤ ℤ) (k := ℤ)
            (M := ModuleCat.of ℤ ℤ) f 2).hom (EUZ Y e)) := hcommCP
    _ = HodgeAtoms.coefficientMap (Int.castRingHom ℚ) X 2
          ((TopCat.singularCohomologyMap (R := ModuleCat.of ℤ ℤ) (k := ℤ)
            (M := ModuleCat.of ℤ ℤ) f 2).hom
            (HodgeAtoms.singularCohomologyULiftEquiv ℤ Y 2 e)) :=
        congrArg (HodgeAtoms.coefficientMap (Int.castRingHom ℚ) X 2) hmapCP
    _ = HodgeAtoms.coefficientMap (Int.castRingHom ℚ) X 2
          (HodgeAtoms.singularCohomologyULiftEquiv ℤ X 2
            ((TopCat.singularCohomologyMap (R := ModuleCat.of ℤ (ULift.{0} ℤ)) (k := ℤ)
              (M := ModuleCat.of ℤ (ULift.{0} ℤ)) f 2).hom e)) :=
        congrArg (HodgeAtoms.coefficientMap (Int.castRingHom ℚ) X 2) hnatCP
    _ = HodgeAtoms.coefficientMap (Int.castRingHom ℚ) X 2
          (HodgeAtoms.singularCohomologyULiftEquiv ℤ X 2 w) :=
        congrArg (fun x => HodgeAtoms.coefficientMap (Int.castRingHom ℚ) X 2
          (HodgeAtoms.singularCohomologyULiftEquiv ℤ X 2 x)) he
    _ = (HodgeAtoms.integralCoefficientMap X 2).hom
          (HodgeAtoms.singularCohomologyULiftEquiv ℤ X 2 w) := hcoeffY

end HodgeAtoms
