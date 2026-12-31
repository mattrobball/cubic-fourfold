module
public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.cotangent_sheaf_cohomology.line_bundle_cohomology.cubic_hypersurface_twist_exact_sequence.twist_square.untwisted_section_action_direct
public import HodgeAtoms.Nodes.Concepts.DefiningSectionInducedTwistMultiplication

public section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms

attribute [local instance] MvPolynomial.gradedAlgebra

/-- After identifying the degree-zero twisting sheaf with the structure sheaf, the untwisted
map induced by a cubic acts on local sections by pointwise multiplication by that cubic. -/
@[blueprint "twist_square_untwisted_section_action"]
theorem definingSectionInducedTwistMultiplication_zero_app
    (F : MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
    (U : (Proj (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ)).Opens)
    (t : Γ(Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) (0 - 3), U))
    (x : U) :
    (Scheme.Modules.Hom.app (X := Proj (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ))
      (Proj.unitIsoTwistingSheafZero
        (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ)).hom U
      ((HodgeAtoms.definingSectionInducedTwistMultiplication F 0 ≫
        (Proj.unitIsoTwistingSheafZero
          (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ)).inv).app U t)).val x =
      (Proj.toTwistingSheaf (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ)
        (j := 3) rfl U F).val x * t.val x := by
  have hcancel :
      Scheme.Modules.Hom.app
          (X := Proj (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ))
          (Proj.unitIsoTwistingSheafZero (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ)).hom U
        (Scheme.Modules.Hom.app
          (X := Proj (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ))
          (HodgeAtoms.definingSectionInducedTwistMultiplication F 0 ≫
            (Proj.unitIsoTwistingSheafZero (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ)).inv)
          U t) =
      Scheme.Modules.Hom.app
        (X := Proj (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ))
        (HodgeAtoms.definingSectionInducedTwistMultiplication F 0) U t := by
    change Scheme.Modules.Hom.app
        (X := Proj (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ))
        (Proj.unitIsoTwistingSheafZero
          (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ)).hom U
      (Scheme.Modules.Hom.app
        (X := Proj (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ))
        (Proj.unitIsoTwistingSheafZero
          (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ)).inv U
        (Scheme.Modules.Hom.app
          (X := Proj (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ))
          (HodgeAtoms.definingSectionInducedTwistMultiplication F 0) U t)) = _
    simp
  have hcancelx :=
    congrArg (fun z : Γ(Proj.twistingSheaf
      (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) 0, U) => z.val x) hcancel
  rw [hcancelx]
  exact definingSectionInducedTwistMultiplication_zero_direct_app F U t x

end HodgeAtoms
