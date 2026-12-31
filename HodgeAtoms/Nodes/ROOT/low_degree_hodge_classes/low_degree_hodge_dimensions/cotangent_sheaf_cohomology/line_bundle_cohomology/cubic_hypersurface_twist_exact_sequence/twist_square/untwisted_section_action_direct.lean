module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.DefiningSectionInducedTwistMultiplication
public import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.cotangent_sheaf_cohomology.line_bundle_cohomology.cubic_hypersurface_twist_exact_sequence.twist_square.defining_section_action
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Basic

public section

open AlgebraicGeometry

namespace HodgeAtoms

attribute [local instance] MvPolynomial.gradedAlgebra

/-- The direct map from the degree minus three twisting sheaf to the degree zero twisting
sheaf acts locally by multiplication by the cubic section. -/
theorem definingSectionInducedTwistMultiplication_zero_direct_app
    (F : MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
    (U : (Proj (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ)).Opens)
    (t : Γ(Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) (0 - 3), U))
    (x : U) :
    (Scheme.Modules.Hom.app (X := Proj (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ))
      (HodgeAtoms.definingSectionInducedTwistMultiplication F 0) U t).val x =
      (Proj.toTwistingSheaf (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ)
        (j := 3) rfl U F).val x * t.val x :=
  definingSectionInducedTwistMultiplication_app F 0 U t x

end HodgeAtoms
