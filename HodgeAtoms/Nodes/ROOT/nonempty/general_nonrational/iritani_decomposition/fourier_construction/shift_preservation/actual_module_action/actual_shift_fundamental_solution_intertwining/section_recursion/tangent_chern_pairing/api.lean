module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.tangent_first_chern_class
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.tangent_first_chern_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.integral_homology_and_kronecker_pairing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.pairing_eq_singular_kronecker

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false

/-- The anticanonical degree of a homology class is its pairing with the first Chern class of the
tangent bundle. -/
theorem tangentFirstChernClass_pairing (Y : Over (Spec (CommRingCat.of ℂ))) (d : ℕ)
    [AlgebraicGeometry.IsIntegral Y.left] [IsProjective Y.hom] [SmoothOfRelativeDimension d Y.hom]
    (β : Singular.IntegralSingularHomology 2 (ComplexPoint Y)) :
    (tangentFirstChernClass Y d).2.2 β =
      ((TopCat.of (ComplexPoint Y)).integralKronecker 2
        (((TopCat.of (ComplexPoint Y)).integralCohomologyEquiv 2).symm
          ((cochainModelComparison ℤ (TopCat.of (ComplexPoint Y)) 2).hom
            (tangentFirstChernClass Y d).1)))
        (IntegralKronecker.homologyComparison (TopCat.of (ComplexPoint Y)) 2 β) :=
  (IntegralKronecker.pairing_eq_singularKronecker (TopCat.of (ComplexPoint Y)) 2
    (tangentFirstChernClass Y d).1 β).symm

end HodgeAtoms
