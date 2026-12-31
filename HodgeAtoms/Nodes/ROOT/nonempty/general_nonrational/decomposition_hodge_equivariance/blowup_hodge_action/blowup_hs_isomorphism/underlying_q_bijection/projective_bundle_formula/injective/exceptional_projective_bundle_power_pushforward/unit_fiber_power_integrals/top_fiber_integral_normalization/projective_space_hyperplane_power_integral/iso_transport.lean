module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.rational_fundamental_class
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.integral_coefficient_map
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison
public import TauCeti.AlgebraicTopology.Cohomology.Kronecker
public import TauCeti.AlgebraicGeometry.LineBundle.Pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.rational_fundamental_class.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.algebraic_line_bundle_first_chern_class_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.projective_line_chern_euler_degree.chern_class_of_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.section_divisor_class_independent.fiber_divisor_resolved_class.analytic_chern_helpers
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.api.singularCohomologyCupPower_singularKronecker_map

public section

open AlgebraicGeometry CategoryTheory AlgebraicTopology

namespace HodgeAtoms

/-- The top power of the rational first Chern class of an invertible sheaf, evaluated on the
rational fundamental class, does not change along an isomorphism of smooth projective integral
complex schemes that matches the invertible sheaves. -/
theorem topChernPower_kronecker_of_iso (N : ℕ) (X Y : Over (Spec (CommRingCat.of ℂ)))
    [AlgebraicGeometry.IsIntegral X.left] [AlgebraicGeometry.IsIntegral Y.left]
    [IsProjective X.hom] [IsProjective Y.hom]
    [SmoothOfRelativeDimension N X.hom] [SmoothOfRelativeDimension N Y.hom]
    [T2Space (ComplexPoint X)] [SecondCountableTopology (ComplexPoint X)]
    [T2Space (ComplexPoint Y)] [SecondCountableTopology (ComplexPoint Y)]
    (e : X ≅ Y) (M : TauCeti.AlgebraicGeometry.InvertibleSheaf X.left)
    (L : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.left)
    (h : Nonempty (((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback e.hom.left).obj L).obj ≅
      M.obj)) :
    ((TopCat.of (ComplexPoint X)).singularKronecker (R := ModuleCat.of ℚ ℚ)
        (M := ModuleCat.of ℚ ℚ) ℚ (2 * N)
        ((singularCohomologyCupPower (TopCat.of (ComplexPoint X))
          ((integralCoefficientMap (TopCat.of (ComplexPoint X)) 2).hom
            ((cochainModelComparison ℤ (TopCat.of (ComplexPoint X)) 2).hom
              (algebraicLineBundleFirstChernClass X N M)))).1 N)).hom
        (rationalFundamentalClass N X) =
      ((TopCat.of (ComplexPoint Y)).singularKronecker (R := ModuleCat.of ℚ ℚ)
        (M := ModuleCat.of ℚ ℚ) ℚ (2 * N)
        ((singularCohomologyCupPower (TopCat.of (ComplexPoint Y))
          ((integralCoefficientMap (TopCat.of (ComplexPoint Y)) 2).hom
            ((cochainModelComparison ℤ (TopCat.of (ComplexPoint Y)) 2).hom
              (algebraicLineBundleFirstChernClass Y N L)))).1 N)).hom
        (rationalFundamentalClass N Y) := by
  let f : TopCat.of (ComplexPoint X) ⟶ TopCat.of (ComplexPoint Y) :=
    TopCat.ofHom (Point.continuousMap e.hom)
  have hc : algebraicLineBundleFirstChernClass X N M =
      AlgebraicTopology.Singular.cohomologyMap ℤ 2 f (algebraicLineBundleFirstChernClass Y N L) :=
    ((algebraicLineBundleFirstChernClass_pullback X Y N N e.hom L).trans
      (algebraicLineBundleFirstChernClass_of_iso X N h)).symm
  have hx := integralCoefficientMap_cochainModelComparison_natural 2 f
    (algebraicLineBundleFirstChernClass Y N L)
  rw [hc, hx]
  refine (singularCohomologyCupPower_singularKronecker_map f _ N _).trans ?_
  congr 1
  exact rationalFundamentalClass_map_iso N X Y e

end HodgeAtoms
