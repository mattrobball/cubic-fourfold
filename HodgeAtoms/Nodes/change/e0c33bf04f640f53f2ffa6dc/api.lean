module
public import HodgeAtoms.Nodes.change.e0c33bf04f640f53f2ffa6dc
import all HodgeAtoms.Nodes.change.e0c33bf04f640f53f2ffa6dc
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class
public import HodgeAtoms.Nodes.change.e0c33bf04f640f53f2ffa6dc.child1
public section
open CategoryTheory AlgebraicGeometry TopologicalSpace
open scoped Manifold ContDiff
namespace HodgeAtoms
/-- The real polarization class is the real coefficient image of the algebraic line bundle
first Chern class. -/
theorem realPolarizationClass_eq_change_of_algebraicLineBundleFirstChernClass
    (Y : AlgebraicGeometry.SmoothProjectiveComplexVariety) (d : ℕ)
    [SmoothOfRelativeDimension d Y.structureMap]
    [T2Space (ComplexPoint Y.over)] [SecondCountableTopology (ComplexPoint Y.over)]
    (hProjective : IsGrothendieckProjective Y.structureMap)
    (A : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.scheme)
    (hA : HodgeAtoms.IsAmple Y.scheme A) :
    realPolarizationClass Y d hProjective A hA =
      singularCohomologyChangeOfCoefficientsIntToReal (TopCat.of (ComplexPoint Y.over)) 2
        (algebraicLineBundleFirstChernClass Y.over d A) := by
  unfold realPolarizationClass
  rw [algebraicLineBundleFirstChernClass_eq_integralFirstChernClass]
end HodgeAtoms
