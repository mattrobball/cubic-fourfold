module

public meta import HodgeAtoms.Blueprint.Attr











public import TauCeti.AlgebraicGeometry.VectorBundle.Determinant.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.algebraic_vector_bundle_first_chern_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.algebraic_vector_bundle_first_chern_class.api
public section

open AlgebraicGeometry CategoryTheory TopologicalSpace
open TopologicalSpace.Opens
open scoped Manifold ContDiff

namespace HodgeAtoms



@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.algebraic_vector_bundle_first_chern_class_eq_determinant"]
theorem algebraicVectorBundleFirstChernClass_eq_determinant
    (Y : Over (Spec ↧ℂ)) (d r : ℕ) [SmoothOfRelativeDimension d Y.hom]
    [T2Space (ComplexPoint Y)] [SecondCountableTopology (ComplexPoint Y)]
    (E : TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank Y.left r) :
    algebraicVectorBundleFirstChernClass Y d r E =
      algebraicLineBundleFirstChernClass Y d
        ((TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.determinant Y.left r).obj E) := by
  exact algebraicVectorBundleFirstChernClass_def Y d r E

end HodgeAtoms
