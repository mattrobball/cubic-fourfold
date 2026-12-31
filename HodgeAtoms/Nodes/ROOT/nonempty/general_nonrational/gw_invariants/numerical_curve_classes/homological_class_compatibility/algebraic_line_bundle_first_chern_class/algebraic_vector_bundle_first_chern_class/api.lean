module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.algebraic_vector_bundle_first_chern_class
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.algebraic_vector_bundle_first_chern_class

public section

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace HodgeAtoms

/-- The first Chern class of a vector bundle is the first Chern class of its determinant line
bundle. -/
theorem algebraicVectorBundleFirstChernClass_def
    (Y : Over (Spec ↧ℂ)) (d r : ℕ) [SmoothOfRelativeDimension d Y.hom]
    [T2Space (ComplexPoint Y)] [SecondCountableTopology (ComplexPoint Y)]
    (E : TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank Y.left r) :
    algebraicVectorBundleFirstChernClass Y d r E =
      algebraicLineBundleFirstChernClass Y d
        ((TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.determinant Y.left r).obj E) := by
  unfold algebraicVectorBundleFirstChernClass
  rfl

end HodgeAtoms
