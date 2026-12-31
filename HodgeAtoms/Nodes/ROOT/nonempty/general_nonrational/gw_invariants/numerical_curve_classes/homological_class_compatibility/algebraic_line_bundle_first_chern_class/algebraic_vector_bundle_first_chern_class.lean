module

public meta import HodgeAtoms.Blueprint.Attr











public import TauCeti.AlgebraicGeometry.VectorBundle.Determinant.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class
public section

open AlgebraicGeometry CategoryTheory TopologicalSpace
open TopologicalSpace.Opens
open scoped Manifold ContDiff

namespace HodgeAtoms



@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.algebraic_vector_bundle_first_chern_class"]
noncomputable def algebraicVectorBundleFirstChernClass
    (Y : Over (Spec ↧ℂ)) (d r : ℕ) [SmoothOfRelativeDimension d Y.hom]
    [T2Space (ComplexPoint Y)] [SecondCountableTopology (ComplexPoint Y)]
    (E : TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank Y.left r) :
    AlgebraicTopology.Singular.Cohomology ℤ (TopCat.of (ComplexPoint Y)) 2 :=
  algebraicLineBundleFirstChernClass Y d
    ((TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.determinant Y.left r).obj E)

end HodgeAtoms
