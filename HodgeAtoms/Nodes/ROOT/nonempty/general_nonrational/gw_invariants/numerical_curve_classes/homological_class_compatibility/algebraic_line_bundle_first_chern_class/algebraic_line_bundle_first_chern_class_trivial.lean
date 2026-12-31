module

public meta import HodgeAtoms.Blueprint.Attr











public import TauCeti.AlgebraicGeometry.VectorBundle.Determinant.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class
import TauCeti.AlgebraicGeometry.LineBundle.TensorProduct
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.algebraic_line_bundle_first_chern_class_tensor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.projective_line_chern_euler_degree.chern_class_of_iso
public section

open AlgebraicGeometry CategoryTheory TopologicalSpace
open TopologicalSpace.Opens
open scoped Manifold ContDiff

namespace HodgeAtoms



@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.algebraic_line_bundle_first_chern_class_trivial"]
theorem algebraicLineBundleFirstChernClass_trivial
    (Y : Over (Spec ↧ℂ)) (d : ℕ) [SmoothOfRelativeDimension d Y.hom]
    [T2Space (ComplexPoint Y)] [SecondCountableTopology (ComplexPoint Y)] :
    algebraicLineBundleFirstChernClass Y d
      (TauCeti.AlgebraicGeometry.InvertibleSheaf.trivial Y.left) = 0 := by
  let O := TauCeti.AlgebraicGeometry.InvertibleSheaf.trivial Y.left
  let OO := O.tensorProduct O
  have hIso : Nonempty (OO.obj ≅ O.obj) :=
    ⟨TauCeti.AlgebraicGeometry.InvertibleSheaf.tensorTrivialLeftIsoSheaf O⟩
  have hClass := algebraicLineBundleFirstChernClass_of_iso Y d hIso
  have hTensor := algebraicLineBundleFirstChernClass_tensor Y d O O
  let c := algebraicLineBundleFirstChernClass Y d O
  have hc : c = c + c := hClass.symm.trans hTensor
  have hc' : c + 0 = c + c := by simpa using hc
  have hzero : 0 = c := add_left_cancel hc'
  exact hzero.symm

end HodgeAtoms
