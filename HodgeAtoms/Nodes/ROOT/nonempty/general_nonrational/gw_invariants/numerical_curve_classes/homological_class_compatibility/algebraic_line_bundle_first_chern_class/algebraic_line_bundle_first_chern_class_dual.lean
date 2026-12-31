module

public meta import HodgeAtoms.Blueprint.Attr











public import TauCeti.AlgebraicGeometry.LineBundle.Dual
public import TauCeti.AlgebraicGeometry.VectorBundle.Determinant.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.algebraic_line_bundle_first_chern_class_trivial
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.algebraic_line_bundle_first_chern_class_tensor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.projective_line_chern_euler_degree.chern_class_of_iso
@[expose] public section

open AlgebraicGeometry CategoryTheory TopologicalSpace
open TopologicalSpace.Opens
open scoped Manifold ContDiff

namespace HodgeAtoms



@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.algebraic_line_bundle_first_chern_class_dual"]
theorem algebraicLineBundleFirstChernClass_dual
    (Y : Over (Spec ↧ℂ)) (d : ℕ) [SmoothOfRelativeDimension d Y.hom]
    [T2Space (ComplexPoint Y)] [SecondCountableTopology (ComplexPoint Y)]
    (L : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.left) :
    algebraicLineBundleFirstChernClass Y d
      (TauCeti.AlgebraicGeometry.InvertibleSheaf.dual L) =
      -algebraicLineBundleFirstChernClass Y d L := by
  have hIso :
      algebraicLineBundleFirstChernClass Y d
          (TauCeti.AlgebraicGeometry.InvertibleSheaf.tensorProduct L
            (TauCeti.AlgebraicGeometry.InvertibleSheaf.dual L)) =
        algebraicLineBundleFirstChernClass Y d
          (TauCeti.AlgebraicGeometry.InvertibleSheaf.trivial Y.left) := by
    apply algebraicLineBundleFirstChernClass_of_iso
    exact ⟨TauCeti.AlgebraicGeometry.InvertibleSheaf.tensorDualIsoSheaf L⟩
  have hTensor := algebraicLineBundleFirstChernClass_tensor Y d L
    (TauCeti.AlgebraicGeometry.InvertibleSheaf.dual L)
  rw [hIso, algebraicLineBundleFirstChernClass_trivial] at hTensor
  exact eq_neg_of_add_eq_zero_left (by simpa [add_comm] using hTensor.symm)

end HodgeAtoms
