module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class
import all HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_space_degree
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_space_degree
import Mathlib.Algebra.Homology.ShortComplex.Linear
import Mathlib.Geometry.Manifold.Instances.UnitsOfNormedAlgebra

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms

/-- Isomorphic algebraic invertible sheaves have the same integral first Chern class. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.projective_line_chern_euler_degree.chern_class_of_iso"]
theorem algebraicLineBundleFirstChernClass_of_iso
    (Y : Over (Spec ↧ℂ)) (d : ℕ) [SmoothOfRelativeDimension d Y.hom]
    [T2Space (ComplexPoint Y)] [SecondCountableTopology (ComplexPoint Y)]
    {L M : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.left}
    (h : Nonempty (L.obj ≅ M.obj)) :
    algebraicLineBundleFirstChernClass Y d L = algebraicLineBundleFirstChernClass Y d M := by
  obtain ⟨e⟩ := h
  have hclass := lineBundleClass_eq_of_invertibleSheaf_iso Y d L M e
  dsimp only [algebraicLineBundleFirstChernClass, integralFirstChernClass, exponentialChernClass]
  rw [hclass]

end HodgeAtoms

end
