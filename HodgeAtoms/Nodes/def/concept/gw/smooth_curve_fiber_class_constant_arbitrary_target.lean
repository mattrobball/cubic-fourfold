module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.complex_fiber_class
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.Topology.LocallyConstant.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.smooth_integral_complex_points_connected
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.smooth_curve_family_class_locally_constant

public section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms

@[blueprint "smooth_curve_fiber_class_constant_arbitrary_target"]
theorem smoothCurveFiberClassConstantArbitraryTarget
    (Y B : Over (Spec (CommRingCat.of ℂ)))
    [IsIntegral B.left] [QuasiCompact B.hom] [SmoothOfRelativeDimension 1 B.hom]
    (n : ℕ) (ξ : Stack.MarkedMapObject Y.hom B.hom n) :
    ∀ b b' : ComplexPoint B, complexFiberClass Y B n ξ b = complexFiberClass Y B n ξ b' := by
  have hLocal : IsLocallyConstant (complexFiberClass Y B n ξ) := by
    rw [IsLocallyConstant.iff_exists_open]
    intro b₀
    obtain ⟨U, hU, hb₀U, hconst⟩ :=
      smoothCurveFamily_class_locally_constant Y B n ξ b₀
    exact ⟨U, hU, hb₀U, hconst⟩
  have : Smooth B.hom := SmoothOfRelativeDimension.smooth 1 B.hom
  have : ConnectedSpace (ComplexPoint B) := (smoothIntegralComplexPointsConnected B).2
  exact hLocal.apply_eq_of_preconnectedSpace

end HodgeAtoms
