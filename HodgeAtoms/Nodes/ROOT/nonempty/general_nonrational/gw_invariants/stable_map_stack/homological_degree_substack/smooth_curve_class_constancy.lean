module
public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Topology.LocallyConstant.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.complex_fiber_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.smooth_integral_complex_points_connected
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.smooth_curve_family_continuity
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.continuous_family_fiber_class_local_constancy
@[expose] public section
open AlgebraicGeometry CategoryTheory
namespace HodgeAtoms

/-- Integral homology classes of marked-map fibers are locally constant on the analytic
space of points of a smooth complex curve, hence equal at any two points of an integral base. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.smooth_curve_class_constancy"]
theorem smooth_curve_class_constancy
    (Y B : Over (Spec (CommRingCat.of ℂ)))
    [Smooth Y.hom] [IsProjective Y.hom] [ConnectedSpace Y.left]
    [AlgebraicGeometry.IsIntegral B.left] [QuasiCompact B.hom] [SmoothOfRelativeDimension 1 B.hom]
    (n : ℕ) (ξ : Stack.MarkedMapObject Y.hom B.hom n) :
    IsLocallyConstant (complexFiberClass Y B n ξ) ∧
      ∀ b b' : ComplexPoint B, complexFiberClass Y B n ξ b = complexFiberClass Y B n ξ b' := by
  have : Smooth B.hom := SmoothOfRelativeDimension.smooth 1 B.hom
  have : LocallyPathConnectedSpace (ComplexPoint B) := ComplexPoint.locallyPathConnectedSpace B
  have hLocal : IsLocallyConstant (complexFiberClass Y B n ξ) := by
    rw [IsLocallyConstant.iff_exists_open]
    intro b₀
    obtain ⟨K, U, hUopen, hb₀U, Ψ, hΨcont, hRep⟩ :=
      smooth_curve_family_continuity Y B n ξ b₀
    have hBasis := path_connected_basis b₀
    obtain ⟨V, hV, hVU⟩ := hBasis.mem_iff.mp (hUopen.mem_nhds hb₀U)
    obtain ⟨W, hWopen, hb₀W, hWU, hWconst⟩ :=
      continuous_family_fiber_class_local_constancy Y U hUopen K Ψ hΨcont b₀ V hV hVU
    refine ⟨W, hWopen, hb₀W, ?_⟩
    intro b hbW
    have hbU := hWU hbW
    have e1 := hRep ⟨b, hbU⟩
    have e0 := hRep ⟨b₀, hb₀U⟩
    have e := hWconst ⟨b, hbU⟩ hbW
    exact e1.trans (e.trans e0.symm)
  have : ConnectedSpace (ComplexPoint B) := (smoothIntegralComplexPointsConnected B).2
  exact ⟨hLocal, hLocal.apply_eq_of_preconnectedSpace⟩

end HodgeAtoms
