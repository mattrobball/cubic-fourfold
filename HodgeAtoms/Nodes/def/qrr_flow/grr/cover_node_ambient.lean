module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.marked_point_equiv
import HodgeAtoms.Nodes.«def».qrr_flow.grr.boundary_marks
import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_dm_separated_finite_type
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.node_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.node_class.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.boundary_exists.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.cut_splitting
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_cuts_transport

public section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
open Stack
set_option backward.isDefEq.respectTransparency false

/-- The universal curve of stable maps with a distinguished marking admits a smoothing ambient.
The node class supplies an ambient even when the chosen splitting has empty moduli. -/
theorem qrrCoverNodeAmbient (A : SmoothProjectiveComplexVariety) (n : ℕ)
    (δ : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint A.over))
    (s : δ ≠ 0 ∨ 3 ≤ n + 1) :
    Nonempty (GWSmoothingAmbient (actualStabilizationStableRange A (n+1) δ s).2.val.2.1) := by
  let I : Finset (Fin n) := ∅
  obtain ⟨e, -, -⟩ := qrrFlowGRRBoundaryMarks I
  obtain ⟨C⟩ := oneNodeCut_exists A 0 δ δ (zero_add δ) (Fin.last I.card) 0 e
  obtain ⟨_, _, W, _, _, hC, π, hπ, _, _, B, _⟩ :=
    (C.splitClass_isNodeClass (zero_add δ)).exists_data
  obtain ⟨u, hu, ⟨c⟩, _⟩ := qrrMarkedPointEquiv A (n+1) δ s W
  let ρ := (actualStabilizationStableRange A (n+1) δ s).2.val.2.1
  obtain ⟨B', _⟩ := exists_transported_ambient (πp := ρ) (πq := π)
    (stableMapDMRealization_dm A (n+2) δ) hC u hu (by rw [hπ]; exact ⟨c⟩) B 0
  exact ⟨B'⟩

end HodgeAtoms
