module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_stack
public import HodgeAtoms.Nodes.«def».stack_layer.smooth_atlas
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.stable_marked_curve_schemes
import HodgeAtoms.Nodes.change.«4dc3bda2fc2f17511ff14076»

@[expose] public section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Stable marked-curve moduli schemes over the integers supply a smooth atlas of the
prestable marked-curve pseudofunctor. -/
@[blueprint "prestable_curve_base_smooth_atlas"]
theorem markedCurveStack_nonempty_smoothAtlas (n : ℕ) :
    Nonempty (SmoothAtlas (markedCurveStack.{u} n)) := by
  classical
  have hUniversal : ∀ m : {m : ℕ // 3 ≤ n + m},
      ∃ M : Over (Spec (CommRingCat.of (ULift.{u} ℤ))),
        Nonempty (universalStableMarkedCurve M (n + m.val)) := by
    intro m
    obtain ⟨M, _, U, _⟩ := stableMarkedCurveSchemes.{u} (n + m.val) m.property
    exact ⟨M, ⟨U⟩⟩
  choose M hM using hUniversal
  obtain ⟨A, _⟩ := genusZeroPrestableMarkedCurveStackHasSmoothAtlas n M
    (fun m => (hM m).some)
  exact ⟨A⟩

end HodgeAtoms.Stack
