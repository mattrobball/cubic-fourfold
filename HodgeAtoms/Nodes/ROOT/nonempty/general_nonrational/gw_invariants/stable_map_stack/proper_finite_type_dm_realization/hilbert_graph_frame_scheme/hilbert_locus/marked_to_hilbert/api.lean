module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.hilbert_locus.marked_to_hilbert
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.hilbert_locus.marked_to_hilbert

public section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open TauCeti.AlgebraicGeometry

namespace HodgeAtoms.HilbertGraph

/-- The marked-to-Hilbert morphism forgets the markings and then includes the unmarked locus. -/
theorem markedToHilbert_def {Z L S : Scheme.{u}} {π : Z ⟶ L} {n : ℕ}
    [LocallyOfFinitePresentation π] (D : MarkedIncidence π n)
    (inclusion : L ⟶ S) : markedToHilbert D inclusion = D.forget ≫ inclusion := by
  rfl

end HodgeAtoms.HilbertGraph
