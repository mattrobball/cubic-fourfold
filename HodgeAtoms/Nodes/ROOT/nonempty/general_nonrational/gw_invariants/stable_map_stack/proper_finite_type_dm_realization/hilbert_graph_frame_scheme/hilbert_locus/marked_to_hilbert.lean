module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.hilbert_locus.smooth_disjoint_section_tuple_locus_public.markedOpen

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms.HilbertGraph

universe u

/-- Forget the markings and map from the unmarked locus to the ambient scheme. -/
@[blueprint "HodgeAtoms.HilbertGraph.markedToHilbert"]
def markedToHilbert {Z L S : Scheme.{u}} {π : Z ⟶ L} {n : ℕ}
    [LocallyOfFinitePresentation π] (D : MarkedIncidence π n)
    (inclusion : L ⟶ S) : (D.locus : Scheme) ⟶ S :=
  D.forget ≫ inclusion

end HodgeAtoms.HilbertGraph
