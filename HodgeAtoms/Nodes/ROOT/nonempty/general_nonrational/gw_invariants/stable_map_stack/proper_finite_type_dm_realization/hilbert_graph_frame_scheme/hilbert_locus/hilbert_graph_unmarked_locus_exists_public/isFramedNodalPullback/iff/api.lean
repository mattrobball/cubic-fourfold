module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.genus_zero
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.hilbert_locus.hilbert_graph_unmarked_locus_exists_public.graphPullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.hilbert_locus.hilbert_graph_unmarked_locus_exists_public.isFramedNodalPullback
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.hilbert_locus.hilbert_graph_unmarked_locus_exists_public.isFramedNodalPullback

public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open TauCeti.AlgebraicGeometry (InvertibleSheaf AtWorstNodalOfRelativeDimensionOne)

namespace HodgeAtoms.HilbertGraph

/-- The four conditions which make up a framed nodal pullback. -/
theorem isFramedNodalPullback_iff {B Q X S T : Scheme.{0}} (q : Q ⟶ B) (L : InvertibleSheaf Q)
    (π : X ⟶ S) (p : X ⟶ Q) (s : S ⟶ B) (hp : p ≫ q = π ≫ s) (a : T ⟶ S)
    (hsq : CommSq (pullback.fst π a ≫ p) (pullback.snd π a) q (a ≫ s)) :
    isFramedNodalPullback q L π p s hp a ↔
      IsClosedImmersion (graphPullback π p s q hp a) ∧
        AtWorstNodalOfRelativeDimensionOne (pullback.snd π a) ∧
        Stack.GenusZero (pullback.snd π a) ∧
        IsIso ((Scheme.Modules.pushforwardBaseChange hsq).app L.obj) :=
  Iff.rfl

end HodgeAtoms.HilbertGraph
