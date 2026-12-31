module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.hilbert_locus.hilbert_graph_unmarked_locus_exists_public.isFramedNodalPullback
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.hilbert_locus.hilbert_graph_unmarked_locus_exists_public.isFramedNodalPullback

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open TauCeti.AlgebraicGeometry

namespace HodgeAtoms.HilbertGraph

/-- A framed nodal pullback has an isomorphic base change map on global sections of the line
bundle. -/
theorem isFramedNodalPullback.isIso_pushforwardBaseChange {B Q X S T : Scheme.{0}} {q : Q ⟶ B}
    {L : InvertibleSheaf Q} {π : X ⟶ S} {p : X ⟶ Q} {s : S ⟶ B} {hp : p ≫ q = π ≫ s}
    {a : T ⟶ S} (h : isFramedNodalPullback q L π p s hp a)
    (hsq : CommSq (pullback.fst π a ≫ p) (pullback.snd π a) q (a ≫ s)) :
    IsIso ((Scheme.Modules.pushforwardBaseChange hsq).app L.obj) :=
  h.2.2.2

end HodgeAtoms.HilbertGraph
