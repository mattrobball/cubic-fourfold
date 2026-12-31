module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.hilbert_locus.hilbert_graph_unmarked_locus_exists_public.graphPullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.hilbert_locus.hilbert_graph_unmarked_locus_exists_public.isFramedNodalPullback
public import HodgeAtoms.Nodes.«def».stack_layer.genus_zero
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.hilbert_locus.hilbert_graph_unmarked_locus_exists_public.isFramedNodalPullback

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open TauCeti.AlgebraicGeometry

namespace HodgeAtoms.HilbertGraph

/-- A pulled-back family with closed graph, nodal genus-zero fibres and invertible base change map
satisfies the framed nodal condition. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.framed_moduli.frame_condition_intro"]
theorem isFramedNodalPullback.intro {B Q X S T : Scheme.{0}} {q : Q ⟶ B}
    {L : InvertibleSheaf Q} {π : X ⟶ S} {p : X ⟶ Q} {s : S ⟶ B} {hp : p ≫ q = π ≫ s}
    {a : T ⟶ S} (h₁ : IsClosedImmersion (graphPullback π p s q hp a))
    (h₂ : AtWorstNodalOfRelativeDimensionOne (pullback.snd π a))
    (h₃ : Stack.GenusZero (pullback.snd π a))
    (h₄ : ∀ hsq : CommSq (pullback.fst π a ≫ p) (pullback.snd π a) q (a ≫ s),
      IsIso ((Scheme.Modules.pushforwardBaseChange hsq).app L.obj)) :
    isFramedNodalPullback q L π p s hp a :=
  ⟨h₁, h₂, h₃, h₄ _⟩

end HodgeAtoms.HilbertGraph
