module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.hilbert_locus.data_leaf2_public.Loci
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.hilbert_locus.data_leaf2_public.Loci
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.hilbert_locus.marked_to_hilbert

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open TauCeti.AlgebraicGeometry

namespace HodgeAtoms.HilbertGraph

/-- The projection of the marked graph onto the ambient variety `W` is the projection of the
universal curve onto the universal closed subscheme, followed by its projection to `W`. -/
theorem Loci.markedGraph_snd {B W S Q : Scheme.{0}} {w : W ⟶ B} {s : S ⟶ B}
    {I : (pullback s w).IdealSheafData} {n : ℕ} {qB : Q ⟶ B} {L : InvertibleSheaf Q}
    {q : W ⟶ Q} {hq : q ≫ qB = w} (D : Loci w s I n qB L q hq)
    [LocallyOfFinitePresentation
      (pullback.snd (I.subschemeι ≫ pullback.fst s w) D.unmarked.inclusion)] :
    D.markedGraph ≫ pullback.snd ((markedToHilbert D.marked D.unmarked.inclusion) ≫ s) w =
      pullback.fst (pullback.snd (I.subschemeι ≫ pullback.fst s w) D.unmarked.inclusion)
          D.marked.forget ≫
        pullback.fst (I.subschemeι ≫ pullback.fst s w) D.unmarked.inclusion ≫
          I.subschemeι ≫ pullback.snd s w := by
  unfold Loci.markedGraph graphPullback markedToHilbert
  simp only [Category.assoc, pullback.lift_snd, pullbackLeftPullbackSndIso_hom_fst_assoc]

end HodgeAtoms.HilbertGraph
