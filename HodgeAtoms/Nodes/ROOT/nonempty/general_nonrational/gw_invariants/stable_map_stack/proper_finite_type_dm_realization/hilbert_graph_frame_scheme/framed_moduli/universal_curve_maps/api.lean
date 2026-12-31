module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.hilbert_locus.hilbert_graph_rigidified_cut_exists_public.projToP
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.hilbert_locus.hilbert_graph_rigidified_cut_exists_public.projToY
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.hilbert_locus.hilbert_graph_rigidified_cut_exists_public.pulledSection
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.hilbert_locus.data_leaf2_public.Loci.api
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.hilbert_locus.data_leaf2_public.Loci
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.hilbert_locus.hilbert_graph_rigidified_cut_exists_public.projToY
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.hilbert_locus.hilbert_graph_rigidified_cut_exists_public.pulledSection

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open TauCeti.AlgebraicGeometry

namespace HodgeAtoms.HilbertGraph

local notation "πΓ(" I ", " s ", " w ")" => Scheme.IdealSheafData.subschemeι I ≫ pullback.fst s w

variable {B W S Q : Scheme.{0}} {w : W ⟶ B} {s : S ⟶ B}
  {I : (pullback s w).IdealSheafData} {n : ℕ} {qB : Q ⟶ B} {L : InvertibleSheaf Q}
  {q : W ⟶ Q} {hq : q ≫ qB = w} (D : Loci w s I n qB L q hq)
  [LocallyOfFinitePresentation (pullback.snd (πΓ(I, s, w)) D.unmarked.inclusion)]

/-- The projection of the universal marked curve to the frame space is the projection of the
universal embedded family. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.framed_moduli.marked_curve_to_frame_space"]
theorem projToP_eq : projToP D =
    pullback.fst (pullback.snd (πΓ(I, s, w)) D.unmarked.inclusion) D.marked.forget ≫
      pullback.fst (πΓ(I, s, w)) D.unmarked.inclusion ≫ I.subschemeι ≫ pullback.snd s w ≫ q := by
  have h := congrArg (fun z => z ≫ q) (Loci.markedGraph_snd D)
  simpa only [Category.assoc] using h

/-- The projection of the universal marked curve to the target is the projection of the universal
embedded family. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.framed_moduli.marked_curve_to_target"]
theorem marked_projToY_eq (Y : Over B) (r : W ⟶ Y.left) (hr : r ≫ Y.hom = w) :
    (pullbackLeftPullbackSndIso (πΓ(I, s, w)) D.unmarked.inclusion D.marked.forget).hom ≫
      projToY w s I (markedToHilbert D.marked D.unmarked.inclusion) Y r hr =
    pullback.fst (pullback.snd (πΓ(I, s, w)) D.unmarked.inclusion) D.marked.forget ≫
      pullback.fst (πΓ(I, s, w)) D.unmarked.inclusion ≫ I.subschemeι ≫ pullback.snd s w ≫ r := by
  have h1 := pullbackLeftPullbackSndIso_hom_fst (πΓ(I, s, w)) D.unmarked.inclusion D.marked.forget
  have h2 := projToY_eq w s I (markedToHilbert D.marked D.unmarked.inclusion) Y r hr
  refine (congrArg (_ ≫ ·) h2).trans ((Category.assoc _ _ _).symm.trans ?_)
  refine (congrArg (· ≫ I.subschemeι ≫ pullback.snd s w ≫ r) h1).trans ?_
  exact Category.assoc _ _ _

end HodgeAtoms.HilbertGraph
