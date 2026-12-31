module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.hilbert_locus.hilbert_graph_rigidified_cut_exists_public.HilbertGraphRigidifiedCut
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.hilbert_locus.hilbert_graph_rigidified_cut_exists_public.curveToMarked
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.hilbert_locus.hilbert_graph_rigidified_cut_exists_public.projToY
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.framed_moduli.pullback_stable_degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.homological_degree_component.fiber_euler_degree_pullback

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms.HilbertGraph

section General

variable {B W S Q : Scheme.{0}} {w : W ⟶ B} {s : S ⟶ B}
  {I : (pullback s w).IdealSheafData} {n : ℕ}
  {qB : Q ⟶ B} {O1 : InvertibleSheaf Q}
  {q : W ⟶ Q} {hq : q ≫ qB = w}
  (D : Loci w s I n qB O1 q hq)
  [LocallyOfFinitePresentation (pullback.snd (I.subschemeι ≫ pullback.fst s w) D.unmarked.inclusion)]
  (Y : Over B) (r : W ⟶ Y.left) (hr : r ≫ Y.hom = w)
  (H : InvertibleSheaf Y.left) (d : ℕ)

/-- The prestable map of a fiberwise stable trivial package over a rigidified cut point has
fibre Euler degree `d` for `H`, by the degree condition retained by the cut. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.framed_moduli.cut_fiber_degree"]
theorem fiberEulerDegree_F_of_cut_degree
    (cut : HilbertGraphRigidifiedCut D Y r hr H d)
    (U : FiberwiseStableTrivial D Y r hr H cut.toMarked)
    (K : Type) [Field K] [IsAlgClosed K] (t : Spec (.of K) ⟶ cut.space) :
    fiberEulerDegree U.F.curve.toBase
      (U.F.map ≫ pullback.fst Y.hom (testBase D cut.toMarked)) H K t = (d : ℤ) := by
  have h1 := cut.degree_d K t
  rw [← fiberEulerDegree_pullback] at h1
  have hmap : U.F.map ≫ pullback.fst Y.hom (testBase D cut.toMarked) =
      U.iso.hom ≫ (pullback.fst (curveToMarked D) cut.toMarked ≫
        ((pullbackLeftPullbackSndIso (I.subschemeι ≫ pullback.fst s w)
          D.unmarked.inclusion D.marked.forget).hom ≫
          projToY w s I (markedToHilbert D.marked D.unmarked.inclusion) Y r hr)) := by
    simp only [U.iso_map]
  rw [hmap, ← U.iso_toBase]
  exact (fiberEulerDegree_of_iso_total U.iso _ _ H K t).trans h1

end General

end HodgeAtoms.HilbertGraph
