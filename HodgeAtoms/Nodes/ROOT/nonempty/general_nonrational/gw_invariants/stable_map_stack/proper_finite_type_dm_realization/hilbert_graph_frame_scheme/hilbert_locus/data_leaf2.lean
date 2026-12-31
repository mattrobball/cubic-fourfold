module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.LineBundle.Ample
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.hilbert_locus.data_leaf2_public.Loci
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.hilbert_locus.hilbert_graph_unmarked_locus_exists_public.graphPullback.api

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open TauCeti.AlgebraicGeometry (InvertibleSheaf LineBundleClass)

namespace HodgeAtoms.HilbertGraph

local notation "πΓ(" I ", " s ", " w ")" => Scheme.IdealSheafData.subschemeι I ≫ pullback.fst s w



section

variable {B W S : Scheme.{0}} (w : W ⟶ B) (s : S ⟶ B)
  (I : (pullback s w).IdealSheafData)

theorem isClosedImmersion_graph {T : Scheme.{0}} (a : T ⟶ S) :
    IsClosedImmersion
      (graphPullback (πΓ(I, s, w)) (I.subschemeι ≫ pullback.snd s w) s w
        (by simp only [Category.assoc, pullback.condition]) a) :=
  MorphismProperty.of_isPullback (graphPullback_isPullback s w I a).flip inferInstance

end


namespace Loci

variable {B W S Q : Scheme.{0}} {w : W ⟶ B} {s : S ⟶ B}
  {I : (pullback s w).IdealSheafData} {n : ℕ}
  {qB : Q ⟶ B} {L : InvertibleSheaf Q}
  {q : W ⟶ Q} {hq : q ≫ qB = w} (D : Loci w s I n qB L q hq)


theorem isClosedImmersion_markedGraph :
    letI := D.unmarked.locallyOfFinitePresentation
    IsClosedImmersion D.markedGraph := by
  letI := D.unmarked.locallyOfFinitePresentation
  have hiso : IsClosedImmersion
      (pullbackLeftPullbackSndIso (πΓ(I, s, w))
        D.unmarked.inclusion D.marked.forget).hom := inferInstance
  have hgraph := isClosedImmersion_graph w s I (HodgeAtoms.HilbertGraph.markedToHilbert D.marked D.unmarked.inclusion)
  exact @IsClosedImmersion.comp _ _ _
    (pullbackLeftPullbackSndIso (πΓ(I, s, w))
      D.unmarked.inclusion D.marked.forget).hom
    (graphPullback (πΓ(I, s, w)) (I.subschemeι ≫ pullback.snd s w) s w
      (by simp only [Category.assoc, pullback.condition]) (HodgeAtoms.HilbertGraph.markedToHilbert D.marked D.unmarked.inclusion))
    hiso hgraph

/-- The target projection of the universal marked curve. -/
def markedTargetMap (Y : Over B) (r : W ⟶ Y.left) (hr : r ≫ Y.hom = w) :
    letI := D.unmarked.locallyOfFinitePresentation
    pullback (pullback.snd (πΓ(I, s, w)) D.unmarked.inclusion) D.marked.forget ⟶
      pullback ((HodgeAtoms.HilbertGraph.markedToHilbert D.marked D.unmarked.inclusion) ≫ s) Y.hom := by
  letI := D.unmarked.locallyOfFinitePresentation
  exact (pullbackLeftPullbackSndIso (πΓ(I, s, w))
    D.unmarked.inclusion D.marked.forget).hom ≫ targetMap w s I (HodgeAtoms.HilbertGraph.markedToHilbert D.marked D.unmarked.inclusion) Y r hr

end Loci

end HodgeAtoms.HilbertGraph
