module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.hilbert_locus.hilbert_graph_ambient_projective
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.hilbert_locus.hilbert_graph_ambient_locally_finite_presentation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.hilbert_locus.hilbert_graph_ambient_tensor_relatively_ample
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.hilbert_locus.marked_to_hilbert
public import TauCeti.AlgebraicGeometry.LineBundle.Ample
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.hilbert_locus.hilbert_graph_unmarked_locus_exists_public.exists_unmarkedLocus
public import Hironaka.AnalyticSpace.KSpace
public import Mathlib.Analysis.RCLike.Lemmas
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.hilbert_locus.hilbert_graph_unmarked_locus_exists_public.graphPullback

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open TauCeti.AlgebraicGeometry (InvertibleSheaf LineBundleClass)

namespace HodgeAtoms.HilbertGraph

local notation "πΓ(" I ", " s ", " w ")" => Scheme.IdealSheafData.subschemeι I ≫ pullback.fst s w

/-- The unmarked and marked loci of the same universal embedded family,
over an arbitrary base scheme. `Q` with `L` is the ambient of the frame.
`hilbertGraphLoci` takes that frame to be relative projective space over the base. -/
@[blueprint "HodgeAtoms.HilbertGraph.Loci"]
structure Loci {B W S Q : Scheme.{0}} (w : W ⟶ B) (s : S ⟶ B)
    (I : (pullback s w).IdealSheafData) (n : ℕ)
    (qB : Q ⟶ B) (L : InvertibleSheaf Q)
    (q : W ⟶ Q) (hq : q ≫ qB = w) where
  unmarked : UnmarkedLocus (πΓ(I, s, w)) (I.subschemeι ≫ pullback.snd s w ≫ q)
    qB L s (graph_comm w s I qB q hq)
  marked :
    letI := unmarked.locallyOfFinitePresentation
    MarkedIncidence (pullback.snd (πΓ(I, s, w)) unmarked.inclusion) n

/-- The Hilbert graph locus with its open incidence space of ordered smooth disjoint
markings, for the prescribed bihomogeneous Hilbert polynomial, over an arbitrary base. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.hilbert_locus.data_leaf2", no_expose]
def hilbertGraphLoci {B : Scheme.{0}} (Y : Over B) [IsGrothendieckProjective Y.hom]
    [LocallyOfFinitePresentation Y.hom]
    (A : InvertibleSheaf Y.left) (_hA : (LineBundleClass.mk A).IsAmple)
    (n d : ℕ) (he : 3 ≤ 3 * d + n) :
    let e := 3 * d + n - 2
    let P := relativeProjectiveE B e
    let O1 := relativeProjectiveO1 B e
    let W := pullback P.hom Y.hom
    let q := pullback.fst P.hom Y.hom
    let w := q ≫ P.hom
    letI : IsGrothendieckProjective P.hom := (relativeProjectiveE_package B e).1
    letI : LocallyOfFinitePresentation P.hom := (relativeProjectiveE_package B e).2.1
    letI : IsGrothendieckProjective w := ambientProjective P Y
    letI : LocallyOfFinitePresentation w := ambientLocallyOfFinitePresentation P Y
    let L₁ := (InvertibleSheaf.pullback q).obj O1
    let L₂ := (InvertibleSheaf.pullback (pullback.snd P.hom Y.hom)).obj A
    let poly := graphPolynomial (R := ℚ) e d
    let hA : HodgeAtoms.IsSheafRelativelyAmple w (InvertibleSheaf.tensorProduct L₁ L₂) :=
      ambientTensorRelativelyAmple e Y A _hA
    let H := bihomogeneousHilbertScheme W w L₁ L₂ hA poly
    let I := (universalIdeal W w L₁ L₂ hA poly).val
    Loci w H.hom I n P.hom O1 q rfl := by
  dsimp only
  let e := 3 * d + n - 2
  let P := relativeProjectiveE B e
  let O1 := relativeProjectiveO1 B e
  let W := pullback P.hom Y.hom
  let q := pullback.fst P.hom Y.hom
  let w := q ≫ P.hom
  letI : IsGrothendieckProjective P.hom := (relativeProjectiveE_package B e).1
  letI : LocallyOfFinitePresentation P.hom := (relativeProjectiveE_package B e).2.1
  letI : IsGrothendieckProjective w := ambientProjective P Y
  letI : LocallyOfFinitePresentation w := ambientLocallyOfFinitePresentation P Y
  let L₁ := (InvertibleSheaf.pullback q).obj O1
  let L₂ := (InvertibleSheaf.pullback (pullback.snd P.hom Y.hom)).obj A
  let poly := graphPolynomial (R := ℚ) e d
  let hA : HodgeAtoms.IsSheafRelativelyAmple w (InvertibleSheaf.tensorProduct L₁ L₂) :=
    ambientTensorRelativelyAmple e Y A _hA
  let H := bihomogeneousHilbertScheme W w L₁ L₂ hA poly
  let U := universalIdeal W w L₁ L₂ hA poly
  let π := U.val.subschemeι ≫ pullback.fst H.hom w
  let L := Classical.choice (exists_unmarkedLocus e (by dsimp [e]; omega) d W w q rfl L₂ hA)
  letI : Flat π := U.property.1
  haveI : IsProper w := inferInstance
  haveI : IsProper π := inferInstanceAs (IsProper (U.val.subschemeι ≫ pullback.fst H.hom w))
  let πL := pullback.snd π L.inclusion
  letI : LocallyOfFinitePresentation πL := L.locallyOfFinitePresentation
  haveI : IsSeparated πL := inferInstanceAs (IsSeparated (pullback.snd π L.inclusion))
  haveI : Flat πL := inferInstanceAs (Flat (pullback.snd π L.inclusion))
  exact ⟨L, ⟨markedOpen πL n, markedOpen_represents πL n⟩⟩

section

variable {B W S : Scheme.{0}} (w : W ⟶ B) (s : S ⟶ B)
  (I : (pullback s w).IdealSheafData)


end

/-- Projection of the graph to the target after any base change. For the Hilbert graph
locus, take the second projection from the ambient product as `r`. -/
@[no_expose] def targetMap {B W S T : Scheme.{0}} (w : W ⟶ B) (s : S ⟶ B)
    (I : (pullback s w).IdealSheafData) (a : T ⟶ S) (Y : Over B)
    (r : W ⟶ Y.left) (hr : r ≫ Y.hom = w) :
    pullback (πΓ(I, s, w)) a ⟶ pullback (a ≫ s) Y.hom := by
  let g := graphPullback (πΓ(I, s, w)) (I.subschemeι ≫ pullback.snd s w) s w
    (by simp only [Category.assoc, pullback.condition]) a
  exact g ≫ pullback.map (a ≫ s) w (a ≫ s) Y.hom (𝟙 T) r (𝟙 B)
    (by simp) ((Category.comp_id w).trans hr.symm)

/-- The first projection of the target map is the second projection of the pulled-back
curve. -/
theorem targetMap_fst {B W S T : Scheme.{0}} (w : W ⟶ B) (s : S ⟶ B)
    (I : (pullback s w).IdealSheafData) (a : T ⟶ S) (Y : Over B)
    (r : W ⟶ Y.left) (hr : r ≫ Y.hom = w) :
    targetMap w s I a Y r hr ≫ pullback.fst (a ≫ s) Y.hom =
      pullback.snd (I.subschemeι ≫ pullback.fst s w) a := by
  simp [targetMap, graphPullback]

/-- The second projection of the target map is the graph projection to the target. -/
theorem targetMap_snd {B W S T : Scheme.{0}} (w : W ⟶ B) (s : S ⟶ B)
    (I : (pullback s w).IdealSheafData) (a : T ⟶ S) (Y : Over B)
    (r : W ⟶ Y.left) (hr : r ≫ Y.hom = w) :
    targetMap w s I a Y r hr ≫ pullback.snd (a ≫ s) Y.hom =
      pullback.fst (I.subschemeι ≫ pullback.fst s w) a ≫
        I.subschemeι ≫ pullback.snd s w ≫ r := by
  simp [targetMap, graphPullback]

namespace Loci

variable {B W S Q : Scheme.{0}} {w : W ⟶ B} {s : S ⟶ B}
  {I : (pullback s w).IdealSheafData} {n : ℕ}
  {qB : Q ⟶ B} {L : InvertibleSheaf Q}
  {q : W ⟶ Q} {hq : q ≫ qB = w} (D : Loci w s I n qB L q hq)

/-- The morphism from the universal curve over the marked incidence space to the
ambient product pulled back along the marked-to-Hilbert morphism of `D`.

The source is that universal curve. The target is the pullback of `w` along the
marked-to-Hilbert morphism of `D` followed by `s`. It is the fiber product of the
marked incidence space with `W` over the base, which is the ambient product pulled
back along the marked incidence space to Hilbert scheme map. The pullback of the
universal closed subscheme along the same map is the intermediate curve. The
morphism is `pullbackLeftPullbackSndIso.hom`, the identification of the universal
curve with that pulled-back closed subscheme, followed by `graphPullback`,
the closed immersion of the pulled-back closed subscheme into the pulled-back
ambient product. -/
def markedGraph :
    letI := D.unmarked.locallyOfFinitePresentation
    pullback (pullback.snd (πΓ(I, s, w)) D.unmarked.inclusion) D.marked.forget ⟶
      pullback ((HodgeAtoms.HilbertGraph.markedToHilbert D.marked D.unmarked.inclusion) ≫ s) w := by
  letI := D.unmarked.locallyOfFinitePresentation
  exact (pullbackLeftPullbackSndIso (πΓ(I, s, w))
    D.unmarked.inclusion D.marked.forget).hom ≫
    graphPullback (πΓ(I, s, w)) (I.subschemeι ≫ pullback.snd s w) s w
      (by simp only [Category.assoc, pullback.condition]) (HodgeAtoms.HilbertGraph.markedToHilbert D.marked D.unmarked.inclusion)



end Loci

end HodgeAtoms.HilbertGraph
