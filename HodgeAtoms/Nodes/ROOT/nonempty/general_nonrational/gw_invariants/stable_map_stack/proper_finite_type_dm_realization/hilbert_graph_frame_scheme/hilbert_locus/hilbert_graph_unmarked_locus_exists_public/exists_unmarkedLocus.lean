module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.hilbert_locus.hilbert_graph_unmarked_locus_exists.graphPolynomial
public import TauCeti.AlgebraicGeometry.Curves.Node.Relative
public import Hironaka.Scheme.ProjectiveBundle.Proper
public import TauCeti.AlgebraicGeometry.Modules.Pushforward.BaseChange
public import TauCeti.CategoryTheory.Comma.Over
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.hilbert_locus.hilbert_graph_relative_projective_public.relativeProjectiveCarrier
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.hilbert_locus.hilbert_graph_unmarked_locus_exists
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.hilbert_locus.hilbert_graph_unmarked_locus_exists_public.UnmarkedLocus
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.hilbert_locus.hilbert_graph_unmarked_locus_exists_public.graph_comm
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.hilbert_locus.hilbert_graph_unmarked_locus_exists_public.graphPullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.hilbert_locus.hilbert_graph_unmarked_locus_exists_public.framedNodalLocus
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open TauCeti.AlgebraicGeometry (InvertibleSheaf AtWorstNodalOfRelativeDimensionOne)

attribute [local instance] MvPolynomial.gradedAlgebra

namespace HodgeAtoms.HilbertGraph








/-- Projection criterion for the pulled-back graph: if the family `π` is proper and
the target projection `qB` is separated, then the pulled-back graph is a closed
immersion if and only if it is a monomorphism. Composing the graph with the first
projection `pullback.fst (a ≫ s) qB` gives the base-changed family to `T`, which is
proper; the first projection is separated, being a base change of `qB`. Hence
the graph is proper, and a proper monomorphism of schemes is a closed
immersion; conversely a closed immersion is a monomorphism. -/
private theorem graphPullback_isClosedImmersion_iff_mono {B X S Q T : Scheme.{0}}
    (π : X ⟶ S) (p : X ⟶ Q) (s : S ⟶ B) (qB : Q ⟶ B)
    (hp : p ≫ qB = π ≫ s) (a : T ⟶ S) [IsProper π] [IsSeparated qB] :
    IsClosedImmersion (graphPullback π p s qB hp a) ↔
      Mono (graphPullback π p s qB hp a) := by
  have hcomp : graphPullback π p s qB hp a ≫ pullback.fst (a ≫ s) qB =
      pullback.snd π a := by
    simp [graphPullback]
  constructor
  · intro h
    exact ((IsClosedImmersion.iff_isProper_and_mono _).mp h).2
  · intro hmono
    haveI : Mono (graphPullback π p s qB hp a) := hmono
    haveI : IsProper (graphPullback π p s qB hp a ≫ pullback.fst (a ≫ s) qB) := by
      rw [hcomp]
      infer_instance
    haveI : IsProper (graphPullback π p s qB hp a) :=
      IsProper.of_comp (graphPullback π p s qB hp a) (pullback.fst (a ≫ s) qB)
    exact (IsClosedImmersion.iff_isProper_and_mono _).mpr ⟨inferInstance, hmono⟩

/-- The unmarked locus in the bihomogeneous Hilbert scheme represents the condition that
the universal graph over a test scheme is closed in projective space, its structure map is
at worst nodal of relative dimension one with genus-zero geometric fibers, and its canonical
comparison for the projective-space twist is an isomorphism. The representing immersion has
locally finite presentation family. -/
@[blueprint "hilbert_graph_unmarked_locus_exists"]
theorem exists_unmarkedLocus {B : Scheme.{0}} (e : ℕ) (he : 1 ≤ e) (d : ℕ)
    (W : Scheme.{0}) (w : W ⟶ B) [IsGrothendieckProjective w]
    [LocallyOfFinitePresentation w]
    (q : W ⟶ (relativeProjectiveE B e).left)
    (hq : q ≫ (relativeProjectiveE B e).hom = w) (L₂ : InvertibleSheaf W)
    (hA : HodgeAtoms.IsSheafRelativelyAmple w (InvertibleSheaf.tensorProduct
      ((InvertibleSheaf.pullback q).obj (relativeProjectiveO1 B e)) L₂)) :
    let L₁ := (InvertibleSheaf.pullback q).obj (relativeProjectiveO1 B e)
    let poly := graphPolynomial (R := ℚ) e d
    let H := bihomogeneousHilbertScheme W w L₁ L₂ hA poly
    let I := (universalIdeal W w L₁ L₂ hA poly).val
    let π := I.subschemeι ≫ pullback.fst H.hom w
    let p := I.subschemeι ≫ pullback.snd H.hom w ≫ q
    Nonempty (UnmarkedLocus π p (relativeProjectiveE B e).hom
      (relativeProjectiveO1 B e) H.hom
      (graph_comm w H.hom I (relativeProjectiveE B e).hom q hq)) := by
  intro L₁ poly H I π p
  have hcond := (universalIdeal W w L₁ L₂ hA poly).property
  have hflat : Flat π := hcond.1
  have hfp : LocallyOfFinitePresentation π := hcond.2.1
  have hproper : IsProper π :=
    inferInstanceAs (IsProper (I.subschemeι ≫ pullback.fst H.hom w))
  obtain ⟨U, hU⟩ := exists_opens_isFramedNodalPullback_iff e he π p H.hom
    (graph_comm w H.hom I (relativeProjectiveE B e).hom q hq)
  exact ⟨{ space := U.toScheme
           inclusion := U.ι
           isImmersion := inferInstance
           locallyOfFinitePresentation := inferInstance
           factors_iff := fun _ a => hU a }⟩

end HodgeAtoms.HilbertGraph
