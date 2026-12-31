module
public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Curves.Node.Relative
public import Hironaka.Scheme.ProjectiveBundle.Proper
public import TauCeti.AlgebraicGeometry.Modules.Pushforward.BaseChange
public import TauCeti.CategoryTheory.Comma.Over
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.hilbert_locus.hilbert_graph_unmarked_locus_exists_public.graphPullback
public import Mathlib.CategoryTheory.Triangulated.HomologicalFunctor
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.hilbert_locus.hilbert_graph_unmarked_locus_exists_public.graphPullback

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open TauCeti.AlgebraicGeometry (InvertibleSheaf AtWorstNodalOfRelativeDimensionOne)

attribute [local instance] MvPolynomial.gradedAlgebra

namespace HodgeAtoms.HilbertGraph







/-- The pulled-back graph and the original graph form a Cartesian square.
The base scheme is arbitrary. -/
theorem graphPullback_isPullback {B S W T : Scheme.{0}} (s : S ⟶ B) (w : W ⟶ B)
    (I : (pullback s w).IdealSheafData) (a : T ⟶ S) :
    let π := I.subschemeι ≫ pullback.fst s w
    let v := I.subschemeι ≫ pullback.snd s w
    have hv : v ≫ w = π ≫ s := by simp only [v, π, Category.assoc, pullback.condition]
    let φ : Over.mk (a ≫ s) ⟶ Over.mk s := Over.homMk a rfl
    IsPullback (graphPullback π v s w hv a) (pullback.fst π a)
      ((Over.pullback w).map φ).left I.subschemeι := by
  dsimp only
  refine IsPullback.of_right ?_ ?_
    (Over.isPullback_pullback_map_left w (Over.homMk a rfl :
      Over.mk (a ≫ s) ⟶ Over.mk s)).flip
  · simpa [graphPullback] using
      (IsPullback.of_hasPullback (I.subschemeι ≫ pullback.fst s w) a).flip
  · apply pullback.hom_ext
    · simp [graphPullback, ← pullback.condition]
    · simp [graphPullback]


end HodgeAtoms.HilbertGraph
