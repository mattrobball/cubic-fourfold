module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.hilbert_locus.hilbert_graph_rigidified_cut_exists_public.fiberEulerDegree
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.hilbert_locus.hilbert_graph_rigidified_cut_exists_public.fiberEulerDegree

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open TauCeti.AlgebraicGeometry

namespace HodgeAtoms.HilbertGraph

/-- The fibre Euler degree is the Euler-characteristic degree of the pullback of `H` to the
fibre of `p` over `a`. -/
theorem fiberEulerDegree_def.{u} {X M Y : Scheme.{u}} (p : X ⟶ M) (toY : X ⟶ Y)
    (H : InvertibleSheaf Y) (K : Type u) [Field K] (a : Spec (.of K) ⟶ M) :
    fiberEulerDegree p toY H K a =
      letI : (pullback p a).Over (Spec (.of K)) := ⟨pullback.snd p a⟩
      ((InvertibleSheaf.pullback (pullback.fst p a ≫ toY)).obj H).eulerDegree K := by
  rfl

end HodgeAtoms.HilbertGraph
