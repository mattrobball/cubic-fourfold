module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.hilbert_locus.hilbert_graph_rigidified_cut_exists_public.comparisonSheaf
public import HodgeAtoms.Nodes.«def».concept.stable_map_polarization
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.hilbert_locus.hilbert_graph_rigidified_cut_exists_public.comparisonSheaf

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open TauCeti.AlgebraicGeometry

namespace HodgeAtoms.HilbertGraph

/-- The comparison sheaf is the pullback of `L` along `pP`, tensored with the dual of the
stable-map polarization. -/
theorem comparisonSheaf_eq.{u} {V B Q Y : Scheme.{u}} {p : V ⟶ B} {n : ℕ}
    (F : PrestableMap p n) (pP : F.curve.total ⟶ Q) (fY : F.curve.total ⟶ Y)
    (L : InvertibleSheaf Q) (H : InvertibleSheaf Y) :
    comparisonSheaf F pP fY L H =
      InvertibleSheaf.tensorProduct ((InvertibleSheaf.pullback pP).obj L)
        (InvertibleSheaf.dual (stableMapPolarization F.curve fY H)) := by
  rfl

end HodgeAtoms.HilbertGraph
