module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.hilbert_locus.hilbert_graph_unmarked_locus_exists.graphPolynomial
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.hilbert_locus.hilbert_graph_unmarked_locus_exists.graphPolynomial

public section

namespace HodgeAtoms.HilbertGraph

/-- The graph polynomial with parameters `e` and `d` is `e X₀ + d X₁ + 1`. -/
theorem graphPolynomial_def {R : Type*} [CommSemiring R] (e d : ℕ) :
    graphPolynomial (R := R) e d =
      MvPolynomial.C (e : R) * MvPolynomial.X (0 : Fin 2) +
        MvPolynomial.C (d : R) * MvPolynomial.X (1 : Fin 2) + MvPolynomial.C (1 : R) := by
  rfl

end HodgeAtoms.HilbertGraph
