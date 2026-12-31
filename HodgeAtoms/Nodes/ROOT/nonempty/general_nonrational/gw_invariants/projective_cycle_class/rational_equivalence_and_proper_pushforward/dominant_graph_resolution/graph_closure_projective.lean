module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace
public import TauCeti.AlgebraicGeometry.Morphisms.Modification.GraphClosure
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.hironaka_resolution_residual_bridge.base_resolution_invariants.projective_closed_immersion_comp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.dominant_graph_resolution.projective_fiber_product_over_separated

@[expose] public section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms

@[blueprint "dominant_graph_resolution.graph_closure_projective"]
theorem dominantGraphClosureProjective
    {X S P T : Scheme} (s : S ⟶ T) [IsSeparated s]
    (f : X ⟶ S) (q : P ⟶ S)
    [IsProjective (f ≫ s)] [IsProjective (q ≫ s)]
    (U : X.Opens) (g : U.toScheme ⟶ P)
    (hg : g ≫ q = U.ι ≫ f) :
    IsProjective
      (TauCeti.AlgebraicGeometry.graphClosureFst f q U g hg ≫ f ≫ s) := by
  rw [TauCeti.AlgebraicGeometry.graphClosureFst_def]
  simpa only [Category.assoc] using
    (projective_closedImmersion_comp
      (i := (TauCeti.AlgebraicGeometry.opensGraph f q U g hg).imageι)
      (f := Limits.pullback.fst f q ≫ f ≫ s)
      (by infer_instance)
      (projectiveFiberProductOverSeparated s f q))

end HodgeAtoms
