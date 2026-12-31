module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.Hom
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.forgetting_universal_curve.marked_map_reindex_slice
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism.degree_specialization.api.reindex
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism.degree_specialization_public.degreeStableMapProperty_isClosed
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite

namespace HodgeAtoms.Stack

/-- The marking-relabeling endomorphism of `stableMapDMRealization Y m β` over `Spec ℂ`
constructed by extending `markedMapReindexSlice` via `StackOver.ofSliceMap`. -/
@[blueprint "stable_map_relabeling_morphism"]
def stableMapRelabelingMorphism
    (Y : SmoothProjectiveComplexVariety) (m : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (σ : Equiv.Perm (Fin m)) :
    StackOver.Hom (stableMapDMRealization Y m β) (stableMapDMRealization Y m β) :=
  letI := degreeStableMapProperty_isClosed Y m β
  StackOver.ofSliceMap
    (HilbertGraph.homologicalDegreeComponent_isGroupoid.{0} Y m β)
    (HilbertGraph.homologicalDegreeComponent_isGroupoid.{0} Y m β)
    (HilbertGraph.homologicalDegreeComponent_isStack.{0} Y m β)
    (HilbertGraph.homologicalDegreeComponent_isStack.{0} Y m β)
    (markedMapReindexSlice Y.structureMap m (degreeStableMapProperty Y m β) σ
      (fun S η hη => degreeStableMapProperty_reindex Y m β (T := S) η σ hη))

end HodgeAtoms.Stack
