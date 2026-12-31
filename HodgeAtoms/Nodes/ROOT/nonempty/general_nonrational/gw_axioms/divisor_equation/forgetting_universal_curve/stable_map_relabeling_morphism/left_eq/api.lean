module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.forgetting_universal_curve.stable_map_relabeling_morphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.forgetting_universal_curve.marked_map_reindex_slice
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism.degree_specialization.api.reindex
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism.degree_specialization_public.degreeStableMapProperty_isClosed
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.forgetting_universal_curve.stable_map_relabeling_morphism
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map.api.strong_transformation.api

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension

namespace HodgeAtoms.Stack

/-- The underlying strong transformation of `stableMapRelabelingMorphism` is the
slice extension of `markedMapReindexSlice`. -/
theorem stableMapRelabelingMorphism_left_eq_sliceExtensionMap
    (Y : SmoothProjectiveComplexVariety) (m : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (σ : Equiv.Perm (Fin m)) :
    letI := degreeStableMapProperty_isClosed Y m β
    (stableMapRelabelingMorphism Y m β σ).left =
      sliceExtensionMap
        (markedMapReindexSlice Y.structureMap m (degreeStableMapProperty Y m β) σ
          (fun S η hη => degreeStableMapProperty_reindex Y m β (T := S) η σ hη)) := by
  let _ := degreeStableMapProperty_isClosed Y m β
  rw [stableMapRelabelingMorphism]
  exact StackOver.ofSliceMap_left
    (HilbertGraph.homologicalDegreeComponent_isGroupoid.{0} Y m β)
    (HilbertGraph.homologicalDegreeComponent_isGroupoid.{0} Y m β)
    (HilbertGraph.homologicalDegreeComponent_isStack.{0} Y m β)
    (HilbertGraph.homologicalDegreeComponent_isStack.{0} Y m β)
    (markedMapReindexSlice Y.structureMap m (degreeStableMapProperty Y m β) σ
      (fun S η hη => degreeStableMapProperty_reindex Y m β (T := S) η σ hη))

end HodgeAtoms.Stack
