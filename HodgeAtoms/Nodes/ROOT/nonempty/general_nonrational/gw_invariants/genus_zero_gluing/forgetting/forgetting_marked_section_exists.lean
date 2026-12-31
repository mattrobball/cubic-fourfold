module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization_stable_range
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism.degree_specialization_public.degreeForgetfulMorphism_realization
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization_stable_range.api
import HodgeAtoms.Nodes.«def».stack_layer.cat_universe_lift_unlift_strong_trans.lift_unlift_equivalence
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map.coherent_slice_comparison

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open HodgeAtoms.Nodes.def.stack_layer.slice_extension
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false

/-- In the stable range, let `q : M_{0,n+1}(Y, β) → M_{0,n}(Y, β)` forget the first marking and
stabilize, with its identification `e` of `M_{0,n+1}(Y, β)` with the universal curve over
`M_{0,n}(Y, β)` (both from `actualStabilizationStableRange`). For each old marking `i`, the
universal marked section `σ_i : M_{0,n}(Y, β) → U` lifts through `e`: there is a slice-level
transformation `σSlice` with `e ∘ σSlice ≅ σ_i`, extending coherently to a morphism of the
Deligne–Mumford realizations. -/
@[blueprint "forgetting_marked_section_exists"]
theorem forgettingMarkedSection_exists
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (hStable : β ≠ 0 ∨ 3 ≤ n) (i : Fin n) :
    letI := degreeStableMapProperty_isClosed Y n β
    letI := degreeStableMapProperty_isClosed Y (n + 1) β
    let Mn := (degreeStableMapProperty Y n β).fullsubcategory
    let Mn1 := (degreeStableMapProperty Y (n + 1) β).fullsubcategory
    let eFirst : Mn1.comp catULift.{1} ⟶ (universalCurveEvaluationsAndForgetting Y n β).1.1 :=
      (actualStabilizationStableRange Y n β hStable).2.val.2.2.1
    ∃ (σSlice : Mn ⟶ Mn1)
      (σ : StackOver.Hom (stableMapDMRealization Y n β) (stableMapDMRealization Y (n + 1) β)),
      Nonempty (liftStrongTrans.{1} σSlice ≫ eFirst ≅ universalSections Y n β i) ∧
      IsCoherentSliceComparison
        (degreeForgetfulMorphism_realization Y n β)
        (degreeForgetfulMorphism_realization Y (n + 1) β) σSlice σ.left := by
  letI := degreeStableMapProperty_isClosed Y n β
  letI := degreeStableMapProperty_isClosed Y (n + 1) β
  let Mn := (degreeStableMapProperty Y n β).fullsubcategory
  let Mn1 := (degreeStableMapProperty Y (n + 1) β).fullsubcategory
  let eFirst : Mn1.comp catULift.{1} ⟶ (universalCurveEvaluationsAndForgetting Y n β).1.1 :=
    (actualStabilizationStableRange Y n β hStable).2.val.2.2.1
  haveI : ∀ a, (eFirst.app a).toFunctor.IsEquivalence :=
    fun a => actualStabilizationStableRange_eFirst_isEquivalence Y n β hStable a.as.unop
  obtain ⟨σSlice, ⟨hσ⟩⟩ := exists_lift_of_pointwise_equivalence
    (F := Mn) (G := Mn1) (H := (universalCurveEvaluationsAndForgetting Y n β).1.1)
    eFirst (universalSections Y n β i)
  refine ⟨σSlice, StackOver.ofSliceMap
    (HilbertGraph.homologicalDegreeComponent_isGroupoid.{0} Y n β)
    (HilbertGraph.homologicalDegreeComponent_isGroupoid.{0} Y (n + 1) β)
    (HilbertGraph.homologicalDegreeComponent_isStack.{0} Y n β)
    (HilbertGraph.homologicalDegreeComponent_isStack.{0} Y (n + 1) β) σSlice,
    ⟨hσ⟩, ?_⟩
  exact StackOver.ofSliceMap_sliceComparison
    (HilbertGraph.homologicalDegreeComponent_isGroupoid.{0} Y n β)
    (HilbertGraph.homologicalDegreeComponent_isGroupoid.{0} Y (n + 1) β)
    (HilbertGraph.homologicalDegreeComponent_isStack.{0} Y n β)
    (HilbertGraph.homologicalDegreeComponent_isStack.{0} Y (n + 1) β) σSlice

end HodgeAtoms.Stack
