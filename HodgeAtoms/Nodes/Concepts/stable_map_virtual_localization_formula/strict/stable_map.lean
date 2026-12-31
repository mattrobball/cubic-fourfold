module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.strict.has_comparison
public import HodgeAtoms.Nodes.Concepts.is_strict_coherent_action_comparison
public import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.strict.action_cells
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_chow_stack
public import HodgeAtoms.Nodes.Concepts.stable_map_postcomposition_action_public.torusStableMapPostcompositionAction_2
public import HodgeAtoms.Nodes.«def».stack_layer.split_torus_over_spec_iso
public import HodgeAtoms.Nodes.def.stack_layer.relative_perfect_obstruction_theory_public.smallEtaleHasDerivedCategory
public import HodgeAtoms.Nodes.def.chow.equivariant_chow_homology_public.toStackOver

import HodgeAtoms.Nodes.Concepts.coherent_action_realization.restrict_group.api
import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.evaluationIdDefs
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.strict.api
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.strict.descended_action.api

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

attribute [local instance] smallEtaleHasDerivedCategory instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

/-- The coherent postcomposition action on stable maps has a strict-to-coherent comparison with
change-of-groups cells. -/
theorem degreeStableMap_strictCoherentComparison (Y : SmoothProjectiveComplexVariety)
    (T : Grp (Over (Spec (CommRingCat.of ℂ)))) (hT : IsSplitTorusOver T) [ModObj T.X Y.over]
    (n : ℕ) (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)) :
    letI := degreeStableMapProperty_isClosed Y n β
    HasStrictCoherentComparison ⟨(degreeStableMapProperty Y n β).fullsubcategory,
        HilbertGraph.homologicalDegreeComponent_isGroupoid.{0} Y n β,
        HilbertGraph.homologicalDegreeComponent_isStack.{0} Y n β⟩
      (degreeStableMapCoherentAction Y T hT n β) (degreeStableMapStrictSliceAction Y T hT n β)
      (torusStableMapPostcompositionAction Y T hT n β).descendedAction := by
  let := degreeStableMapProperty_isClosed Y n β
  have hP : ∀ (U : Over (Spec (CommRingCat.of ℂ))) (g : (yonedaGrp.obj T).obj (Opposite.op U))
      (ξ : MarkedMapObject Y.over.hom U.hom n),
      (degreeStableMapProperty Y n β).prop ⟨Opposite.op U⟩ ξ →
        (degreeStableMapProperty Y n β).prop ⟨Opposite.op U⟩
          ((markedMapPostcompAct (TargetPresheafAction.ofModObj T Y.over) n U g).obj ξ) :=
    fun U g ξ hξ => degreeStableMapProperty_intro
      (torus_postcomp_preserves_degree Y T hT n β U g ξ (degreeStableMapProperty_degree hξ))
      ((isStableMap_postcomp_iff ξ.of.obj ((TargetPresheafAction.ofModObj T Y.over).act U g).hom
        ((TargetPresheafAction.ofModObj T Y.over).act_snd U g)).2 (degreeStableMapProperty_stable hξ))
  have hs := degreeStableMapStrictSliceAction_eq Y T hT n β hP
  rw [torusStableMapPostcompositionAction_descendedAction Y T hT n β,
    degreeStableMapCoherentAction_eq Y T hT n β hP, hs]
  exact restrictMarkedMap_strictCoherentComparison T Y.over (TargetPresheafAction.ofModObj T Y.over) n
    (degreeStableMapProperty Y n β) hP (HilbertGraph.homologicalDegreeComponent_isGroupoid.{0} Y n β)
    (HilbertGraph.homologicalDegreeComponent_isStack.{0} Y n β)

/-- On genus-zero stable maps the coherent torus action and the descended strict
postcomposition action admit the canonical strict-to-coherent comparison, and with it every
equivariant map from a stack with trivial action has coherent cells along every change of
groups. -/
theorem stableMap_strictCoherentComparison
    (r : ℕ) (Y : SmoothProjectiveComplexVariety)
    [ModObj (TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin r))).X Y.over]
    (n : ℕ) (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)) :
    let T := TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin r))
    let hT : IsSplitTorusOver T := ⟨ULift (Fin r), inferInstance, ⟨(splitTorusOverSpecIso ℂ _).symm⟩⟩
    let X := stableMapEquivariantChowStack Y T hT n β (𝟙 T)
    HasStrictCoherentComparison X.stack X.action (degreeStableMapStrictSliceAction Y T hT n β)
      (torusStableMapPostcompositionAction Y T hT n β).descendedAction := by
  intro T hT X
  have ha : X.action = degreeStableMapCoherentAction Y T hT n β :=
    CoherentGroupPresheafAction.restrictGroup_yonedaGrp_id T
      (degreeStableMapCoherentAction Y T hT n β)
  rw [ha]
  exact degreeStableMap_strictCoherentComparison Y T hT n β

end HodgeAtoms
