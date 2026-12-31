module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.dm_action_realizes_coherent_action
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_chow_stack
public import HodgeAtoms.Nodes.Concepts.stable_map_postcomposition_action_public.torusStableMapPostcompositionAction_2
public import HodgeAtoms.Nodes.«def».stack_layer.split_torus_over_spec_iso
public import HodgeAtoms.Nodes.def.stack_layer.relative_perfect_obstruction_theory_public.smallEtaleHasDerivedCategory
public import HodgeAtoms.Nodes.def.chow.equivariant_chow_homology_public.toStackOver

import HodgeAtoms.Nodes.Concepts.coherent_action_realization.marked_realization.api
import HodgeAtoms.Nodes.Concepts.coherent_action_realization.restrict_group.api
import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.evaluationIdDefs

/-!
# The stable-map action morphism for the given torus

The descended postcomposition action of a split torus on the stack of stable maps realizes its
coherent action. This is the case of the identity homomorphism of the torus.
-/

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

attribute [local instance] smallEtaleHasDerivedCategory instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

/-- The descended postcomposition action on stable maps realizes the coherent action of the torus. -/
theorem stableMapPostcomposition_realizesCoherentAction
    (Y : SmoothProjectiveComplexVariety)
    (r : ℕ) [ModObj (TauCeti.SplitTorus.groupScheme ℂ (ULift.{0} (Fin r))).X Y.over]
    (hT : IsSplitTorusOver (TauCeti.SplitTorus.groupScheme ℂ (ULift.{0} (Fin r))))
    (n : ℕ) (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)) :
    let T := TauCeti.SplitTorus.groupScheme ℂ (ULift.{0} (Fin r))
    let X := stableMapEquivariantChowStack Y T hT n β (𝟙 T)
    DmActionRealizesCoherentAction (X := X.stack)
      (torusStableMapPostcompositionAction Y T hT n β).descendedAction X.action := by
  intro T X
  let := degreeStableMapProperty_isClosed Y n β
  let A := TargetPresheafAction.ofModObj T Y.over
  have hP : ∀ (U : Over (Spec (CommRingCat.of ℂ))) (g : (yonedaGrp.obj T).obj (Opposite.op U))
      (ξ : MarkedMapObject Y.over.hom U.hom n),
      (degreeStableMapProperty Y n β).prop ⟨Opposite.op U⟩ ξ →
        (degreeStableMapProperty Y n β).prop ⟨Opposite.op U⟩ ((markedMapPostcompAct A n U g).obj ξ) :=
    fun U g ξ hξ => degreeStableMapProperty_intro
      (torus_postcomp_preserves_degree Y T hT n β U g ξ (degreeStableMapProperty_degree hξ))
      ((isStableMap_postcomp_iff ξ.of.obj (A.act U g).hom (A.act_snd U g)).2
        (degreeStableMapProperty_stable hξ))
  have ha : X.action = degreeStableMapCoherentAction Y T hT n β :=
    CoherentGroupPresheafAction.restrictGroup_yonedaGrp_id T
      (degreeStableMapCoherentAction Y T hT n β)
  rw [ha]
  refine restrictMarkedMap_dmActionRealizesCoherentAction T Y.over A n
    (degreeStableMapProperty Y n β) hP (HilbertGraph.homologicalDegreeComponent_isGroupoid.{0} Y n β)
    (HilbertGraph.homologicalDegreeComponent_isStack.{0} Y n β) _ ?_
  rw [← degreeStableMapStrictSliceAction_eq Y T hT n β hP]
  exact (torusStableMapPostcompositionAction Y T hT n β).smul_is_descent

end HodgeAtoms
