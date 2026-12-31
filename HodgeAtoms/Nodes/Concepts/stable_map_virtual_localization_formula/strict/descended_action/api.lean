module

public import HodgeAtoms.Nodes.Concepts.stable_map_postcomposition_action_public.torusStableMapPostcompositionAction_2
import all HodgeAtoms.Nodes.Concepts.stable_map_postcomposition_action_public.torusStableMapPostcompositionAction_2
public import HodgeAtoms.Nodes.Concepts.stable_map_slice_action_public.degreeStableMapCoherentAction
import all HodgeAtoms.Nodes.Concepts.stable_map_slice_action_public.degreeStableMapCoherentAction

/-!
# The descended postcomposition action on stable maps
-/

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj

namespace HodgeAtoms

/-- The descended postcomposition action on the stack of stable maps is the extension of the strict
slice action. -/
theorem torusStableMapPostcompositionAction_descendedAction (Y : SmoothProjectiveComplexVariety)
    (T : Grp (Over (Spec (.of ℂ)))) (hT : IsSplitTorusOver T) [ModObj T.X Y.over] (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)) :
    letI := degreeStableMapProperty_isClosed Y n β
    (torusStableMapPostcompositionAction Y T hT n β).descendedAction =
      sliceExtensionDmStackGroupAction
        (HilbertGraph.homologicalDegreeComponent_isGroupoid.{0} Y n β)
        (HilbertGraph.homologicalDegreeComponent_isStack.{0} Y n β)
        (degreeStableMapStrictSliceAction Y T hT n β) :=
  (rfl)

/-- The coherent action on the stack of stable maps of a given degree is the restriction of the
coherent action on marked maps. -/
theorem degreeStableMapCoherentAction_eq (Y : SmoothProjectiveComplexVariety)
    (T : Grp (Over (Spec (.of ℂ)))) (hT : IsSplitTorusOver T) [ModObj T.X Y.over] (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (hP : ∀ (U : Over (Spec (.of ℂ))) (g : (yonedaGrp.obj T).obj (Opposite.op U))
      (X : MarkedMapObject Y.over.hom U.hom n),
      (degreeStableMapProperty Y n β).prop ⟨Opposite.op U⟩ X →
        (degreeStableMapProperty Y n β).prop ⟨Opposite.op U⟩
          ((markedMapPostcompAct (TargetPresheafAction.ofModObj T Y.over) n U g).obj X)) :
    letI := degreeStableMapProperty_isClosed Y n β
    degreeStableMapCoherentAction Y T hT n β =
      restrictMarkedMapCoherentAction (TargetPresheafAction.ofModObj T Y.over) n
        (degreeStableMapProperty Y n β) hP :=
  (rfl)

end HodgeAtoms
