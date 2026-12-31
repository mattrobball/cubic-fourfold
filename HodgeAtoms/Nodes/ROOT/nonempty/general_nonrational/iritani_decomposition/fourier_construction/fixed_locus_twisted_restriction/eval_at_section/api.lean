module
public import HodgeAtoms.Nodes.Concepts.stable_map_slice_action_public.degreeStableMapStrictSliceAction
public import HodgeAtoms.Nodes.Concepts.stable_map_slice_action_public.degreeStableMapAct
public import HodgeAtoms.Nodes.Concepts.stable_map_slice_action_public.fiberObj
import all HodgeAtoms.Nodes.Concepts.stable_map_slice_action_public.degreeStableMapStrictSliceAction
import all HodgeAtoms.Nodes.Concepts.stable_map_slice_action_public.degreeStableMapAct
import all HodgeAtoms.Nodes.Concepts.stable_map_slice_action_public.restrictMarkedMapStrictSliceAction
import all HodgeAtoms.Nodes.Concepts.stable_map_slice_action_public.fiberObj
public noncomputable section
open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false

/-- The fiber of the strict action on a slice object is the action on the family. -/
theorem bigJFixed_slice_fiber (Y : SmoothProjectiveComplexVariety)
    (T : Grp (Over (Spec (.of ℂ)))) (hT : IsSplitTorusOver T) [ModObj T.X Y.over]
    (Uo : Over (Spec (.of ℂ))) (gp : Uo ⟶ T.X)
    (ξf : letI := degreeStableMapProperty_isClosed Y 3 0
      (degreeStableMapProperty Y 3 0).fullsubcategory.obj ⟨op Uo⟩) :
    ((degreeStableMapStrictSliceAction Y T hT 3 0).fiberObj
        ⟨⟨Uo, ξf⟩, rfl⟩ gp).1.fiber
      = (degreeStableMapAct Y T hT 3 0 Uo gp).obj ξf := by
  rfl

end HodgeAtoms
