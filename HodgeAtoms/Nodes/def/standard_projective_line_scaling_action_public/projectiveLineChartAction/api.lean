module

public import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action_public.projectiveLineChartAction
import all HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action_public.projectiveLineChartAction
public import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action.morphism_public.projectiveLineScalingMorphism

public section

open CategoryTheory

namespace HodgeAtoms

universe u

/-- The chart action's multiplication is the glued scaling morphism. -/
theorem projectiveLineChartAction_smul
    {k index : Type u} [CommRing k] [Subsingleton index] [Inhabited index] :
    (projectiveLineChartAction (k := k) (index := index)).smul =
      projectiveLineScalingMorphism (k := k) (index := index) := by
  rfl

end HodgeAtoms
