module

public import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action_public.projectiveLineScalingProductAction
import all HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action_public.projectiveLineScalingProductAction
public import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action_public.projectiveLineScalingProductMorphism

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped MonObj

namespace HodgeAtoms

/-- Multiplication for the product of a trivial action and an action `a` is the product morphism. -/
theorem projectiveLineScalingProductAction_smul
    {C : Type*} [Category C] [CartesianMonoidalCategory C]
    {M Y : C} [MonObj M] (B : C) (a : ModObj M Y) :
    (projectiveLineScalingProductAction B a).smul =
      projectiveLineScalingProductMorphism B a := by
  rfl

end HodgeAtoms
