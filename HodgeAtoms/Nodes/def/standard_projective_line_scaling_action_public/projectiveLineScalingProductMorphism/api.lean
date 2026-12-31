module

public import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action_public.projectiveLineScalingProductMorphism
import all HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action_public.projectiveLineScalingProductMorphism
public section

open AlgebraicGeometry CategoryTheory Limits MvPolynomial
open MonoidalCategory CartesianMonoidalCategory Functor.LaxMonoidal
open scoped MonObj

namespace HodgeAtoms

variable {C : Type*} [Category C] [CartesianMonoidalCategory C]
variable {M Y : C} [MonObj M]

theorem projectiveLineScalingProductMorphism_def (B : C) (a : ModObj M Y) :
    projectiveLineScalingProductMorphism B a =
      lift (snd M (B ⊗ Y) ≫ fst B Y)
        (lift (fst M (B ⊗ Y)) (snd M (B ⊗ Y) ≫ snd B Y) ≫
          a.smul) := by
  rfl

end HodgeAtoms
