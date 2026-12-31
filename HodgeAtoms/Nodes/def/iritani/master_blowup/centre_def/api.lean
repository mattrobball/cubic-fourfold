module

public import HodgeAtoms.Nodes.«def».iritani.master_blowup
import all HodgeAtoms.Nodes.«def».iritani.master_blowup
public import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action.morphism_public.scalingActionEndpoint

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory

namespace HodgeAtoms

universe u

/-- The master blowup centre `C(X, I)` is the kernel ideal sheaf of the product of
`I.subschemeι` with the zero endpoint. -/
theorem masterBlowupCentre_def {S : Scheme.{u}} (X : Over S) (I : X.left.IdealSheafData) :
    masterBlowupCentre X I =
      ((Over.homMk I.subschemeι rfl : Over.mk (I.subschemeι ≫ X.hom) ⟶ X) ⊗ₘ
        scalingActionEndpoint (B := S) (0 : Fin 2)).left.ker := by rfl

end HodgeAtoms
