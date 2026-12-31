module

public meta import HodgeAtoms.Blueprint.Attr
public import Hironaka.Scheme.BlowUp.Defs
import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action.morphism_public.scalingActionEndpoint
public import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory

namespace HodgeAtoms

universe u

/-- The blowup centre `Z × {0}` inside `X ×_S ℙ¹_S`, defined as the kernel ideal sheaf of
the product of the closed immersion `Z ↪ X` with the zero endpoint `0 : S → ℙ¹_S` over `S`. -/
@[blueprint "master_blowup_centre"]
def masterBlowupCentre {S : Scheme.{u}} (X : Over S) (I : X.left.IdealSheafData) :
    (X ⊗ Over.mk (ProjectiveSpace.toBase (Fin 2) S)).left.IdealSheafData :=
  ((Over.homMk I.subschemeι rfl : Over.mk (I.subschemeι ≫ X.hom) ⟶ X) ⊗ₘ
    scalingActionEndpoint (B := S) (0 : Fin 2)).left.ker

/-- The master blowup `W = Bl_{Z × {0}}(X ×_S ℙ¹_S)` as an object of `Over S`. -/
@[blueprint "master_blowup"]
def masterBlowup {S : Scheme.{u}} (X : Over S) (I : X.left.IdealSheafData) : Over S :=
  Over.mk ((masterBlowupCentre X I).blowUpπ ≫
    (X ⊗ Over.mk (ProjectiveSpace.toBase (Fin 2) S)).hom)

/-- The canonical blowdown morphism `φ̂ : W(X, I) ⟶ X ×_S ℙ¹_S` over `S`. -/
def masterBlowupBlowdown {S : Scheme.{u}} (X : Over S) (I : X.left.IdealSheafData) :
    masterBlowup X I ⟶ X ⊗ Over.mk (ProjectiveSpace.toBase (Fin 2) S) :=
  Over.homMk (masterBlowupCentre X I).blowUpπ rfl

/-- The canonical closed immersion `D̂(X, I) ⟶ W(X, I)` of the exceptional divisor into the
master blowup over `S`. -/
def masterBlowupExceptionalι {S : Scheme.{u}} (X : Over S) (I : X.left.IdealSheafData) :
    Over.mk ((masterBlowupCentre X I).exceptionalDivisor.subschemeι ≫
      (masterBlowupCentre X I).blowUpπ ≫
      (X ⊗ Over.mk (ProjectiveSpace.toBase (Fin 2) S)).hom) ⟶
    masterBlowup X I :=
  Over.homMk (masterBlowupCentre X I).exceptionalDivisor.subschemeι rfl

end HodgeAtoms
