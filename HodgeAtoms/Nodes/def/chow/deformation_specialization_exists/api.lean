module

public import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists
import all HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- The projection of the open part of a deformation space to the original stack is the open
inclusion followed by the projection of the total space. -/
theorem StackDeformationSpace.openProjection_left {B : Scheme.{u}} {W Z : StackOver B}
    {w : StackOver.Hom W Z} (D : StackDeformationSpace w) :
    D.openProjection.left =
      (D.zero.openComplement D.total).2.left.vcomp D.projection.left := by rfl

end HodgeAtoms.Stack
