module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.stack_deformation_space
public import Mathlib.LinearAlgebra.Isomorphisms
public import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.closed_substack_open_complement

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- The projection of the open complement of the zero fibre to the original stack. -/
def StackDeformationSpace.openProjection {B : Scheme.{u}} {W Z : StackOver B}
    {w : StackOver.Hom W Z} (D : StackDeformationSpace w) :
    StackOver.Hom (D.zero.openComplement D.total).1 Z :=
  show (D.zero.openComplement D.total).1.toOver ⟶ Z.toOver from
    (D.zero.openComplement D.total).2 ≫ D.projection



end HodgeAtoms.Stack
