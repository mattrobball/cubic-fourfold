module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack.hom_schemeStack_eq_of_iso

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Composition of morphisms of stacks with values in a scheme is associative. -/
theorem vcomp_assoc_schemeStack {X Y Z : StackInGroupoids.{u}} {A : Scheme.{u}}
    (f : StackInGroupoids.Hom X Y) (g : StackInGroupoids.Hom Y Z)
    (k : StackInGroupoids.Hom Z (schemeStack A)) :
    f.vcomp (g.vcomp k) = (f.vcomp g).vcomp k :=
  (hom_schemeStack_eq_of_iso (Pseudofunctor.StrongTrans.associator f g k)).symm

end HodgeAtoms.Stack
