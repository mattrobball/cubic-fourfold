module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.stack_layer.coherent_stack_action_quotient
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map
public import HodgeAtoms.Nodes.«def».stack_layer.torus_fixed_diagram
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false

set_option quotPrecheck false in
local notation "OnBase" X:max => StackOver.ofSlice (X).val (X).property.1 (X).property.2

variable {S : Scheme.{u}} (G : Grp (Over S)) {X Y : FppfSliceStack S}
variable {A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val}
variable {B : CoherentGroupPresheafAction (yonedaGrp.obj G) Y.val}





/-- The morphism of quotients induced by a morphism of the action pseudofunctors. -/
@[blueprint "coherent_stack_quotient_map"]
def coherentStackQuotientMap (Q : CoherentStackActionQuotient A)
    (R : CoherentStackActionQuotient B) (α : A.action ⟶ B.action) :
    StackOver.Hom (OnBase Q.stack) (OnBase R.stack) :=
  let q := (Q.essSurj R.stack (α ≫ R.quotient)).choose
  StackOver.ofSliceMap Q.stack.property.1 R.stack.property.1
    Q.stack.property.2 R.stack.property.2 q


end HodgeAtoms.Stack
