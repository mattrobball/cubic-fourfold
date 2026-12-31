module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.stack_layer.coherent_stack_action_quotient
public import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map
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




/-- Restrict the quotient transformation to the identity labels of the group presheaf. -/
@[blueprint "coherent_stack_quotient_atlas"]
def coherentStackQuotientAtlas (Q : CoherentStackActionQuotient A) :
    StackOver.Hom (OnBase X) (OnBase Q.stack) := by
  let J := (yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor
  let h := identityLabelProjection G Q.stack.val
  let j : X.val ⟶ Q.stack.val := A.restrict ▸ h ▸ J.whiskerLeft Q.quotient
  exact StackOver.ofSliceMap X.property.1 Q.stack.property.1
    X.property.2 Q.stack.property.2 j



end HodgeAtoms.Stack
