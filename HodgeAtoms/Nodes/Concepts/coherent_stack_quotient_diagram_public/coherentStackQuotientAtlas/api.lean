module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientAtlas
import all HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientAtlas

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false

set_option quotPrecheck false in
local notation "OnBase" X:max => StackOver.ofSlice (X).val (X).property.1 (X).property.2

variable {S : Scheme.{u}} (G : Grp (Over S)) {X : FppfSliceStack S}
variable {A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val}

/-- The quotient atlas is the extension to bundled stacks of the quotient transformation
restricted to the identity labels. -/
theorem coherentStackQuotientAtlas_def (Q : CoherentStackActionQuotient A) :
    coherentStackQuotientAtlas G Q =
      (StackOver.ofSliceMap X.property.1 Q.stack.property.1 X.property.2 Q.stack.property.2
        (A.restrict ▸ identityLabelProjection G Q.stack.val ▸
          (yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.whiskerLeft Q.quotient) :
        StackOver.Hom (OnBase X) (OnBase Q.stack)) := by
  rfl

end HodgeAtoms.Stack
