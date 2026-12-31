module

public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_public.stackActionMixedQuotientMap
import all HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_public.stackActionMixedQuotientMap

public section

open CategoryTheory AlgebraicGeometry
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Defining formula for `stackActionMixedQuotientMap`. -/
theorem stackActionMixedQuotientMap_eq {S : Scheme.{u}} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    (X : FppfSliceStack S) (A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val)
    (B : Over S) (P : QuotientStackObj G.X (Over.mk (𝟙 S)) B)
    (Y : FppfSliceStack S) (D : CoherentGroupPresheafAction (yonedaGrp.obj G) Y.val)
    (f : A.action ⟶ D.action) :
    stackActionMixedQuotientMap G X A B P Y D f =
      stackActionMixedQuotientMapAlong G X A
        (Classical.choose (torsor_classifyingMap_exists G.X B P)) Y D f :=
  by rfl

end HodgeAtoms.Stack
