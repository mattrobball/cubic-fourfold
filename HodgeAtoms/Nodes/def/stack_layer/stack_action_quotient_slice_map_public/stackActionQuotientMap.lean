module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_public.stackActionQuotient
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_slice_map_public.stackActionQuotientSliceMap
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Functor Opposite AlgebraicGeometry
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

universe u

namespace HodgeAtoms.Stack

variable {S : Scheme.{u}} (G : Grp (Over S))


variable [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]


/-- The induced morphism of bundled action quotients on a morphism of coherent actions. -/
def stackActionQuotientMap (X Y : FppfSliceStack S)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val)
    (B : CoherentGroupPresheafAction (yonedaGrp.obj G) Y.val)
    (α : A.action ⟶ B.action) :
    StackOver.Hom (stackActionQuotient G X A) (stackActionQuotient G Y B) := by
  let P := stackActionQuotientSlicePresentation G X A
  let Q := stackActionQuotientSlicePresentation G Y B
  have hP := stackActionQuotient_isStack G X A P.1 P.2.val P.2.property
  have hQ := stackActionQuotient_isStack G Y B Q.1 Q.2.val Q.2.property
  exact StackOver.ofSliceMap hP.1 hQ.1 hP.2 hQ.2
    (stackActionQuotientSliceMap G X Y A B α)


end HodgeAtoms.Stack
