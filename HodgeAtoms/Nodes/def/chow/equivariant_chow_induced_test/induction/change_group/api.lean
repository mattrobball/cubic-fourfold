module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_change_group
import all HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_change_group

public section

open CategoryTheory AlgebraicGeometry
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The change-of-group map is the extension of the descended slice map. -/
theorem stackActionQuotientChangeGroupMap_eq {S : Scheme.{u}} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom] {H : Grp (Over S)}
    [IsAffineHom H.X.hom] [Flat H.X.hom] [LocallyOfFinitePresentation H.X.hom]
    (ρ : H ⟶ G) (X : FppfSliceStack S)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val)
    (c : A.action ⟶
      (trivialCoherentAction (yonedaGrp.obj G) (stackActionQuotientSliceStack G X A).val).action) :
    let P := stackActionQuotientSliceStack H X (A.restrictGroup (yonedaGrp.map ρ))
    let Q := stackActionQuotientSliceStack G X A
    stackActionQuotientChangeGroupMap G ρ X A c =
      StackOver.ofSliceMap P.property.1 Q.property.1 P.property.2 Q.property.2
        (torsorQuotientCoconeDescentMap ρ X Q A c) := by
  rfl

end HodgeAtoms.Stack
