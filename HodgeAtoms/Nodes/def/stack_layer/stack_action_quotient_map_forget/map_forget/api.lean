module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_slice_map
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_slice_map_public.stackActionQuotientMap
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_map_forget
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map.api

/-! # The map of action quotients lies over BG -/

public section

open CategoryTheory CategoryTheory.Functor Opposite AlgebraicGeometry
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

universe u

namespace HodgeAtoms.Stack

variable {S : Scheme.{u}} (G : Grp (Over S))
variable [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]

/-- The map of action quotients of an equivariant map commutes with the maps to BG. -/
theorem stackActionQuotientMap_forget_iso (X Y : FppfSliceStack S)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val)
    (D : CoherentGroupPresheafAction (yonedaGrp.obj G) Y.val)
    (f : A.action ⟶ D.action) :
    Nonempty (@Iso
      ((stackActionQuotient G X A).X.toSchPseudofunctor ⟶
        (quotientStackOver G.X (Over.mk (𝟙 S))).X.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory
      ((stackActionQuotientMap G X Y A D f).left.vcomp (stackActionQuotientForget G Y D).left)
      ((stackActionQuotientForget G X A).left)) := by
  refine ⟨StackOver.ofSliceMapComp _ _ _ _ _ _
    (stackActionQuotientSliceMap G X Y A D f) (stackActionQuotientSliceForget G Y D)
    (stackActionQuotientSliceForget G X A)
    (stackActionQuotientSliceForgetComparison G X Y A D f)
    (fun x => stackActionQuotientSliceForgetComparison_base G X Y A D f x)⟩

end HodgeAtoms.Stack
