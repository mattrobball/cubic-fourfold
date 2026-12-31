module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_public.stackActionMixedQuotientMap
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_slice_map_public.stackActionQuotientMap
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_public.stackActionMixedQuotientMap.api
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_public.twoFibreProductBaseChange
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_public.twoFibreProductBaseChange.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_public.stackActionMixedQuotientMapAlong

/-! # The mixed map is a base change -/

public section

open CategoryTheory Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

universe u

namespace HodgeAtoms.Stack

/-- The mixed map and the map of action quotients form a 2-Cartesian square with the
projections to the action quotients. -/
theorem stackActionMixedQuotientMap_isTwoCartesian {S : Scheme.{u}} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    (X : FppfSliceStack S) (A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val)
    (B : Over S) (P : QuotientStackObj G.X (Over.mk (𝟙 S)) B)
    (Y : FppfSliceStack S) (D : CoherentGroupPresheafAction (yonedaGrp.obj G) Y.val)
    (f : A.action ⟶ D.action) :
    IsTwoCartesian (stackActionMixedQuotientMap G X A B P Y D f).left
      (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (stackActionQuotientForget G X A).left
        (Classical.choose (torsor_classifyingMap_exists G.X B P)).left)
      (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (stackActionQuotientForget G Y D).left
        (Classical.choose (torsor_classifyingMap_exists G.X B P)).left)
      (stackActionQuotientMap G X Y A D f).left := by
  rw [stackActionMixedQuotientMap_eq]
  exact (StackOver.twoFibreProductBaseChange_isTwoCartesian _ _ _ _ _).1

end HodgeAtoms.Stack
