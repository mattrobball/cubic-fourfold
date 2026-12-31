module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.strong_trans_of_fibred_functor
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map
import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.slice_is_stack
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_public.stackActionQuotient
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.quotient_stack_over
public import Mathlib.CategoryTheory.Monoidal.Braided.Opposite
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Functor Opposite AlgebraicGeometry
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

universe u

namespace HodgeAtoms.Stack

variable {S : Scheme.{u}} (G : Grp (Over S))

/-- The map from the slice presentation of the action quotient to the slice
presentation of BG, forgetting the equivariant map out of each torsor. -/
def stackActionQuotientSliceForget (X : FppfSliceStack S)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val) :
    (stackActionQuotientSlicePresentation G X A).1 ⟶
      quotientSlice G.X (Over.mk (𝟙 S)) := by
  let P := stackActionQuotientSlicePresentation G X A
  let f := P.2.val.functor ⋙ Pseudofunctor.CoGrothendieck.forget _
  have groupoid (U : (Over S)ᵒᵖ) :
      IsGroupoid ((quotientSlice G.X (Over.mk (𝟙 S))).obj ⟨U⟩) := by
    change IsGroupoid (QuotientStackObj G.X (Over.mk (𝟙 S)) U.unop)
    infer_instance
  have overMap : f ⋙ Pseudofunctor.CoGrothendieck.forget (quotientSlice G.X (Over.mk (𝟙 S))) ≅
      Pseudofunctor.CoGrothendieck.forget P.1 := eqToIso P.2.property
  exact strongTransOfFibredFunctor groupoid f overMap

variable [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]



/-- The classifying morphism from a stack action quotient to BG. -/
def stackActionQuotientForget (X : FppfSliceStack S)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val) :
    StackOver.Hom (stackActionQuotient G X A) (quotientStackOver G.X (Over.mk (𝟙 S))) := by
  let P := stackActionQuotientSlicePresentation G X A
  have hP := stackActionQuotient_isStack G X A P.1 P.2.val P.2.property
  have groupoid (U : (Over S)ᵒᵖ) :
      IsGroupoid ((quotientSlice G.X (Over.mk (𝟙 S))).obj ⟨U⟩) := by
    change IsGroupoid (QuotientStackObj G.X (Over.mk (𝟙 S)) U.unop)
    infer_instance
  exact StackOver.ofSliceMap hP.1 groupoid hP.2
    (private_decl% (quotientSlice_isStack G.X (Over.mk (𝟙 S))))
    (stackActionQuotientSliceForget G X A)

end HodgeAtoms.Stack
