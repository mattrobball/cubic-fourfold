module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.slice_is_stack
public import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_public.twoFibreProductBaseChangeOfSlice

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

universe u

namespace HodgeAtoms.Stack

variable {S : Scheme.{u}} (G : Grp (Over S))
  [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
  (X : FppfSliceStack S) (A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val)
  (B : Over S) (P : QuotientStackObj G.X (Over.mk (𝟙 S)) B)






/-- Base change of equivariant postcomposition along a specified morphism to `BG`. -/
def stackActionMixedQuotientMapAlong
    {C : StackOver S} (c : StackOver.Hom C (quotientStackOver G.X (Over.mk (𝟙 S))))
    (Y : FppfSliceStack S) (D : CoherentGroupPresheafAction (yonedaGrp.obj G) Y.val)
    (f : A.action ⟶ D.action) :
    StackOver.Hom (StackOver.twoFibreProduct (stackActionQuotientForget G X A) c)
      (StackOver.twoFibreProduct (stackActionQuotientForget G Y D) c) := by
  let presX := stackActionQuotientSlicePresentation G X A
  let presY := stackActionQuotientSlicePresentation G Y D
  have hP := stackActionQuotient_isStack G X A presX.1 presX.2.val presX.2.property
  have hQ := stackActionQuotient_isStack G Y D presY.1 presY.2.val presY.2.property
  have groupoid : ∀ U : (Over S)ᵒᵖ, IsGroupoid ((quotientSlice G.X (Over.mk (𝟙 S))).obj ⟨U⟩) :=
    fun U => by
      change IsGroupoid (QuotientStackObj G.X (Over.mk (𝟙 S)) U.unop)
      infer_instance
  exact StackOver.twoFibreProductBaseChangeOfSlice hP.1 hQ.1 groupoid hP.2 hQ.2
    (quotientSlice_isStack G.X (Over.mk (𝟙 S)))
    (stackActionQuotientSliceMap G X Y A D f)
    (stackActionQuotientSliceForget G Y D)
    (stackActionQuotientSliceForget G X A)
    (stackActionQuotientSliceForgetComparison G X Y A D f)
    (stackActionQuotientSliceForgetComparison_base G X Y A D f)
    c



end HodgeAtoms.Stack
