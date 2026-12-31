module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_map_forget
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map.api
public import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_public.twoFibreProductBaseChange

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





/-- Base change along `c : B ⟶ StackOver.ofSlice K` of the morphism of slice extensions
induced by `α : F ⟶ H` over `K`, using the canonical forgetful compatibility
`StackOver.ofSliceMapComp`. -/
def StackOver.twoFibreProductBaseChangeOfSlice {S : Scheme.{u}}
    {F H K : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (hFG : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (hHG : ∀ U : (Over S)ᵒᵖ, IsGroupoid (H.obj ⟨U⟩))
    (hKG : ∀ U : (Over S)ᵒᵖ, IsGroupoid (K.obj ⟨U⟩))
    (hFS : F.IsStack (Scheme.fppfTopology.over S))
    (hHS : H.IsStack (Scheme.fppfTopology.over S))
    (hKS : K.IsStack (Scheme.fppfTopology.over S))
    (α : F ⟶ H) (β : H ⟶ K) (δ : F ⟶ K)
    (eSlice : Pseudofunctor.CoGrothendieck.map α ⋙ Pseudofunctor.CoGrothendieck.map β ≅
      Pseudofunctor.CoGrothendieck.map δ)
    (heSlice : ∀ x : F.CoGrothendieck,
      (Pseudofunctor.CoGrothendieck.forget K).map (eSlice.hom.app x) = 𝟙 x.base)
    {B : StackOver S} (c : StackOver.Hom B (StackOver.ofSlice K hKG hKS)) :
    StackOver.Hom
      (StackOver.twoFibreProduct
        (StackOver.ofSliceMap hFG hKG hFS hKS δ) c)
      (StackOver.twoFibreProduct
        (StackOver.ofSliceMap hHG hKG hHS hKS β) c) :=
  StackOver.twoFibreProductBaseChange
    (StackOver.ofSliceMap hFG hKG hFS hKS δ)
    (StackOver.ofSliceMap hHG hKG hHS hKS β)
    c
    (StackOver.ofSliceMap hFG hHG hFS hHS α)
    (StackOver.ofSliceMapComp hFG hHG hKG hFS hHS hKS α β δ eSlice heSlice)




end HodgeAtoms.Stack
