module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».stack_layer.edidin_graham_relative_mixed_spaces.induced_diagram
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change_public.twoFibreProductFst
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_public.stackActionMixedQuotientMapAlong
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_slice_map_public.stackActionQuotientMap

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

universe u

namespace HodgeAtoms.Stack

/-- The invertible modification filling the square of a base change of 2-fibre products: from
the first projection followed by the given morphism to the base change followed by the first
projection. It is part of the 2-universal property that constructs the base change. -/
def StackOver.twoFibreProductBaseChangeCell {S : Scheme.{u}} {X Y Z B : StackOver S}
    (qX : StackOver.Hom X Z) (qY : StackOver.Hom Y Z) (c : StackOver.Hom B Z)
    (u : StackOver.Hom X Y)
    (θf : @CategoryTheory.Iso (X.X.toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor) _
      ((u.left : X.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor) ≫
        (qY.left : Y.X.toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor))
      (qX.left : X.X.toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor)) :
    @CategoryTheory.Iso
      ((StackOver.twoFibreProduct qX c).X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor) _
      ((StackOver.twoFibreProductFst qX c).left ≫
        (u.left : X.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor))
      ((StackOver.twoFibreProductBaseChange qX qY c u θf).left ≫
        (StackOver.twoFibreProductFst qY c).left) :=
  (StackOver.twoFibreProductBaseChangeCells qX qY c u θf).1

/-- The invertible modification of `twoFibreProductBaseChangeCell` for the base change of the
morphism of slice extensions induced by `α : F ⟶ H` over `K`. -/
def StackOver.twoFibreProductBaseChangeOfSliceCell {S : Scheme.{u}}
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
    let hδ := StackOver.ofSliceMap hFG hKG hFS hKS δ
    let hβ := StackOver.ofSliceMap hHG hKG hHS hKS β
    let hα := StackOver.ofSliceMap hFG hHG hFS hHS α
    @CategoryTheory.Iso
      ((StackOver.twoFibreProduct hδ c).X.toSchPseudofunctor ⟶
        (StackOver.ofSlice H hHG hHS).X.toSchPseudofunctor) _
      ((StackOver.twoFibreProductFst hδ c).left ≫
        (hα.left : (StackOver.ofSlice F hFG hFS).X.toSchPseudofunctor ⟶
          (StackOver.ofSlice H hHG hHS).X.toSchPseudofunctor))
      ((StackOver.twoFibreProductBaseChangeOfSlice hFG hHG hKG hFS hHS hKS α β δ
        eSlice heSlice c).left ≫ (StackOver.twoFibreProductFst hβ c).left) :=
  StackOver.twoFibreProductBaseChangeCell
    (StackOver.ofSliceMap hFG hKG hFS hKS δ)
    (StackOver.ofSliceMap hHG hKG hHS hKS β)
    c
    (StackOver.ofSliceMap hFG hHG hFS hHS α)
    (StackOver.ofSliceMapComp hFG hHG hKG hFS hHS hKS α β δ eSlice heSlice)

end HodgeAtoms.Stack
