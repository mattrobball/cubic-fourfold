module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_cell
public import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct
import all HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_cell
import all HodgeAtoms.Nodes.«def».stack_layer.edidin_graham_relative_mixed_spaces.induced_diagram
import HodgeAtoms.Nodes.«def».stack_layer.two_fibre_product_change_of_first_factor_cartesian
import HodgeAtoms.Nodes.«def».stack_layer.two_fibre_product_lift_with_cells.api
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products_public.twoFibreProductComm

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

universe u

namespace HodgeAtoms.Stack

/-- The base change square of slice extensions is 2-Cartesian with the cell
`twoFibreProductBaseChangeOfSliceCell`: the lift of its two edges with that cell is an equivalence
on every test scheme. -/
theorem StackOver.twoFibreProductBaseChangeOfSliceCell_lift_isEquivalence {S : Scheme.{u}}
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
    {B : StackOver S} (c : StackOver.Hom B (StackOver.ofSlice K hKG hKS))
    (b : Scheme.{u}ᵒᵖ) :
    ((TauCeti.Stack.twoFiberProduct.lift.{u + 1, u}
      (StackOver.ofSliceMap hFG hHG hFS hHS α).left
      (StackOver.twoFibreProductFst (StackOver.ofSliceMap hHG hKG hHS hKS β) c).left
      (StackOver.twoFibreProductFst (StackOver.ofSliceMap hFG hKG hFS hKS δ) c).left
      (StackOver.twoFibreProductBaseChangeOfSlice hFG hHG hKG hFS hHS hKS α β δ
        eSlice heSlice c).left
      (StackOver.twoFibreProductBaseChangeOfSliceCell hFG hHG hKG hFS hHS hKS α β δ
        eSlice heSlice c)).app ⟨b⟩).toFunctor.IsEquivalence := by
  let qX := StackOver.ofSliceMap hFG hKG hFS hKS δ
  let qY := StackOver.ofSliceMap hHG hKG hHS hKS β
  let u := StackOver.ofSliceMap hFG hHG hFS hHS α
  let θf := StackOver.ofSliceMapComp hFG hHG hKG hFS hHS hKS α β δ eSlice heSlice
  let qXL : (StackOver.ofSlice F hFG hFS).X.toSchPseudofunctor ⟶
    (StackOver.ofSlice K hKG hKS).X.toSchPseudofunctor := qX.left
  let cL : B.X.toSchPseudofunctor ⟶ (StackOver.ofSlice K hKG hKS).X.toSchPseudofunctor := c.left
  let uL : (StackOver.ofSlice F hFG hFS).X.toSchPseudofunctor ⟶
    (StackOver.ofSlice H hHG hHS).X.toSchPseudofunctor := u.left
  let π₁X : (StackOver.twoFibreProduct qX c).X.toSchPseudofunctor ⟶
      (StackOver.ofSlice F hFG hFS).X.toSchPseudofunctor :=
    TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} qXL cL
  exact twoFibreProduct_changeOfFirstFactor_lift_isEquivalence qX.left qY.left c.left u.left θf
    (StackOver.twoFibreProductBaseChange qX qY c u θf).left
    (StackOver.twoFibreProductBaseChangeCells qX qY c u θf).1.symm
    (StackOver.twoFibreProductBaseChangeCells qX qY c u θf).2.symm
    (StackOver.twoFibreProductLiftWithCells_comm qY c
      (StackOver.Hom.mk' (π₁X ≫ uL)
        (fun T x => u.str_app T ((π₁X.app ⟨Opposite.op T⟩).toFunctor.obj x)))
      (StackOver.twoFibreProductSnd qX c)
      ((α_ π₁X uL qY.left) ≪≫ (Bicategory.whiskerLeftIso π₁X θf) ≪≫
        twoFibreProductComm.{u, u + 1} qXL cL)) b

end HodgeAtoms.Stack
