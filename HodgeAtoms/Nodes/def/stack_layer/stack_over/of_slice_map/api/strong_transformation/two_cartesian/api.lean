module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map.api.strong_transformation.api
import all HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map.api.strong_transformation.api
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square

public section

open CategoryTheory AlgebraicGeometry Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Extending the two projections of a slice 2-fibre product via `StackOver.ofSliceMap`
forms a 2-Cartesian square of stacks in groupoids. -/
theorem StackOver.ofSliceMap_twoFiberProduct_isTwoCartesian {S : Scheme.{u}}
    {F G H : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}} (α : F ⟶ H) (β : G ⟶ H)
    (hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (hG : ∀ U : (Over S)ᵒᵖ, IsGroupoid (G.obj ⟨U⟩))
    (hH : ∀ U : (Over S)ᵒᵖ, IsGroupoid (H.obj ⟨U⟩))
    (hFs : F.IsStack (Scheme.fppfTopology.over S))
    (hGs : G.IsStack (Scheme.fppfTopology.over S))
    (hHs : H.IsStack (Scheme.fppfTopology.over S))
    (hT : ∀ U : (Over S)ᵒᵖ,
      IsGroupoid ((TauCeti.Stack.twoFiberProduct.{u + 1, u} α β).obj ⟨U⟩))
    (hTs : (TauCeti.Stack.twoFiberProduct.{u + 1, u} α β).IsStack
      (Scheme.fppfTopology.over S)) :
    IsTwoCartesian
      (StackOver.ofSliceMap hT hF hTs hFs (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} α β)).left
      (StackOver.ofSliceMap hT hG hTs hGs (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} α β)).left
      (StackOver.ofSliceMap hF hH hFs hHs α).left
      (StackOver.ofSliceMap hG hH hGs hHs β).left := by
  rw [StackOver.ofSliceMap_left, StackOver.ofSliceMap_left,
    StackOver.ofSliceMap_left, StackOver.ofSliceMap_left]
  exact ⟨sliceExtensionMap_twoFiberProduct_isTwoCartesian α β hF hG hH hFs hGs hHs hT hTs,
    rfl, HEq.rfl, HEq.rfl⟩

end HodgeAtoms.Stack
