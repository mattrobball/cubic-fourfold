module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map.api.strong_transformation.api
import all HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map.api.strong_transformation.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map.iso.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.h1_square_transport

public noncomputable section

open CategoryTheory Bicategory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
/-- The contraction over the family on the slice gives a contraction over the same
family on absolute stacks. Its comparison with the map on the slice is retained. -/
theorem forgettingSliceTransport
    {S : Scheme.{0}}
    {B C B' C' : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0, 1}}
    (q : C ⟶ B) (i : C ⟶ B') (q' : C' ⟶ B')
    (hB : ∀ U : (Over S)ᵒᵖ, IsGroupoid (B.obj ⟨U⟩))
    (hC : ∀ U : (Over S)ᵒᵖ, IsGroupoid (C.obj ⟨U⟩))
    (hB' : ∀ U : (Over S)ᵒᵖ, IsGroupoid (B'.obj ⟨U⟩))
    (hC' : ∀ U : (Over S)ᵒᵖ, IsGroupoid (C'.obj ⟨U⟩))
    (sB : B.IsStack (Scheme.fppfTopology.over S))
    (sC : C.IsStack (Scheme.fppfTopology.over S))
    (sB' : B'.IsStack (Scheme.fppfTopology.over S))
    (sC' : C'.IsStack (Scheme.fppfTopology.over S))
    (hX : ∀ U : (Over S)ᵒᵖ, IsGroupoid ((TauCeti.Stack.twoFiberProduct q' i).obj ⟨U⟩))
    (hY : ∀ U : (Over S)ᵒᵖ, IsGroupoid ((TauCeti.Stack.twoFiberProduct q q).obj ⟨U⟩))
    (sX : (TauCeti.Stack.twoFiberProduct q' i).IsStack (Scheme.fppfTopology.over S))
    (sY : (TauCeti.Stack.twoFiberProduct q q).IsStack (Scheme.fppfTopology.over S))
    (r : TauCeti.Stack.twoFiberProduct q' i ⟶ TauCeti.Stack.twoFiberProduct q q)
    (e : r ≫ TauCeti.Stack.twoFiberProduct.fst q q ≅ TauCeti.Stack.twoFiberProduct.snd q' i) :
    let a := sliceExtensionMap q'
    let b := sliceExtensionMap i
    let c := sliceExtensionMap q
    let x := TauCeti.Stack.twoFiberProduct.lift a b
      (sliceExtensionMap (TauCeti.Stack.twoFiberProduct.fst q' i))
      (sliceExtensionMap (TauCeti.Stack.twoFiberProduct.snd q' i))
      (sliceExtensionMap_twoFiberProduct_commIso q' i hC' hC hB' sC' sC sB' hX sX)
    let y := TauCeti.Stack.twoFiberProduct.lift c c
      (sliceExtensionMap (TauCeti.Stack.twoFiberProduct.fst q q))
      (sliceExtensionMap (TauCeti.Stack.twoFiberProduct.snd q q))
      (sliceExtensionMap_twoFiberProduct_commIso q q hC hC hB sC sC sB hY sY)
    ∃ R : TauCeti.Stack.twoFiberProduct a b ⟶ TauCeti.Stack.twoFiberProduct c c,
      Nonempty (R ≫ TauCeti.Stack.twoFiberProduct.fst c c ≅
        TauCeti.Stack.twoFiberProduct.snd a b) ∧
      Nonempty (x ≫ R ≅ sliceExtensionMap r ≫ y) := by
  let f := TauCeti.Stack.twoFiberProduct.fst q q
  let g := TauCeti.Stack.twoFiberProduct.snd q' i
  have hc : sliceExtensionMap r ≫ sliceExtensionMap f ≅ sliceExtensionMap (r ≫ f) := by
    have hc' := StackOver.ofSliceMapComp hX hY hC sX sY sC r f (r ≫ f)
      (Pseudofunctor.CoGrothendieck.mapCompIso r f).symm (fun _ => rfl)
    simpa only [StackOver.ofSliceMap_left] using hc'
  let h : sliceExtensionMap r ≫ sliceExtensionMap f ≅ sliceExtensionMap g :=
    hc ≪≫ sliceExtensionMapIso e
  exact forgettingSquareTransport (sliceExtensionMap q) (sliceExtensionMap i)
    (sliceExtensionMap q')
    (sliceExtensionMap_twoFiberProduct_isTwoCartesian q' i hC' hC hB' sC' sC sB' hX sX)
    (sliceExtensionMap_twoFiberProduct_isTwoCartesian q q hC hC hB sC sC sB hY sY)
    (sliceExtensionMap r) h

end HodgeAtoms.Stack
