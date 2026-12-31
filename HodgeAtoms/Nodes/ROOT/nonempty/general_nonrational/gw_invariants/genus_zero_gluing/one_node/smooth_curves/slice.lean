module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.smooth_curves.exists
public import HodgeAtoms.Nodes.def.stack_layer.stack_over.of_slice_map
import HodgeAtoms.Nodes.def.stack_layer.slice_extension.restriction_product

public section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
attribute [local instance] CategoryTheory.uliftCategory
attribute [local instance] strongTransCategory
set_option backward.isDefEq.respectTransparency false


local notation "S" => Spec (CommRingCat.of ℂ)

open HodgeAtoms.Nodes.def.stack_layer.slice_extension

/-- The chart comparison when the two stacks are obtained from the slice.
On the input side the representation is for the raw slice extension. -/
theorem universalCurveChart_ofSlice {F G : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0,1}}
    (hG : ∀ U : (Over S)ᵒᵖ, IsGroupoid (G.obj ⟨U⟩))
    (hS : G.IsStack (Scheme.fppfTopology.over S))
    (hCG : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (hCS : F.IsStack (Scheme.fppfTopology.over S))
    (α : F ⟶ G)
    (M : Over S) (q : (schemeStack M.left).toSchPseudofunctor ⟶ sliceExtension G)
    (hq : homOfStrongTrans (q.vcomp (sliceToBase G)) = yoneda.map M.hom)
    (R : SpaceRep (sliceExtensionMap α) q) (N : Over S) (r : N.left ⟶ M.left) (hr : r ≫ M.hom = N.hom)
    (d : yoneda.obj N.left ≅ R.space) (hd : d.hom ≫ R.toBase = yoneda.map r)
    (l : ℕ) (hl : 3 ≤ l) (W : universalStableMarkedCurve N l) :
    let B := StackOver.ofSlice G hG hS
    let C := StackOver.ofSlice F hCG hCS
    let π : StackInGroupoids.Hom C.X B.X := sliceExtensionMap α
    ∃ E : Bicategory.Equivalence (schemeStack N.left).toSchPseudofunctor
        (TauCeti.Stack.twoFiberProduct.{1,0} π q),
      Smooth N.hom ∧
      homOfStrongTrans ((E.hom.vcomp (TauCeti.Stack.twoFiberProduct.fst.{1,0} π q)).vcomp
        C.toBase) = yoneda.map N.hom ∧
      ∀ z : N.left, TauCeti.topologicalKrullDimAt N.left z =
        (((l - 3 : ℕ) : ℕ∞) : WithBot ℕ∞) := by
  intro B C π
  exact universalCurveChart_exists (B := B) (C := C) π (sliceExtensionMap_comp_sliceToBase α)
    M q hq R N r hr d hd l hl W

end HodgeAtoms.Stack
