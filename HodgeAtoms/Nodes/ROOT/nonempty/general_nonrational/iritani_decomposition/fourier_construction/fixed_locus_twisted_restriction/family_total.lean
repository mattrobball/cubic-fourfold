module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.ordered_induction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.stable_curve
public import HodgeAtoms.Nodes.def.stack_layer.stack_over.of_slice_map.api.strong_transformation.api
public import HodgeAtoms.Nodes.def.stack_layer.stack_over.of_slice_map.total_comparison.api
public import HodgeAtoms.Nodes.Concepts.marked_map_total_curve_map.formula.api
public section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open TauCeti.AlgebraicGeometry
namespace HodgeAtoms
set_option quotPrecheck false
local notation "S" => Spec (CommRingCat.of ℂ)
open Stack AlgebraicTopology.Singular
open scoped Bicategory Pseudofunctor.StrongTrans
set_option cleanup.letToHave false
local notation "OnBase" F:max => StackOver.ofSlice (F).val (F).property.1 (F).property.2
attribute [local instance] degreeStableMapProperty_isClosed
local notation "Degree(" Y "," h "," d ")" =>
  (degreeStableMapProperty Y h d).fullsubcategory

local notation "real(" X "," Y "," n "," β "," p ")" =>
  StackOver.ofSliceMap (X).property.1 (HilbertGraph.homologicalDegreeComponent_isGroupoid.{0} Y n β)
    (X).property.2 (HilbertGraph.homologicalDegreeComponent_isStack.{0} Y n β) p


open Pseudofunctor (CoGrothendieck)
local notation "cmp" => @CategoryStruct.comp (Over (schemeStack S)) inferInstance _ _ _

open HodgeAtoms.Nodes.«def».stack_layer.slice_extension in
theorem bigJFixed_family_total (X : FppfSliceStack S)
    {H : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0,1}}
    (hg : ∀ U : (Over S)ᵒᵖ, IsGroupoid (H.obj ⟨U⟩))
    (hs : H.IsStack (Scheme.fppfTopology.over S))
    (α : X.val ⟶ H) {Q : StackOver S} (j : StackOver.Hom Q (OnBase X)) :
    CoGrothendieck.map (cmp j (StackOver.ofSliceMap X.property.1 hg X.property.2 hs α)).left ⋙
        sliceExtensionTotalComparison H =
      (CoGrothendieck.map j.left ⋙ sliceExtensionTotalComparison X.val) ⋙ CoGrothendieck.map α := by
  change CoGrothendieck.map (j.left.vcomp (StackOver.ofSliceMap X.property.1 hg X.property.2 hs α).left) ⋙ _ = _
  rw [StackOver.ofSliceMap_left]
  have h := CoGrothendieck.map_comp_eq j.left (sliceExtensionMap α)
  refine (congrArg (fun f => f ⋙ sliceExtensionTotalComparison H) h).trans ?_
  have h' := congrArg (fun f => CoGrothendieck.map j.left ⋙ f) (bigJFixed_slice_compare α)
  exact h'

end HodgeAtoms
