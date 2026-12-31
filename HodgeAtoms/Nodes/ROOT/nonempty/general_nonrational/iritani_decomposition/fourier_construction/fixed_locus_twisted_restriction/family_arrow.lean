module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.family_total
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.marked_map_total.api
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

theorem bigJFixed_family_arrow {Y : SmoothProjectiveComplexVariety}
    {k : ℕ} {δ : IntegralSingularHomology 2 (ComplexPoint Y.over)}
    {z z' : (stableMapDMRealization Y k δ).X.toSchPseudofunctor.CoGrothendieck} (f : z ⟶ z') :
    (stableMapCurve Y k δ).map f =
      markedMapTotalCurveMap (degreeStableMapProperty Y k δ)
        ((sliceExtensionTotalComparison Degree(Y,k,δ)).map f) := by
  change markedMapCurveMap ((stableMapFamily Y k δ).map f) = _
  rw [markedMapCurveMap_eq, markedMapTotalCurveMap_eq]
  rfl

end HodgeAtoms
