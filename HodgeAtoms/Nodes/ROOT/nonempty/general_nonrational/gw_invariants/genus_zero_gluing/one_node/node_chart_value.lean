module
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.node_chart_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.node_chart_represent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.node_chart_arrow
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.matching_open
import HodgeAtoms.Nodes.def.stack_layer.marked_curve_stack.total_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.node_chart_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.node_family_point
import HodgeAtoms.Nodes.Concepts.is_mixed_stable_map_target_map.point_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_local
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_vertical
import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.faces_support

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_model
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.pulled_family
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.glued_maps

public section
open CategoryTheory Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open CategoryTheory.Pseudofunctor (CoGrothendieck)
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
open MarkedCurveSections
set_option backward.isDefEq.respectTransparency false

local notation "fib[" f "," T "]" => Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app f T)


local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g
local notation "pull(" a "," q ")" => twoFibreProductStack a q
local notation "π(" a "," q ")" => pulledCurves a q


theorem nodeFamilyMapComp {n : ℕ} {B C D : StackInGroupoids.{0}}
    {q : StackInGroupoids.Hom C B} {s : StackInGroupoids.Hom B (schemeStack (Spec (.of ℂ)))}
    (m : CurveStackModel n q s) (a : StackInGroupoids.Hom D B)
    {S : Scheme.{0}} {x y z : D.toSchPseudofunctor.obj ⟨op S⟩} (g : x ⟶ y) (h : y ⟶ z) :
    (m.familyMap (fib[a,⟨op S⟩].map (g ≫ h))).hom =
      (m.familyMap (fib[a,⟨op S⟩].map g)).hom ≫ (m.familyMap (fib[a,⟨op S⟩].map h)).hom := by
  unfold CurveStackModel.familyMap
  erw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp, familyHom_comp,
    Over.comp_left]
  rfl

theorem nodeChartValue {n : ℕ} {B C D : StackInGroupoids.{0}}
    {q : StackInGroupoids.Hom C B} {s : StackInGroupoids.Hom B (schemeStack (Spec (.of ℂ)))}
    (m : CurveStackModel n q s) (a : StackInGroupoids.Hom D B)
    {T U X S : Scheme.{0}} (d : StackInGroupoids.Hom (schemeStack T) D)
    (u : U ⟶ T) {p : X ⟶ U}
    {f : yoneda.obj X ⟶ (m.family (fib[a,⟨op T⟩].obj (fib[d,⟨op T⟩].obj ⟨⟨𝟙 T⟩⟩))).space.left.obj}
    (V : NodeChartRepresentation m a d u p f)
    (x : (schemeStack X).toSchPseudofunctor.obj ⟨op S⟩)
    {y : (schemeStack U).toSchPseudofunctor.obj ⟨op S⟩}
    {w : pull(a,q).toSchPseudofunctor.obj ⟨op S⟩}
    (α : fib[V.v,⟨op S⟩].obj x ⟶ w)
    (β : fib[schemeStackMap p,⟨op S⟩].obj x ⟶ y)
    (δ : fib[π(a,q),⟨op S⟩].obj w ⟶ fib[(schemeStackMap u).vcomp d,⟨op S⟩].obj y)
    (hc : fib[π(a,q),⟨op S⟩].map α ≫ δ =
      cellAt V.cell.hom ⟨op S⟩ x ≫ fib[(schemeStackMap u).vcomp d,⟨op S⟩].map β) :
    yoneda.map x.down.as ≫ f =
      (m.point a S w).hom ≫ (m.familyMap (fib[a,⟨op S⟩].map δ)).hom ≫
        HodgeAtoms.markedCurveTotalMap ((CoGrothendieck.map (a.vcomp m.b)).map
          ((CoGrothendieck.map d).map (nodeChartArrow (y.down.as ≫ u)))) := by
  have h := nodeChartTransport m a d u β (cellAt V.cell.hom ⟨op S⟩ x)
  rw [← hc, nodeFamilyMapComp, Category.assoc] at h
  have e := congrArg ((m.point a S (fib[V.v,⟨op S⟩].obj x)).hom ≫ ·) h
  rw [← Category.assoc] at e
  have hv := congrArg InducedCategory.Hom.hom (nodePointVertical m a S α)
  change (m.point a S (fib[V.v,⟨op S⟩].obj x)).hom ≫
    (m.familyMap (fib[a,⟨op S⟩].map (fib[π(a,q),⟨op S⟩].map α))).hom = (m.point a S w).hom at hv
  rw [hv] at e
  exact (V.value S x.down.as).symm.trans e.symm

end HodgeAtoms.Stack
