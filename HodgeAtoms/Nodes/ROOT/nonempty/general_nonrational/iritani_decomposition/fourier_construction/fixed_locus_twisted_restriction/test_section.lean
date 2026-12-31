module
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.node_chart_sections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.node_chart_cartesian
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.node_point_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.node_family_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.node_family_section
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_local
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_total_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_vertical
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.vector_quotient_stack_algebraic.slice_action_map_inclusion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.node_chart_arrow
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.matching_open
import HodgeAtoms.Nodes.def.stack_layer.marked_curve_stack.total_map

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

/-- A point of the curve over a test scheme is represented by an object of the
pulled curve, with the comparison arrow to the specified base object. -/
theorem bigJFixed_test_section {n : ℕ} {B C D : StackInGroupoids.{0}}
    {q : StackInGroupoids.Hom C B} {s : StackInGroupoids.Hom B (schemeStack (Spec (.of ℂ)))}
    (m : CurveStackModel n q s) (a : StackInGroupoids.Hom D B)
    {T S : Scheme.{0}} (d : StackInGroupoids.Hom (schemeStack T) D)
    (b : S ⟶ T)
    (f : yoneda.obj S ⟶ (m.family (fib[a,⟨op T⟩].obj (fib[d,⟨op T⟩].obj ⟨⟨𝟙 T⟩⟩))).space.left.obj)
    (h : f ≫ (m.family (fib[a,⟨op T⟩].obj (fib[d,⟨op T⟩].obj ⟨⟨𝟙 T⟩⟩))).space.hom.hom =
      yoneda.map b) :
    ∃ (w : pull(a,q).toSchPseudofunctor.obj ⟨op S⟩)
      (θ : fib[π(a,q),⟨op S⟩].obj w ⟶ fib[d,⟨op S⟩].obj ⟨⟨b⟩⟩),
      (m.point a S w).hom ≫ (m.familyMap (fib[a,⟨op S⟩].map θ)).hom ≫
        HodgeAtoms.markedCurveTotalMap ((CoGrothendieck.map (a.vcomp m.b)).map
          ((CoGrothendieck.map d).map (nodeChartArrow b))) = f := by
  obtain ⟨r,hr,hn,he⟩ := nodeChartSections m a d b (𝟙 S) f
    (by rw [h, yoneda.map_id, Category.id_comp])
  obtain ⟨v,o,ho⟩ := nodeFamilySection m a ((schemeStackMap (𝟙 S)).vcomp
    ((schemeStackMap b).vcomp d)) r hr hn
  have hv := ho S ⟨⟨𝟙 S⟩⟩
  have hk := he S (𝟙 S)
  have aux (k : S ⟶ T) (ek : k = b)
      (w : pull(a,q).toSchPseudofunctor.obj ⟨op S⟩)
      (θ : fib[π(a,q),⟨op S⟩].obj w ⟶ fib[d,⟨op S⟩].obj ⟨⟨k⟩⟩)
      (hk : (m.point a S w).hom ≫ (m.familyMap (fib[a,⟨op S⟩].map θ)).hom ≫
        HodgeAtoms.markedCurveTotalMap ((CoGrothendieck.map (a.vcomp m.b)).map
          ((CoGrothendieck.map d).map (nodeChartArrow k))) = f) :
      ∃ (w : pull(a,q).toSchPseudofunctor.obj ⟨op S⟩)
        (θ : fib[π(a,q),⟨op S⟩].obj w ⟶ fib[d,⟨op S⟩].obj ⟨⟨b⟩⟩),
        (m.point a S w).hom ≫ (m.familyMap (fib[a,⟨op S⟩].map θ)).hom ≫
          HodgeAtoms.markedCurveTotalMap ((CoGrothendieck.map (a.vcomp m.b)).map
            ((CoGrothendieck.map d).map (nodeChartArrow b))) = f := by
    subst k
    exact ⟨w, θ, hk⟩
  refine aux ((𝟙 S ≫ 𝟙 S) ≫ b) (by simp) (fib[v,⟨op S⟩].obj ⟨⟨𝟙 S⟩⟩)
    ((o.inv.as.app ⟨op S⟩).toNatTrans.app ⟨⟨𝟙 S⟩⟩) ?_
  rw [← Category.assoc]
  exact (congrArg (· ≫ _) (congrArg InducedCategory.Hom.hom hv)).trans
    (hk.trans ((congrArg (· ≫ f) (yoneda.map_id S)).trans (Category.id_comp _)))

end HodgeAtoms.Stack
