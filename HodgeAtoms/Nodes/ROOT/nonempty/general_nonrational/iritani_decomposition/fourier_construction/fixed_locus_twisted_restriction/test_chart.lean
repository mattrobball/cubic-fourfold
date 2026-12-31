module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.test_section
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.node_chart_value
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.node_chart_transport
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

/-- A Cartesian chart of the pulled stack curve represents the actual marked family
on every test scheme. -/
theorem bigJFixed_test_chart {n : ℕ} {B C D : StackInGroupoids.{0}}
    {q : StackInGroupoids.Hom C B} {s : StackInGroupoids.Hom B (schemeStack (Spec (.of ℂ)))}
    (m : CurveStackModel n q s) (a : StackInGroupoids.Hom D B)
    {T U X S : Scheme.{0}} (d : StackInGroupoids.Hom (schemeStack T) D)
    (u : U ⟶ T) {p : X ⟶ U}
    {f : yoneda.obj X ⟶ (m.family (fib[a,⟨op T⟩].obj (fib[d,⟨op T⟩].obj ⟨⟨𝟙 T⟩⟩))).space.left.obj}
    (V : NodeChartRepresentation m a d u p f)
    (b : S ⟶ U)
    (z : yoneda.obj S ⟶ (m.family (fib[a,⟨op T⟩].obj (fib[d,⟨op T⟩].obj ⟨⟨𝟙 T⟩⟩))).space.left.obj)
    (hz : z ≫ (m.family (fib[a,⟨op T⟩].obj (fib[d,⟨op T⟩].obj ⟨⟨𝟙 T⟩⟩))).space.hom.hom =
      yoneda.map (b ≫ u)) :
    ∃! k : S ⟶ X, k ≫ p = b ∧ yoneda.map k ≫ f = z := by
  obtain ⟨w,θ,hθ⟩ := bigJFixed_test_section m a d (b ≫ u) z hz
  have hc := isTwoCartesianWithCell_iff_points.mp V.cart
  obtain ⟨x,l,r,hl⟩ := hc.2.2 ⟨op S⟩ w ⟨⟨b⟩⟩ θ
  refine ⟨x.down.as, ⟨r.eq, (nodeChartValue m a d u V x l r θ hl).trans hθ⟩, ?_⟩
  rintro k ⟨hk,hz'⟩
  let t := (schemeStackMap u).vcomp d
  let P := π(a,q)
  let y : (schemeStack X).toSchPseudofunctor.obj ⟨op S⟩ := ⟨⟨k⟩⟩
  let β : fib[schemeStackMap p,⟨op S⟩].obj y ⟶ fib[schemeStackMap p,⟨op S⟩].obj x :=
    ⟨hk.trans r.eq.symm⟩
  let i := fib[V.v,⟨op S⟩].obj y
  let j := fib[V.v,⟨op S⟩].obj x
  let c := cellAt V.cell.hom ⟨op S⟩ y ≫ fib[t,⟨op S⟩].map β
  let e := cellAt V.cell.hom ⟨op S⟩ x
  let J := (CoGrothendieck.map (a.vcomp m.b)).map
    ((CoGrothendieck.map d).map (nodeChartArrow ((x.down.as ≫ p) ≫ u)))
  have H : m.point a S i ≫ m.familyMap (fib[a,⟨op S⟩].map c) =
      m.point a S j ≫ m.familyMap (fib[a,⟨op S⟩].map e) := by
    apply InducedCategory.hom_ext
    apply (HodgeAtoms.markedCurveTotalMap_cartesian J).1.hom_ext
    · change ((m.point a S i).hom ≫ _) ≫ _ = ((m.point a S j).hom ≫ _) ≫ _
      refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
      have ht := nodeChartTransport m a d u β (cellAt V.cell.hom ⟨op S⟩ y)
      exact (congrArg ((m.point a S i).hom ≫ ·) ht).trans ((V.value S k).trans
        (hz'.trans ((nodeChartValue m a d u V x l r θ hl).trans hθ).symm) |>.trans
          (V.value S x.down.as).symm)
    · have base (o : pull(a,q).toSchPseudofunctor.obj ⟨op S⟩)
          (δ : fib[P,⟨op S⟩].obj o ⟶ fib[t,⟨op S⟩].obj (fib[schemeStackMap p,⟨op S⟩].obj x)) :
          (m.point a S o ≫ m.familyMap (fib[a,⟨op S⟩].map δ)) ≫
            (m.family (fib[a,⟨op S⟩].obj _)).space.hom = 𝟙 _ := by
        unfold CurveStackModel.familyMap
        rw [Category.assoc, Over.w]
        exact (nodeFamilyPoint m a).1 S o
      exact congrArg InducedCategory.Hom.hom ((base i c).trans (base j e).symm)
  have := D.isGroupoid
  let g := c ≫ inv e
  have eg : g ≫ e = c := by unfold g; rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  have hg : m.point a S i ≫ m.familyMap (fib[a,⟨op S⟩].map g) = m.point a S j := by
    let M : Family n S ⥤ AlgSpace.{0} := {
      obj := fun z => (familyOf z).space.left
      map := fun l => (familyHom l).left
      map_id := fun z => by rw [familyHom_id]; rfl
      map_comp := fun f g => by rw [familyHom_comp, Over.comp_left] }
    apply (cancel_mono ((fib[a,⟨op S⟩] ⋙ fib[m.b,⟨op S⟩] ⋙ M).map e)).mp
    rw [← eg] at H
    apply InducedCategory.hom_ext
    have H' := congrArg InducedCategory.Hom.hom H
    change (m.point a S i).hom ≫ (m.familyMap (fib[a,⟨op S⟩].map (g ≫ e))).hom = _ at H'
    rw [nodeFamilyMapComp, ← Category.assoc] at H'
    exact H'
  obtain ⟨α,hα,-⟩ := nodePointLift m a S i j g hg
  obtain ⟨δ,-,-⟩ := hc.2.1 ⟨op S⟩ y x α β ((congrArg (· ≫ e) hα).trans eg)
  exact δ.eq
end HodgeAtoms.Stack
