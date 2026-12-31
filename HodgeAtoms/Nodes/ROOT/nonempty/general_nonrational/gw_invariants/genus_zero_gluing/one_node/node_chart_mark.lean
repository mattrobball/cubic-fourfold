module
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.node_chart_value
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.node_chart_lift_identity
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_local
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.node_chart_arrow
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.matching_open
import HodgeAtoms.Nodes.def.stack_layer.marked_curve_stack.total_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.node_chart_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.node_family_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_total_map
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.base_change.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square.geometry.hom_compatibility.test_map
import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.bundle_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_refinement_base_change.isTwoCartesianWithCell_identity
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.quotient_chart.etale_chart
import HodgeAtoms.Nodes.def.stack_layer.proper_dm_stack_betti_cycle_class.image_reference.points_map
import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.faces_support
import StacksFrontier.AlgebraicGeometry.Spaces.Groupoids.QuotientStackSquares.FunctorialityComparisonFullness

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

theorem nodeChartMark {n : ℕ} {B C D : StackInGroupoids.{0}}
    {q : StackInGroupoids.Hom C B} {s : StackInGroupoids.Hom B (schemeStack (Spec (.of ℂ)))}
    (m : CurveStackModel n q s) (a : StackInGroupoids.Hom D B)
    {T U X : Scheme.{0}} (d : StackInGroupoids.Hom (schemeStack T) D)
    (u : U ⟶ T) (p : X ⟶ U)
    (f : yoneda.obj X ⟶ (m.family (fib[a,⟨op T⟩].obj (fib[d,⟨op T⟩].obj ⟨⟨𝟙 T⟩⟩))).space.left.obj)
    (V : NodeChartRepresentation m a d u p f) (i : Fin n) (j : U ⟶ X)
    (σ : StackInGroupoids.Hom D pull(a,q))
    (c : Cell(D,D; Pseudofunctor.StrongTrans.id D.toSchPseudofunctor, σ.vcomp π(a,q)))
    (hm : ∀ (S : Scheme.{0}) (w : D.toSchPseudofunctor.obj ⟨op S⟩),
      m.point a S (fib[σ,⟨op S⟩].obj w) ≫
        m.familyMap (fib[a,⟨op S⟩].map ((c.inv.as.app ⟨op S⟩).toNatTrans.app w)) =
      (m.family (fib[a,⟨op S⟩].obj w)).marking i)
    (hpb : IsPullback f (yoneda.map p)
      (m.family (fib[a,⟨op T⟩].obj (fib[d,⟨op T⟩].obj ⟨⟨𝟙 T⟩⟩))).space.hom.hom (yoneda.map u))
    (hj : j ≫ p = 𝟙 U)
    (he : yoneda.map j ≫ f = yoneda.map u ≫
      ((m.family (fib[a,⟨op T⟩].obj (fib[d,⟨op T⟩].obj ⟨⟨𝟙 T⟩⟩))).marking i).hom) :
    IsTwoCartesian ((schemeStackMap u).vcomp d) (schemeStackMap j) σ V.v := by
  obtain ⟨j0,α,β,hcart,hcell⟩ := nodeChartLiftIdentity V.cart σ c
  have hj0 : j0 ≫ p = 𝟙 U := by
    have h := (cellAt β.hom ⟨op U⟩ ⟨⟨𝟙 U⟩⟩).eq
    change (((schemeStackMap p).app ⟨op U⟩).toFunctor.obj
      (((schemeStackMap j0).app ⟨op U⟩).toFunctor.obj ⟨⟨𝟙 U⟩⟩)).down.as = 𝟙 U at h
    rw [schemeStackMap_point_down_as, schemeStackMap_point_down_as] at h
    simpa using h
  let w := fib[(schemeStackMap u).vcomp d,⟨op U⟩].obj ⟨⟨𝟙 U⟩⟩
  have hk := nodeChartValue m a d u V
    (fib[schemeStackMap j0,⟨op U⟩].obj ⟨⟨𝟙 U⟩⟩)
    (w := fib[σ,⟨op U⟩].obj w) (y := ⟨⟨𝟙 U⟩⟩)
    (cellAt α.hom ⟨op U⟩ ⟨⟨𝟙 U⟩⟩) (cellAt β.hom ⟨op U⟩ ⟨⟨𝟙 U⟩⟩)
    (cellAt c.inv ⟨op U⟩ w) (hcell ⟨op U⟩ ⟨⟨𝟙 U⟩⟩)
  rw [schemeStackMap_point_down_as, Category.id_comp, ← Category.assoc] at hk
  have hp := congrArg InducedCategory.Hom.hom (hm U w)
  change (m.point a U (fib[σ,⟨op U⟩].obj w)).hom ≫
    (m.familyMap (fib[a,⟨op U⟩].map (cellAt c.inv ⟨op U⟩ w))).hom = _ at hp
  rw [hp] at hk
  let e := (CoGrothendieck.map (a.vcomp m.b)).map
    ((CoGrothendieck.map d).map (nodeChartArrow ((𝟙 U) ≫ u)))
  have hb : e.base = u :=
    (Category.comp_id (nodeChartArrow ((𝟙 U) ≫ u)).base).symm.trans
      ((nodeChartArrow ((𝟙 U) ≫ u)).fiber.eq.symm.trans (Category.id_comp u))
  have hchain := hk.trans ((markedCurveTotalMap_cartesian e).2 i)
  rw [hb] at hchain
  have hjj : j0 = j := yoneda.map_injective (hpb.hom_ext (by rw [hchain, he]; rfl)
    (by rw [← yoneda.map_comp, ← yoneda.map_comp, hj0, hj]))
  subst j0
  exact hcart

end HodgeAtoms.Stack
