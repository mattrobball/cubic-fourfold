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
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.node_carries
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.glued_cell
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator_public.evaluationProductMorphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_model.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_local
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_total_map_helpers
import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.faces_support
import HodgeAtoms.Nodes.Concepts.stable_map_postcomposition_action_public.degreeEvaluationOver
import HodgeAtoms.Nodes.Concepts.stable_map_labelled_evaluation_mark
import HodgeAtoms.Nodes.Concepts.stable_map_labelled_evaluation_mark.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting_private.helpers_0
import HodgeAtoms.Nodes.Concepts.stable_map_quotient_marked_line_public.class_zero_trivial
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.stable_map_virtual_class_target_iso.target_postcomp_eval
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_pointed_action_pullback_public.pullbackStackOver

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.maps_restrict_aux
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products.lift.api
import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_stack.total_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_vertical
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square.geometry.hom_compatibility.test_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.vector_quotient_stack_algebraic.slice_action_map_inclusion

public section
open CategoryTheory Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open CategoryTheory.Pseudofunctor (CoGrothendieck)
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
open Stack
open MarkedCurveSections
set_option backward.isDefEq.respectTransparency false

set_option quotPrecheck false
local notation "fib[" f "," T "]" => Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app f T)
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g
local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))
local notation "M(" Y "," n "," β ")" => stableMapDMRealization Y n β
local notation "at(" f "," z ")" => (CoGrothendieck.map f).obj z
/-- The map to `Y` of the stable map `z`. -/
local notation "target(" Y "," n "," β "," z ")" =>
  (CoGrothendieck.fiber ((stableMapFamily Y n β).obj z)).of.obj.map ≫
    pullback.fst (SmoothProjectiveComplexVariety.structureMap Y) ((stableMapFamily Y n β).obj z).base.hom

theorem seidelChartTarget {Y : SmoothProjectiveComplexVariety} {n : ℕ} {β : H₂(Y)}
    {T : PrestableTheory Y n β} (μ : T.CurveModel)
    {U X : Scheme.{0}} (d : StackInGroupoids.Hom (schemeStack U) M(Y,n,β).X)
    (p : X ⟶ U)
    (e : X ⟶ (stableMapCurve Y n β).obj (CoGrothendieck.mk U (fib[d,⟨op U⟩].obj ⟨⟨𝟙 U⟩⟩)))
    (V : NodeChartRepresentation μ.toCurveStackModel T.p d (𝟙 U) p
      (yoneda.map e ≫ (μ.total (CoGrothendieck.mk U (fib[d,⟨op U⟩].obj ⟨⟨𝟙 U⟩⟩))).inv)) :
    Nonempty (Cell(schemeStack X,schemeStack Y.scheme;
      schemeStackMap (e ≫ target(Y,n,β,CoGrothendieck.mk U (fib[d,⟨op U⟩].obj ⟨⟨𝟙 U⟩⟩))),
      V.v.vcomp T.theory.F)) := by
  let z : CoGrothendieck M(Y,n,β).X.toSchPseudofunctor :=
    ⟨U,fib[d,⟨op U⟩].obj ⟨⟨𝟙 U⟩⟩⟩
  let c := e ≫ target(Y,n,β,z)
  let v := V.v.vcomp T.theory.F
  have pointwise (S : Scheme.{0}) (w : (schemeStack X).toSchPseudofunctor.obj ⟨op S⟩) :
      (fib[schemeStackMap c,⟨op S⟩].obj w).down.as = (fib[v,⟨op S⟩].obj w).down.as := by
    obtain ⟨⟨k⟩⟩ := w
    let t := LocallyDiscrete.mk (op S)
    let u := fib[V.v,t].obj ⟨⟨k⟩⟩
    let x : CoGrothendieck M(Y,n,β).X.toSchPseudofunctor :=
      ⟨S,fib[pulledCurves T.p T.q,t].obj u⟩
    let a := (V.cell.hom.as.app t).toNatTrans.app ⟨⟨k⟩⟩
    let b := (CoGrothendieck.map d).map (nodeChartArrow ((k ≫ p) ≫ 𝟙 U))
    let l : x ⟶ z := (CoGrothendieck.ι M(Y,n,β).X.toSchPseudofunctor S).map a ≫ b
    have he : (μ.point T.p S u).hom ≫
        markedCurveTotalMap ((CoGrothendieck.map (T.p.vcomp μ.b)).map l) =
        yoneda.map k ≫ yoneda.map e ≫ (μ.total z).inv := by
      dsimp only [l]
      rw [CategoryTheory.Functor.map_comp, markedCurveTotalMap_comp,
        Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.map_ι, markedCurveTotalMap_ι]
      exact V.value S k
    have ht : (stableMapCurve Y n β).map l ≫ target(Y,n,β,z) = target(Y,n,β,x) :=
      (markedMapCurveMap_cartesian ((stableMapFamily Y n β).map l)).2.2
    rw [schemeStackMap_point_down_as]
    apply yoneda.map_injective
    refine Eq.trans ?_ (μ.value S u).symm
    change yoneda.map (k ≫ e ≫ target(Y,n,β,z)) =
      (μ.point T.p S u).hom ≫ (μ.total x).hom ≫ yoneda.map target(Y,n,β,x)
    rw [← ht, yoneda.map_comp, yoneda.map_comp, yoneda.map_comp ((stableMapCurve Y n β).map l), ← Category.assoc (μ.total x).hom,
      ← μ.total_map, ← Category.assoc (μ.point T.p S u).hom, ← Category.assoc (μ.point T.p S u).hom, he]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
  exact ⟨Pseudofunctor.StrongTrans.isoMk
    (fun a => Cat.Hom.isoMk (D := (schemeStack Y.scheme).toSchPseudofunctor.obj a)
      (F := fib[schemeStackMap c,a]) (G := fib[v,a]) (NatIso.ofComponents
      (fun u => HodgeAtoms.Stack.schemeStack_iso_mk (pointwise a.as.unop u))
      (fun φ => Discrete.hom_eq)))
    (by intro a b f; ext k; exact Discrete.hom_eq)⟩
end HodgeAtoms
