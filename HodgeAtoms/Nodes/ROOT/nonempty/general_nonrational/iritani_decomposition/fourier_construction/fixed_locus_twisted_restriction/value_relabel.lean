module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.marked_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.node_family_section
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
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.stable_curve
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.value_point
public section
open CategoryTheory Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open CategoryTheory.Pseudofunctor (CoGrothendieck)
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
open MarkedCurveSections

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
local notation "value(" Y "," n "," β "," i ")" => Pseudofunctor.StrongTrans.vcomp
  (Over.Hom.left (evaluationProductMorphism Y n β))
  (schemeStackMap (WidePullback.π (fun _ : Fin n => (SmoothProjectiveComplexVariety.over Y).hom) i))
local notation "ev(" W "," m "," β "," i "," l ")" =>
  Pseudofunctor.StrongTrans.vcomp value(W,m,β,l) (schemeStackMap (Over.Hom.left i))

/-- **Evaluations of a relabelled curve.** If the curves of two families of stable maps are
identified compatibly with the maps to the targets and with the marked sections up to a
relabelling, then the evaluation of the first family at a marking is isomorphic to the evaluation
of the second family at the relabelled marking followed by the map of targets. -/
theorem bigJFixed_value_relabel {Q : StackOver (Spec (.of ℂ))}
    {Y F : SmoothProjectiveComplexVariety} {k m : ℕ} {δ : H₂(Y)} {β : H₂(F)}
    (i : F.over ⟶ Y.over) (g : StackOver.Hom Q M(Y,k,δ)) (x : StackOver.Hom Q M(F,m,β))
    (ρ : Fin k ≃ Fin m)
    (u : CoGrothendieck.map g.left ⋙ stableMapCurve Y k δ ≅
      CoGrothendieck.map x.left ⋙ stableMapCurve F m β)
    (ht : ∀ z, u.hom.app z ≫
        ((stableMapFamily F m β).obj ((CoGrothendieck.map x.left).obj z)).fiber.of.obj.map ≫
        pullback.fst _ _ ≫ i.left =
        ((stableMapFamily Y k δ).obj ((CoGrothendieck.map g.left).obj z)).fiber.of.obj.map ≫
          pullback.fst _ _)
    (hm : ∀ z l, (stableMapCurveMark l ((CoGrothendieck.map g.left).obj z)).1 ≫ u.hom.app z =
        (stableMapCurveMark (ρ l) ((CoGrothendieck.map x.left).obj z)).1)
    (l : Fin k) :
    Nonempty (Cell(Q.X,schemeStack Y.scheme;g.left.vcomp ev(Y,k,δ,𝟙 Y.over,l),
      x.left.vcomp ev(F,m,β,i,ρ l))) := by
  have pointwise (S : Scheme.{0}) (q : Q.X.toSchPseudofunctor.obj ⟨op S⟩) :
      (fib[g.left.vcomp ev(Y,k,δ,𝟙 Y.over,l),⟨op S⟩].obj q).down.as =
      (fib[x.left.vcomp ev(F,m,β,i,ρ l),⟨op S⟩].obj q).down.as := by
    have h1 := hm (CoGrothendieck.mk S q) l
    have h2 := ht (CoGrothendieck.mk S q)
    have e1 : (fib[g.left.vcomp ev(Y,k,δ,𝟙 Y.over,l),⟨op S⟩].obj q).down.as =
        (fib[value(Y,k,δ,l),⟨op S⟩].obj (fib[g.left,⟨op S⟩].obj q)).down.as ≫ Over.Hom.left (𝟙 Y.over) :=
      schemeStackMap_point_down_as _ _ _
    have e2 : (fib[x.left.vcomp ev(F,m,β,i,ρ l),⟨op S⟩].obj q).down.as =
        (fib[value(F,m,β,ρ l),⟨op S⟩].obj (fib[x.left,⟨op S⟩].obj q)).down.as ≫ i.left :=
      schemeStackMap_point_down_as _ _ _
    refine e1.trans (Eq.trans ?_ e2.symm)
    refine (eq_whisker (bigJFixed_value_point l S _) _).trans
      (Eq.trans ?_ (eq_whisker (bigJFixed_value_point (ρ l) S _) _).symm)
    refine (Category.comp_id _).trans ?_
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    refine Eq.trans ?_ (whisker_eq _ (Category.assoc _ _ _).symm)
    exact (whisker_eq _ h2.symm).trans ((Category.assoc _ _ _).symm.trans (eq_whisker h1 _))
  exact ⟨Pseudofunctor.StrongTrans.isoMk
    (fun a => Cat.Hom.isoMk (D := (schemeStack Y.scheme).toSchPseudofunctor.obj a)
      (F := fib[g.left.vcomp ev(Y,k,δ,𝟙 Y.over,l),a]) (G := fib[x.left.vcomp ev(F,m,β,i,ρ l),a])
      (NatIso.ofComponents
        (fun u => HodgeAtoms.Stack.schemeStack_iso_mk (pointwise a.as.unop u))
        (fun φ => Discrete.hom_eq)))
    (by intro a b f; ext k; exact Discrete.hom_eq)⟩

end HodgeAtoms.Stack
