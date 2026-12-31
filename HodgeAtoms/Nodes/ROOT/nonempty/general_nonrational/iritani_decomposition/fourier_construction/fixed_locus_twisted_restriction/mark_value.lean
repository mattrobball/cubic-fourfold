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
/-- **The value at a marked section.** A section of the universal curve over the stable
maps which is the `i`-th mark of each curve has, as its value under the universal map, the
`i`-th evaluation map. -/
theorem bigJFixed_mark_value {Y : SmoothProjectiveComplexVariety} {n : ℕ} {β : H₂(Y)}
    {T : PrestableTheory Y n β} (μ : T.CurveModel) (i : Fin n)
    (σ : StackInGroupoids.Hom M(Y,n,β).X (twoFibreProductStack T.p T.q))
    (c : Cell(M(Y,n,β).X,M(Y,n,β).X;
      Pseudofunctor.StrongTrans.id M(Y,n,β).X.toSchPseudofunctor,
      σ.vcomp (pulledCurves T.p T.q)))
    (hm : ∀ (S : Scheme.{0}) (w : M(Y,n,β).X.toSchPseudofunctor.obj ⟨op S⟩),
      μ.point T.p S (fib[σ,⟨op S⟩].obj w) ≫
        μ.familyMap (fib[T.p,⟨op S⟩].map ((c.inv.as.app ⟨op S⟩).toNatTrans.app w)) =
      (μ.family (fib[T.p,⟨op S⟩].obj w)).marking i) :
    Nonempty (Cell(M(Y,n,β).X,schemeStack Y.scheme;
      (evaluationProductMorphism Y n β).left.vcomp
        (schemeStackMap (WidePullback.π (fun _ : Fin n => Y.over.hom) i)),
      σ.vcomp T.theory.F)) := by
  let M₀ := M(Y,n,β).X
  let ev : StackInGroupoids.Hom M₀ (schemeStack Y.scheme) :=
    (evaluationProductMorphism Y n β).left.vcomp
      (schemeStackMap (WidePullback.π (fun _ : Fin n => Y.over.hom) i))
  let r := c.symm
  have he (S : Scheme.{0}) (w : M(Y,n,β).X.toSchPseudofunctor.obj ⟨op S⟩) :
      (fib[ev,⟨op S⟩].obj w).down.as =
        (stableMapCurveMark i (CoGrothendieck.mk S w)).1 ≫ target(Y,n,β,CoGrothendieck.mk S w) := by
    let := degreeStableMapProperty_isClosed Y n β
    obtain ⟨g, η, hη⟩ := exists_inclFibre_obj_eq
      (F := (degreeStableMapProperty Y n β).fullsubcategory) w
    change (fib[schemeStackMap (WidePullback.π (fun _ : Fin n => Y.over.hom) i), ⟨op S⟩].obj
        (fib[(evaluationProductMorphism Y n β).left, ⟨op S⟩].obj
          w)).down.as = _
    erw [schemeStackMap_point_down_as, ← hη]
    change pt (yoneda.obj (schemePower Y.over n).left)
        (((evaluationProductMorphism Y n β).left.app ⟨op S⟩).toFunctor.obj
          ((inclFibre S g).obj η)) ≫
        WidePullback.π (fun _ : Fin n => Y.over.hom) i = _
    rw [evaluationProductMorphism_onFamily Y n β S g η,
      show (schemePowerLift Y.over n
          (fun j => degreeEvaluationOver Y n β (Over.mk g) j η)).left ≫
          WidePullback.π (fun _ : Fin n => Y.over.hom) i =
        (degreeEvaluationOver Y n β (Over.mk g) i η).left from
        congrArg Over.Hom.left (schemePowerLift_proj Y.over n _ i),
      degreeEvaluationOver_eq_markedMapMark Y n β (Over.mk g) i η]
    erw [markedMapMark_left]
    rfl
  have pointwise (S : Scheme.{0}) (w : M(Y,n,β).X.toSchPseudofunctor.obj ⟨op S⟩) :
      (fib[ev,⟨op S⟩].obj w).down.as =
      (fib[σ.vcomp T.theory.F,⟨op S⟩].obj w).down.as := by
    let V := LocallyDiscrete.mk (op S)
    let u := fib[σ,V].obj w
    let z := fib[pulledCurves T.p T.q,V].obj u
    let a : z ⟶ w := (r.hom.as.app V).toNatTrans.app w
    let b : w ⟶ z := (r.inv.as.app V).toNatTrans.app w
    have hab : a ≫ b = 𝟙 _ := congrArg (fun l => (l.as.app V).toNatTrans.app w) r.hom_inv_id
    have hp : (μ.point T.p S u).hom = ((μ.family (fib[T.p,V].obj z)).marking i).hom := by
      have ha := congrArg InducedCategory.Hom.hom (hm S w)
      let f := fib[μ.b,V].map (fib[T.p,V].map a)
      let g := fib[μ.b,V].map (fib[T.p,V].map b)
      have hi : (familyHom f).left.hom ≫ (familyHom g).left.hom = 𝟙 _ := by
        erw [← show (familyHom (f ≫ g)).left.hom = (familyHom f).left.hom ≫ (familyHom g).left.hom from
          congrArg (fun x => x.left.hom) (familyHom_comp f g)]
        dsimp only [f,g]
        rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp, hab,
          CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, familyHom_id]
        rfl
      change (μ.point T.p S u).hom ≫ (familyHom f).left.hom = _ at ha
      refine Eq.trans ?_ (familyHom_marking_hom g i)
      erw [← ha, Category.assoc, hi, Category.comp_id]
    have hz : (fib[ev,V].obj z).down.as = (fib[ev,V].obj w).down.as :=
      Discrete.eq_of_hom (show (fib[ev,V].obj z).down ⟶ (fib[ev,V].obj w).down from fib[ev,V].map a)
    refine hz.symm.trans ((he S z).trans ?_)
    apply yoneda.map_injective
    let Z : CoGrothendieck M(Y,n,β).X.toSchPseudofunctor := ⟨S,z⟩
    refine Eq.trans ?_ (μ.value S u).symm
    change yoneda.map ((stableMapCurveMark i Z).1 ≫ target(Y,n,β,Z)) =
      (μ.point T.p S u).hom ≫ (μ.total Z).hom ≫ yoneda.map target(Y,n,β,Z)
    rw [yoneda.map_comp, ← Category.assoc]
    exact congrArg (fun k => k ≫ yoneda.map target(Y,n,β,Z))
      ((μ.total_mark Z i).symm.trans (congrArg (fun k => k ≫ (μ.total Z).hom) hp.symm))
  change Nonempty (Cell(M(Y,n,β).X,schemeStack Y.scheme; ev,σ.vcomp T.theory.F))
  exact ⟨Pseudofunctor.StrongTrans.isoMk
    (fun a => Cat.Hom.isoMk (D := (schemeStack Y.scheme).toSchPseudofunctor.obj a) (F := fib[ev,a]) (G := fib[σ.vcomp T.theory.F,a]) (NatIso.ofComponents
      (fun u => HodgeAtoms.Stack.schemeStack_iso_mk (pointwise a.as.unop u))
      (fun φ => Discrete.hom_eq)))
    (by intro a b f; ext k; exact Discrete.hom_eq)⟩
end HodgeAtoms.Stack
