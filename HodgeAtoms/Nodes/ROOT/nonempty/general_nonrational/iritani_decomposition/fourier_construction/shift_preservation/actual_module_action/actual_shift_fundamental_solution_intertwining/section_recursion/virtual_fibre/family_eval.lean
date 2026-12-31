module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.vertical_stable_comparison
public import HodgeAtoms.Nodes.def.iritani.torus_gromov_witten.roof_square.square.api
public import HodgeAtoms.Nodes.Concepts.is_stable_map_square_obstruction_arrow
public import HodgeAtoms.Nodes.«def».proper_numerical_curve_pushforward_public.properNumericalCurvePushforward
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.represented_stable_map_homology_classes_finite
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.correlator_evaluation_public.gwVirtualDimension
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.scheme_power
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator_public.evaluationProductMorphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.virtual_fibre.target_change
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.cone_presentation_partition
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.integral_homology_and_kronecker_pairing_public.integralHomologyMap
public import HodgeAtoms.Nodes.«def».chow.stack_rational_pushforward
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers.numerical_inclusion_pushforward
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.virtual_fibre.vertical_inclusion
public import HodgeAtoms.Nodes.«def».chow.refined_gysin
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison.api
import HodgeAtoms.Nodes.def.stack_layer.fiberwise_equiv_of_total_equiv

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.virtual_fibre.family
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.stable_map_virtual_class_target_iso.target_postcomp_eval
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting_private.helpers_0
import HodgeAtoms.Nodes.Concepts.stable_map_postcomposition_action.api.degreeEvaluationOver_left
import HodgeAtoms.Nodes.def.stack_layer.stack_over.hom_public.strongTrans_eq_of_pt
import HodgeAtoms.Nodes.def.stack_layer.users.normal_cone.two_fiber_product_pi1_fully_faithful
import HodgeAtoms.Nodes.def.chow.bivariant_cap.cells
import HodgeAtoms.Nodes.def.stack_layer.strong_trans_lift_of_fully_faithful


public section

open CategoryTheory Limits Opposite Bicategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces AlgebraicTopology.Singular
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.«def».proper_numerical_curve_pushforward (properNumericalCurvePushforward)
open CategoryTheory.Pseudofunctor (CoGrothendieck)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers
open scoped Classical

namespace HodgeAtoms.Stack

attribute [local instance] stableMapObjectProperty_isClosed degreeStableMapProperty_isClosed
  smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

local notation "SC" => Spec (CommRingCat.of ℂ)
local notation "St[" X "]" => StackInGroupoids.toSchPseudofunctor X

theorem degreeEvaluationPointProj (n : ℕ) (Y : SmoothProjectiveComplexVariety)
      (b : IntegralSingularHomology 2 (ComplexPoint Y.over)) (T : Scheme.{0})
      (x : St[(stableMapDMRealization Y n b).X].obj ⟨op T⟩) (i : Fin n) :
      pt (yoneda.obj (schemePower Y.over n).left)
        (((evaluationProductMorphism Y n b).left.app ⟨op T⟩).toFunctor.obj x) ≫
          WidePullback.π (fun _ : Fin n => Y.over.hom) i =
        eqToHom (show x.val.base.left = T from x.property).symm ≫
          x.val.fiber.obj.of.obj.curve.marking i ≫ x.val.fiber.obj.of.obj.map ≫
            pullback.fst Y.structureMap x.val.base.hom := by
    rcases x with ⟨⟨B,q⟩,hB⟩
    change B.left = T at hB
    subst T
    refine (congrArg (fun f => f ≫ WidePullback.π (fun _ : Fin n => Y.over.hom) i)
      (evaluationProductMorphism_onFamily Y n b B.left B.hom q)).trans ?_
    rw [eqToHom_refl, Category.id_comp]
    exact (congrArg Over.Hom.left (schemePowerLift_proj Y.over n
      (fun i => degreeEvaluationOver Y n b (Over.mk B.hom) i q) i)).trans
        (degreeEvaluationOver_left Y n b _ i q)

theorem schemePowerPointExt (Y : Over SC) (n : ℕ) (m : Fin n) (T : Scheme.{0})
    (l r : T ⟶ (schemePower Y n).left)
    (h : ∀ i, l ≫ WidePullback.π (fun _ : Fin n => Y.hom) i =
      r ≫ WidePullback.π (fun _ : Fin n => Y.hom) i) : l = r := by
  change (show T ⟶ widePullback SC (fun _ : Fin n => Y.left) (fun _ => Y.hom) from l) = r
  apply WidePullback.hom_ext
  · exact h
  · rw [← WidePullback.π_arrow (fun _ : Fin n => Y.hom) m, ← Category.assoc,
      ← Category.assoc, h]

theorem transportedMarkedSection {T U U' C C' Y Y' P P' : Scheme.{0}}
    (a : T = U) (b : T = U') (s : U ⟶ C) (s' : U' ⟶ C')
    (f : C ⟶ P) (f' : C' ⟶ P') (p : P ⟶ Y) (p' : P' ⟶ Y') (j : Y' ⟶ Y)
    (d : C ⟶ C') (e : U = U') (hs : s ≫ d = eqToHom e ≫ s')
    (hf : f ≫ p = d ≫ f' ≫ p' ≫ j) :
    eqToHom a ≫ s ≫ f ≫ p = (eqToHom b ≫ s' ≫ f' ≫ p') ≫ j := by
  subst U U'
  rw [hf, ← Category.assoc s, hs]
  simp only [eqToHom_refl, Category.id_comp, Category.assoc]

theorem markedEvaluationSection {X : SchPseudofunctor.{0}} {n : ℕ}
    {B C Y Z : Scheme.{0}} {p : Y ⟶ B} {q : Z ⟶ C}
    {P : (markedMapSlicePseudofunctor p n).ObjectProperty} [P.IsClosedUnderMapObj]
    {Q : (markedMapSlicePseudofunctor q n).ObjectProperty} [Q.IsClosedUnderMapObj]
    {F : X ⟶ sliceExtension P.fullsubcategory} {G : X ⟶ sliceExtension Q.fullsubcategory}
    {j : Z ⟶ Y} (hk : MarkedFamilyComparison P Q F G j)
    (i : Fin n) (T : Scheme.{0}) (x : X.obj ⟨op T⟩) :
    let z := (F.app ⟨op T⟩).toFunctor.obj x
    let w := (G.app ⟨op T⟩).toFunctor.obj x
    eqToHom z.property.symm ≫ z.val.fiber.obj.of.obj.curve.marking i ≫
      z.val.fiber.obj.of.obj.map ≫ pullback.fst p z.val.base.hom =
    (eqToHom w.property.symm ≫ w.val.fiber.obj.of.obj.curve.marking i ≫
      w.val.fiber.obj.of.obj.map ≫ pullback.fst q w.val.base.hom) ≫ j := by
  intro z w
  obtain ⟨e,_,he⟩ := hk.exists_curve
  let t : X.CoGrothendieck := ⟨T,x⟩
  obtain ⟨a,_,hs,hf⟩ := he t
  exact transportedMarkedSection z.property.symm w.property.symm
    (z.val.fiber.obj.of.obj.curve.marking i) (w.val.fiber.obj.of.obj.curve.marking i)
    z.val.fiber.obj.of.obj.map w.val.fiber.obj.of.obj.map
    (pullback.fst p z.val.base.hom) (pullback.fst q w.val.base.hom)
    j (e t).hom a (hs i) hf

theorem markedEvaluationPoint (V V' : SmoothProjectiveComplexVariety)
    (j : V'.over ⟶ V.over) (n : ℕ) (m : Fin n)
    (β : IntegralSingularHomology 2 (ComplexPoint V.over))
    (β' : IntegralSingularHomology 2 (ComplexPoint V'.over))
    (k : StackOver.Hom (stableMapDMRealization V' n β') (stableMapDMRealization V n β))
    (hk : MarkedFamilyComparison (degreeStableMapProperty V n β) (degreeStableMapProperty V' n β')
      k.left (𝟙 _) j.left) (T : Scheme.{0}) (x : St[(stableMapDMRealization V' n β').X].obj ⟨op T⟩) :
    let J : schemePower V'.over n ⟶ schemePower V.over n :=
      schemePowerLift V.over n (fun k => (Over.homMk
        (WidePullback.π (fun _ : Fin n => V'.over.hom) k)
        (WidePullback.π_arrow (fun _ : Fin n => V'.over.hom) k) : schemePower V'.over n ⟶ V'.over) ≫ j)
    pt (yoneda.obj (schemePower V.over n).left)
      (((evaluationProductMorphism V n β).left.app ⟨op T⟩).toFunctor.obj ((k.left.app ⟨op T⟩).toFunctor.obj x)) =
    pt (yoneda.obj (schemePower V'.over n).left)
      (((evaluationProductMorphism V' n β').left.app ⟨op T⟩).toFunctor.obj x) ≫ J.left := by
  intro J
  let y := (k.left.app ⟨op T⟩).toFunctor.obj x
  let l := pt (yoneda.obj (schemePower V.over n).left)
    (((evaluationProductMorphism V n β).left.app ⟨op T⟩).toFunctor.obj y)
  let r := pt (yoneda.obj (schemePower V'.over n).left)
    (((evaluationProductMorphism V' n β').left.app ⟨op T⟩).toFunctor.obj x)
  have h (i : Fin n) : l ≫ WidePullback.π (fun _ : Fin n => V.over.hom) i =
      (r ≫ J.left) ≫ WidePullback.π (fun _ : Fin n => V.over.hom) i := by
    have hj : J.left ≫ WidePullback.π (fun _ : Fin n => V.over.hom) i =
        WidePullback.π (fun _ : Fin n => V'.over.hom) i ≫ j.left :=
      congrArg Over.Hom.left (schemePowerLift_proj V.over n (fun k => (Over.homMk
        (WidePullback.π (fun _ : Fin n => V'.over.hom) k)
        (WidePullback.π_arrow (fun _ : Fin n => V'.over.hom) k) : schemePower V'.over n ⟶ V'.over) ≫ j) i)
    rw [Category.assoc, hj, ← Category.assoc]
    unfold l r
    rw [degreeEvaluationPointProj n V β T y i, degreeEvaluationPointProj n V' β' T x i]
    exact markedEvaluationSection hk i T x
  exact schemePowerPointExt V.over n m T l (r ≫ J.left) h

/-- A natural identification of universal marked curves intertwining target maps also intertwines the evaluation products. -/
@[blueprint "HodgeAtoms.Stack.markedFamilyEvaluationProduct"]
theorem markedFamilyEvaluationProduct (V V' : SmoothProjectiveComplexVariety)
    (j : V'.over ⟶ V.over) (n : ℕ) (m : Fin n)
    (β : IntegralSingularHomology 2 (ComplexPoint V.over))
    (β' : IntegralSingularHomology 2 (ComplexPoint V'.over))
    (k : StackOver.Hom (stableMapDMRealization V' n β') (stableMapDMRealization V n β))
    (hk : MarkedFamilyComparison (degreeStableMapProperty V n β) (degreeStableMapProperty V' n β')
      k.left (𝟙 _) j.left) :
    let J : schemePower V'.over n ⟶ schemePower V.over n :=
      schemePowerLift V.over n (fun k => (Over.homMk
        (WidePullback.π (fun _ : Fin n => V'.over.hom) k)
        (WidePullback.π_arrow (fun _ : Fin n => V'.over.hom) k) : schemePower V'.over n ⟶ V'.over) ≫ j)
    Nonempty (((show St[(stableMapDMRealization V' n β').X] ⟶ St[(stableMapDMRealization V n β).X] from k.left) ≫
      (show St[(stableMapDMRealization V n β).X] ⟶ St[schemeStack (schemePower V.over n).left] from
        (evaluationProductMorphism V n β).left)) ≅
      ((show St[(stableMapDMRealization V' n β').X] ⟶ St[schemeStack (schemePower V'.over n).left] from
        (evaluationProductMorphism V' n β').left) ≫
        (show St[schemeStack (schemePower V'.over n).left] ⟶ St[schemeStack (schemePower V.over n).left]
          from schemeStackMap J.left))) := by
  intro J
  refine ⟨eqToIso ?_⟩
  apply strongTrans_eq_of_pt (P := yoneda.obj (schemePower V.over n).left)
  intro T x
  change pt (yoneda.obj (schemePower V.over n).left)
    (((evaluationProductMorphism V n β).left.app ⟨op T⟩).toFunctor.obj ((k.left.app ⟨op T⟩).toFunctor.obj x)) = pt (yoneda.obj (schemePower V.over n).left) (((schemeStackMap J.left).app ⟨op T⟩).toFunctor.obj
    (((evaluationProductMorphism V' n β').left.app ⟨op T⟩).toFunctor.obj x))
  rw [pt_schemeStackMap_apply]
  exact markedEvaluationPoint V V' j n m β β' k hk T x
end HodgeAtoms.Stack
