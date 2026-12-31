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

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.family_invariance.disconnected_fiber_gw_invariants.stable_map_component_factorization.markedMapTargetHom
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.family_invariance.disconnected_fiber_gw_invariants.stable_map_component_factorization.markedMapTargetHom_degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.integral_homology_and_kronecker_pairing_public.integralHomologyMap.api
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

/-- Postcomposition by a closed immersion gives a fully faithful functor on the total categories of fixed-degree maps. It preserves parameter schemes and marked curves. -/
@[blueprint "HodgeAtoms.Stack.stableMapClosedTargetTotal"]
theorem stableMapClosedTargetTotal (V V' : SmoothProjectiveComplexVariety)
    (j : V'.over ⟶ V.over) [AlgebraicGeometry.IsClosedImmersion j.left] (n : ℕ)
    (β : IntegralSingularHomology 2 (ComplexPoint V.over))
    (β' : IntegralSingularHomology 2 (ComplexPoint V'.over))
    (hβ' : IntegralKronecker.integralHomologyMap 2 (complexAnalytification.map j) β' = β) :
    let P := degreeStableMapProperty V' n β'
    let Q := degreeStableMapProperty V n β
    ∃ F : P.fullsubcategory.CoGrothendieck ⥤ Q.fullsubcategory.CoGrothendieck,
      F.Full ∧ F.Faithful ∧
      ∃ hb : ∀ x, (F.obj x).base = x.base,
      (∀ {x y} (f : x ⟶ y), (F.map f).base ≫ eqToHom (hb y) =
        eqToHom (hb x) ≫ f.base) ∧
      ∃ e : ∀ x, (F.obj x).fiber.obj.of.obj.curve.total ≅ x.fiber.obj.of.obj.curve.total,
      (∀ {x y} (f : x ⟶ y), markedMapTotalCurveMap Q (F.map f) ≫ (e y).hom =
        (e x).hom ≫ markedMapTotalCurveMap P f) ∧
      ∀ x, (e x).hom ≫ x.fiber.obj.of.obj.curve.toBase =
          (F.obj x).fiber.obj.of.obj.curve.toBase ≫ (eqToHom (hb x)).left ∧
        (∀ a, (F.obj x).fiber.obj.of.obj.curve.marking a ≫ (e x).hom =
          (eqToHom (hb x)).left ≫ x.fiber.obj.of.obj.curve.marking a) ∧
        (F.obj x).fiber.obj.of.obj.map ≫ pullback.fst V.structureMap (F.obj x).base.hom =
          (e x).hom ≫ x.fiber.obj.of.obj.map ≫ pullback.fst V'.structureMap x.base.hom ≫ j.left := by
  intro P Q
  obtain ⟨postcomp, hcomp, -⟩ := markedMapTargetHom V.structureMap V' j n
  have hb_deg : (((AlgebraicTopology.singularHomologyFunctor AddCommGrpCat.{0} 2).obj
      (AddCommGrpCat.of ℤ)).map (TopCat.ofHom (Point.continuousMap j))).hom β' = β := by
    rw [← IntegralKronecker.integralHomologyMap_apply]
    exact hβ'
  let incT (x : P.fullsubcategory.CoGrothendieck) :
      pullback V'.structureMap x.base.hom ⟶ pullback V.structureMap x.base.hom :=
    pullback.map V'.structureMap x.base.hom V.structureMap x.base.hom j.left (𝟙 _)
      (𝟙 (Spec (.of ℂ)))
      (by rw [Category.comp_id]; exact j.w.symm)
      (by rw [Category.comp_id, Category.id_comp])
  have hinc_snd (x : P.fullsubcategory.CoGrothendieck) :
      incT x ≫ pullback.snd V.structureMap x.base.hom =
        pullback.snd V'.structureMap x.base.hom := by
    dsimp only [incT]
    rw [pullback.map, pullback.lift_snd, Category.comp_id]
  have hinc_fst (x : P.fullsubcategory.CoGrothendieck) :
      incT x ≫ pullback.fst V.structureMap x.base.hom =
        pullback.fst V'.structureMap x.base.hom ≫ j.left := by
    dsimp only [incT]
    rw [pullback.map, pullback.lift_fst]
  have hobjT (x : P.fullsubcategory.CoGrothendieck) :
      (((postcomp.app _).toFunctor.obj x.fiber.obj).of.obj =
        x.fiber.obj.of.obj.postcomp (incT x) (hinc_snd x)) :=
    congrArg (fun F => F.obj x.fiber.obj) (hcomp _)
  have heq (x : P.fullsubcategory.CoGrothendieck) :
      (postcomp.app _).toFunctor.obj x.fiber.obj =
        ⟨⟨x.fiber.obj.of.obj.postcomp (incT x) (hinc_snd x), x.fiber.obj.of.property⟩⟩ := by
    cases h : (postcomp.app _).toFunctor.obj x.fiber.obj with
    | mk y =>
      cases y with
      | mk F hF =>
        have hF' : F = x.fiber.obj.of.obj.postcomp (incT x) (hinc_snd x) := by
          simpa [h] using hobjT x
        subst hF'
        rfl
  let X (x : P.fullsubcategory.CoGrothendieck) : Q.fullsubcategory.CoGrothendieck :=
    ⟨x.base, ⟨⟨⟨x.fiber.obj.of.obj.postcomp (incT x) (hinc_snd x),
      x.fiber.obj.of.property⟩⟩, by
      have hQ := markedMapTargetHom_degree_closed V.structureMap V' j n β' β hb_deg
        postcomp hcomp x.fiber.property
      rw [← heq x]
      exact hQ⟩⟩
  have hx (x : P.fullsubcategory.CoGrothendieck) :
      (X x).fiber.obj.of.obj.map ≫ pullback.fst V.structureMap (X x).base.hom =
        x.fiber.obj.of.obj.map ≫ pullback.fst V'.structureMap x.base.hom ≫ j.left := by
    change (x.fiber.obj.of.obj.map ≫ incT x) ≫ pullback.fst V.structureMap x.base.hom = _
    rw [Category.assoc, hinc_fst x]
  have lift (x y : P.fullsubcategory.CoGrothendieck) (f : x ⟶ y) :
      ∃ g : X x ⟶ X y, g.base = f.base ∧
        markedMapTotalCurveMap Q g = markedMapTotalCurveMap P f := by
    have h := (exists_markedMapTotalCurveMap_iff P f.base (markedMapTotalCurveMap P f)).mp
      ⟨f, rfl, rfl⟩
    apply (exists_markedMapTotalCurveMap_iff Q _ _).mpr
    refine ⟨h.1, h.2.1, ?_⟩
    rw [hx, hx]
    simpa only [Category.assoc] using congrArg (· ≫ j.left) h.2.2
  choose map hb hu using @lift
  let F : P.fullsubcategory.CoGrothendieck ⥤ Q.fullsubcategory.CoGrothendieck :=
    { obj := X
      map := fun f => map _ _ f
      map_id := by
        intro x
        apply markedMapTotalCurveMap_ext Q
        · rw [hb]
          rfl
        · rw [hu, markedMapTotalCurveMap_id, markedMapTotalCurveMap_id]
          rfl
      map_comp := by
        intro x y z f g
        apply markedMapTotalCurveMap_ext Q
        · change _ = ((map _ _ f).base ≫ (map _ _ g).base).left
          rw [hb, hb, hb]
          rfl
        · rw [hu, markedMapTotalCurveMap_comp, markedMapTotalCurveMap_comp, hu, hu] }
  have faithful : F.Faithful := by
    constructor
    intro x y f g h
    change map _ _ f = map _ _ g at h
    apply markedMapTotalCurveMap_ext P
    · have t := congrArg Pseudofunctor.CoGrothendieck.Hom.base h
      rw [hb, hb] at t
      exact congrArg (fun a => Over.Hom.left a) t
    · exact (hu _ _ f).symm.trans ((congrArg (markedMapTotalCurveMap Q) h).trans (hu _ _ g))
  have full : F.Full := by
    constructor
    intro x y g
    change X x ⟶ X y at g
    let u := markedMapTotalCurveMap Q g
    have h := (exists_markedMapTotalCurveMap_iff Q g.base u).mp ⟨g, rfl, rfl⟩
    have ht := h.2.2
    rw [hx, hx] at ht
    have ht' : u ≫ y.fiber.obj.of.obj.map ≫ pullback.fst V'.structureMap y.base.hom =
        x.fiber.obj.of.obj.map ≫ pullback.fst V'.structureMap x.base.hom := by
      apply (cancel_mono j.left).mp
      simpa only [Category.assoc] using ht
    obtain ⟨f, hf, he⟩ := (exists_markedMapTotalCurveMap_iff P g.base u).mpr
      ⟨h.1, h.2.1, ht'⟩
    refine ⟨f, markedMapTotalCurveMap_ext Q _ _ ?_ ?_⟩
    · change (map _ _ f).base.left = _
      rw [hb, hf]
    · exact (hu _ _ f).trans he

  refine ⟨F, full, faithful, fun x => rfl, ?_, fun x => Iso.refl _, ?_, ?_⟩
  · intro x y f
    rw [eqToHom_refl, eqToHom_refl, Category.comp_id, Category.id_comp]
    exact hb x y f
  · intro x y f
    rw [Iso.refl_hom, Iso.refl_hom, Category.comp_id, Category.id_comp]
    exact hu x y f
  · intro x
    refine ⟨?_, fun a => ?_, ?_⟩
    · rw [Iso.refl_hom, Category.id_comp, eqToHom_refl, Over.id_left, Category.comp_id]
      rfl
    · rw [Iso.refl_hom, Category.comp_id, eqToHom_refl, Over.id_left, Category.id_comp]
      rfl
    · rw [Iso.refl_hom, Category.id_comp]
      exact hx x

end HodgeAtoms.Stack
