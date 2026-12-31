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

/-- Changing target along a closed base change is fully faithful and lifts families
whose base morphism factors through the smaller base. -/
@[blueprint "HodgeAtoms.Stack.stableMapTargetChange_image"]
theorem stableMapTargetChange_image {B B' : Scheme.{0}}
    (i : B' ⟶ B) [Mono i] (V V' : SmoothProjectiveComplexVariety)
    (p : V.scheme ⟶ B) (p' : V'.scheme ⟶ B') (u : V'.scheme ⟶ V.scheme)
    [Mono u] (sq : IsPullback u p' p i) (n : ℕ)
    (α : sliceExtension (stableMapSlicePseudofunctor p' n) ⟶
        sliceExtension (stableMapSlicePseudofunctor p n))
    (hα : IsStableMapTargetChange (Over.mk p) (Over.mk p') i u n α) :
    (∀ U : Scheme.{0}, (α.app ⟨Opposite.op U⟩).toFunctor.Full ∧
      (α.app ⟨Opposite.op U⟩).toFunctor.Faithful) ∧
    (∀ (U : Scheme.{0})
      (z : (sliceExtension (stableMapSlicePseudofunctor p n)).obj ⟨op U⟩)
      (y : z.val.base.left ⟶ B') (hy : y ≫ i = z.val.base.hom)
      (hproj : z.val.fiber.obj.of.obj.map ≫ pullback.fst p z.val.base.hom ≫ p =
        z.val.fiber.obj.of.obj.curve.toBase ≫ y ≫ i),
      (α.app ⟨op U⟩).toFunctor.essImage z) := by
  obtain ⟨r, hr, e, hen, hk⟩ := hα.exists_comparison
  have hαFF : ∀ U : Scheme.{0}, (α.app ⟨Opposite.op U⟩).toFunctor.Full ∧
      (α.app ⟨Opposite.op U⟩).toFunctor.Faithful := by
    intro U
    have hTCP : ∀ {x₁ x₂ : (sliceExtension (stableMapSlicePseudofunctor p' n)).obj ⟨op U⟩}
        (φ : x₁ ⟶ x₂),
        markedMapTotalCurveMap (stableMapObjectProperty p n)
            ((α.app ⟨op U⟩).toFunctor.map φ).1 ≫ (e ⟨U, x₂⟩).hom =
          (e ⟨U, x₁⟩).hom ≫ markedMapTotalCurveMap (stableMapObjectProperty p' n) φ.1 := by
      intro x₁ x₂ φ
      have hmap : (CoGrothendieck.map α).map
          (⟨𝟙 U, φ ≫ ((sliceExtension (stableMapSlicePseudofunctor p' n)).mapId ⟨op U⟩).inv.toNatTrans.app x₂⟩ :
            (⟨U, x₁⟩ : (sliceExtension (stableMapSlicePseudofunctor p' n)).CoGrothendieck) ⟶ ⟨U, x₂⟩) =
          (⟨𝟙 U, (α.app ⟨op U⟩).toFunctor.map φ ≫
            ((sliceExtension (stableMapSlicePseudofunctor p n)).mapId ⟨op U⟩).inv.toNatTrans.app
              ((α.app ⟨op U⟩).toFunctor.obj x₂)⟩ :
            (⟨U, (α.app ⟨op U⟩).toFunctor.obj x₁⟩ :
              (sliceExtension (stableMapSlicePseudofunctor p n)).CoGrothendieck) ⟶
              ⟨U, (α.app ⟨op U⟩).toFunctor.obj x₂⟩) := by
        ext1
        · simp
        · simp only [Pseudofunctor.CoGrothendieck.map_map_fiber, Functor.map_comp]
          rw [show (α.naturality (𝟙 U).op.toLoc).hom.toNatTrans.app x₂ =
              (α.naturality (𝟙 ⟨op U⟩)).hom.toNatTrans.app x₂ from rfl,
            Category.assoc, strongTrans_map_mapId_inv_comp_nat]
          simp
      have hX : (sliceExtensionTotalComparison (stableMapObjectProperty (Over.mk p').hom n).fullsubcategory).map
          (⟨𝟙 U, φ ≫ ((sliceExtension (stableMapSlicePseudofunctor p' n)).mapId ⟨op U⟩).inv.toNatTrans.app x₂⟩ :
            (⟨U, x₁⟩ : (sliceExtension (stableMapSlicePseudofunctor p' n)).CoGrothendieck) ⟶ ⟨U, x₂⟩) =
          φ.1 :=
        sliceExtensionTotalComparison_map_vertical (stableMapSlicePseudofunctor p' n) φ
      have hZ : (sliceExtensionTotalComparison (stableMapObjectProperty (Over.mk p).hom n).fullsubcategory).map
          (⟨𝟙 U, (α.app ⟨op U⟩).toFunctor.map φ ≫
            ((sliceExtension (stableMapSlicePseudofunctor p n)).mapId ⟨op U⟩).inv.toNatTrans.app
              ((α.app ⟨op U⟩).toFunctor.obj x₂)⟩ :
            (⟨U, (α.app ⟨op U⟩).toFunctor.obj x₁⟩ :
              (sliceExtension (stableMapSlicePseudofunctor p n)).CoGrothendieck) ⟶
              ⟨U, (α.app ⟨op U⟩).toFunctor.obj x₂⟩) =
          ((α.app ⟨op U⟩).toFunctor.map φ).1 :=
        sliceExtensionTotalComparison_map_vertical (stableMapSlicePseudofunctor p n)
          ((α.app ⟨op U⟩).toFunctor.map φ)
      have hhen := hen (x := (⟨U, x₁⟩ :
          (sliceExtension (stableMapSlicePseudofunctor p' n)).CoGrothendieck)) (y := ⟨U, x₂⟩)
        (⟨𝟙 U, φ ≫ ((sliceExtension (stableMapSlicePseudofunctor p' n)).mapId ⟨op U⟩).inv.toNatTrans.app x₂⟩)
      have hZmap : ((CoGrothendieck.map α ⋙
            sliceExtensionTotalComparison (stableMapObjectProperty (Over.mk p).hom n).fullsubcategory).map
          (⟨𝟙 U, φ ≫ ((sliceExtension (stableMapSlicePseudofunctor p' n)).mapId ⟨op U⟩).inv.toNatTrans.app x₂⟩ :
            (⟨U, x₁⟩ : (sliceExtension (stableMapSlicePseudofunctor p' n)).CoGrothendieck) ⟶ ⟨U, x₂⟩)) =
          ((α.app ⟨op U⟩).toFunctor.map φ).1 := by
        rw [Functor.comp_map, hmap]
        exact hZ
      rw [hZmap, hX] at hhen
      exact hhen
    constructor
    · have hFull : ∀ {X Y : (sliceExtension (stableMapSlicePseudofunctor p' n)).obj ⟨op U⟩}
          (ψ : (α.app ⟨op U⟩).toFunctor.obj X ⟶ (α.app ⟨op U⟩).toFunctor.obj Y),
          ∃ φ : X ⟶ Y, (α.app ⟨op U⟩).toFunctor.map φ = ψ := by
        intro X Y ψ
        haveI : (totalProj (stableMapSlicePseudofunctor p n)).IsHomLift (𝟙 U) ψ.1 := ψ.2
        haveI : IsIso (r.hom.app (⟨U, X⟩ :
            (sliceExtension (stableMapSlicePseudofunctor p' n)).CoGrothendieck)).left :=
          (Over.forget B).map_isIso _
        haveI : IsIso (r.hom.app (⟨U, Y⟩ :
            (sliceExtension (stableMapSlicePseudofunctor p' n)).CoGrothendieck)).left :=
          (Over.forget B).map_isIso _
        have hψeq : ψ.1.base.left ≫
            eqToHom ((α.app ⟨op U⟩).toFunctor.obj Y).property =
            eqToHom ((α.app ⟨op U⟩).toFunctor.obj X).property ≫ 𝟙 U :=
          (IsHomLift.commSq (totalProj (stableMapSlicePseudofunctor p n)) (𝟙 U) ψ.1).w
        have hψeqP : ψ.1.base.left ≫
            (sliceExtensionTotalComparisonProjection (stableMapObjectProperty (Over.mk p).hom n).fullsubcategory).hom.app
              ((CoGrothendieck.map α).obj (⟨U, Y⟩ :
                (sliceExtension (stableMapSlicePseudofunctor p' n)).CoGrothendieck)) =
            (sliceExtensionTotalComparisonProjection (stableMapObjectProperty (Over.mk p).hom n).fullsubcategory).hom.app
              ((CoGrothendieck.map α).obj (⟨U, X⟩ :
                (sliceExtension (stableMapSlicePseudofunctor p' n)).CoGrothendieck)) ≫ 𝟙 U :=
          (IsHomLift.commSq (totalProj (stableMapSlicePseudofunctor p n)) (𝟙 U) ψ.1).w
        have haLeft : (inv (r.hom.app (⟨U, X⟩ :
              (sliceExtension (stableMapSlicePseudofunctor p' n)).CoGrothendieck)).left ≫
              ψ.1.base.left ≫ (r.hom.app (⟨U, Y⟩ :
                (sliceExtension (stableMapSlicePseudofunctor p' n)).CoGrothendieck)).left) ≫
            eqToHom Y.property = eqToHom X.property := by
          show (inv (r.hom.app (⟨U, X⟩ :
                (sliceExtension (stableMapSlicePseudofunctor p' n)).CoGrothendieck)).left ≫
                ψ.1.base.left ≫ (r.hom.app (⟨U, Y⟩ :
                  (sliceExtension (stableMapSlicePseudofunctor p' n)).CoGrothendieck)).left) ≫
              (sliceExtensionTotalComparisonProjection (stableMapObjectProperty (Over.mk p').hom n).fullsubcategory).hom.app
                (⟨U, Y⟩ : (sliceExtension (stableMapSlicePseudofunctor p' n)).CoGrothendieck) =
              (sliceExtensionTotalComparisonProjection (stableMapObjectProperty (Over.mk p').hom n).fullsubcategory).hom.app
                (⟨U, X⟩ : (sliceExtension (stableMapSlicePseudofunctor p' n)).CoGrothendieck)
          calc (inv (r.hom.app (⟨U, X⟩ :
                  (sliceExtension (stableMapSlicePseudofunctor p' n)).CoGrothendieck)).left ≫
                ψ.1.base.left ≫ (r.hom.app (⟨U, Y⟩ :
                  (sliceExtension (stableMapSlicePseudofunctor p' n)).CoGrothendieck)).left) ≫
              (sliceExtensionTotalComparisonProjection (stableMapObjectProperty (Over.mk p').hom n).fullsubcategory).hom.app
                (⟨U, Y⟩ : (sliceExtension (stableMapSlicePseudofunctor p' n)).CoGrothendieck)
              = inv (r.hom.app (⟨U, X⟩ :
                  (sliceExtension (stableMapSlicePseudofunctor p' n)).CoGrothendieck)).left ≫
                (ψ.1.base.left ≫
                  (sliceExtensionTotalComparisonProjection (stableMapObjectProperty (Over.mk p).hom n).fullsubcategory).hom.app
                    ((CoGrothendieck.map α).obj (⟨U, Y⟩ :
                      (sliceExtension (stableMapSlicePseudofunctor p' n)).CoGrothendieck))) := by
                  rw [Category.assoc, Category.assoc, hr]
            _ = inv (r.hom.app (⟨U, X⟩ :
                  (sliceExtension (stableMapSlicePseudofunctor p' n)).CoGrothendieck)).left ≫
                (sliceExtensionTotalComparisonProjection (stableMapObjectProperty (Over.mk p).hom n).fullsubcategory).hom.app
                  ((CoGrothendieck.map α).obj (⟨U, X⟩ :
                    (sliceExtension (stableMapSlicePseudofunctor p' n)).CoGrothendieck)) := by
                  rw [hψeqP]
                  exact congrArg (fun t => inv (r.hom.app (⟨U, X⟩ :
                    (sliceExtension (stableMapSlicePseudofunctor p' n)).CoGrothendieck)).left ≫ t)
                    (Category.comp_id _)
            _ = (sliceExtensionTotalComparisonProjection (stableMapObjectProperty (Over.mk p').hom n).fullsubcategory).hom.app
                  (⟨U, X⟩ : (sliceExtension (stableMapSlicePseudofunctor p' n)).CoGrothendieck) := by
                  rw [← hr, ← Category.assoc, IsIso.inv_hom_id, Category.id_comp]
        have hcomm : (inv (r.hom.app (⟨U, X⟩ :
              (sliceExtension (stableMapSlicePseudofunctor p' n)).CoGrothendieck)).left ≫
              ψ.1.base.left ≫ (r.hom.app (⟨U, Y⟩ :
                (sliceExtension (stableMapSlicePseudofunctor p' n)).CoGrothendieck)).left) ≫
            Y.val.base.hom = X.val.base.hom := by
          apply (cancel_mono i).mp
          calc (inv (r.hom.app (⟨U, X⟩ :
                  (sliceExtension (stableMapSlicePseudofunctor p' n)).CoGrothendieck)).left ≫
                ψ.1.base.left ≫ (r.hom.app (⟨U, Y⟩ :
                  (sliceExtension (stableMapSlicePseudofunctor p' n)).CoGrothendieck)).left) ≫
              Y.val.base.hom ≫ i
              = inv (r.hom.app (⟨U, X⟩ :
                  (sliceExtension (stableMapSlicePseudofunctor p' n)).CoGrothendieck)).left ≫
                ψ.1.base.left ≫ (r.hom.app (⟨U, Y⟩ :
                  (sliceExtension (stableMapSlicePseudofunctor p' n)).CoGrothendieck)).left ≫
                ((Over.map i).obj Y.val.base).hom := by
                  simp only [Category.assoc, Over.map_obj_hom]
            _ = inv (r.hom.app (⟨U, X⟩ :
                  (sliceExtension (stableMapSlicePseudofunctor p' n)).CoGrothendieck)).left ≫
                ψ.1.base.left ≫ (((CoGrothendieck.map α ⋙
                  sliceExtensionTotalComparison (stableMapObjectProperty (Over.mk p).hom n).fullsubcategory) ⋙
                  CoGrothendieck.forget (stableMapObjectProperty (Over.mk p).hom n).fullsubcategory).obj
                    (⟨U, Y⟩ : (sliceExtension (stableMapSlicePseudofunctor p' n)).CoGrothendieck)).hom := by
                  show inv (r.hom.app (⟨U, X⟩ :
                      (sliceExtension (stableMapSlicePseudofunctor p' n)).CoGrothendieck)).left ≫
                    ψ.1.base.left ≫ (r.hom.app (⟨U, Y⟩ :
                      (sliceExtension (stableMapSlicePseudofunctor p' n)).CoGrothendieck)).left ≫
                    (((sliceExtensionTotalComparison (stableMapObjectProperty (Over.mk p').hom n).fullsubcategory ⋙
                      CoGrothendieck.forget (stableMapObjectProperty (Over.mk p').hom n).fullsubcategory ⋙ Over.map i).obj
                      (⟨U, Y⟩ : (sliceExtension (stableMapSlicePseudofunctor p' n)).CoGrothendieck)).hom) =
                    inv (r.hom.app (⟨U, X⟩ :
                      (sliceExtension (stableMapSlicePseudofunctor p' n)).CoGrothendieck)).left ≫
                    ψ.1.base.left ≫ (((CoGrothendieck.map α ⋙
                      sliceExtensionTotalComparison (stableMapObjectProperty (Over.mk p).hom n).fullsubcategory) ⋙
                      CoGrothendieck.forget (stableMapObjectProperty (Over.mk p).hom n).fullsubcategory).obj
                        (⟨U, Y⟩ : (sliceExtension (stableMapSlicePseudofunctor p' n)).CoGrothendieck)).hom
                  rw [(r.hom.app (⟨U, Y⟩ :
                    (sliceExtension (stableMapSlicePseudofunctor p' n)).CoGrothendieck)).w]
            _ = inv (r.hom.app (⟨U, X⟩ :
                  (sliceExtension (stableMapSlicePseudofunctor p' n)).CoGrothendieck)).left ≫
                (((CoGrothendieck.map α ⋙
                  sliceExtensionTotalComparison (stableMapObjectProperty (Over.mk p).hom n).fullsubcategory) ⋙
                  CoGrothendieck.forget (stableMapObjectProperty (Over.mk p).hom n).fullsubcategory).obj
                    (⟨U, X⟩ : (sliceExtension (stableMapSlicePseudofunctor p' n)).CoGrothendieck)).hom := by
                  show inv (r.hom.app (⟨U, X⟩ :
                      (sliceExtension (stableMapSlicePseudofunctor p' n)).CoGrothendieck)).left ≫
                    ψ.1.base.left ≫ ((α.app ⟨op U⟩).toFunctor.obj Y).val.base.hom =
                    inv (r.hom.app (⟨U, X⟩ :
                      (sliceExtension (stableMapSlicePseudofunctor p' n)).CoGrothendieck)).left ≫
                    ((α.app ⟨op U⟩).toFunctor.obj X).val.base.hom
                  rw [ψ.1.base.w]
            _ = X.val.base.hom ≫ i := by
                  show inv (r.hom.app (⟨U, X⟩ :
                      (sliceExtension (stableMapSlicePseudofunctor p' n)).CoGrothendieck)).left ≫
                    (((CoGrothendieck.map α ⋙
                      sliceExtensionTotalComparison (stableMapObjectProperty (Over.mk p).hom n).fullsubcategory) ⋙
                      CoGrothendieck.forget (stableMapObjectProperty (Over.mk p).hom n).fullsubcategory).obj
                        (⟨U, X⟩ : (sliceExtension (stableMapSlicePseudofunctor p' n)).CoGrothendieck)).hom =
                    (((sliceExtensionTotalComparison (stableMapObjectProperty (Over.mk p').hom n).fullsubcategory ⋙
                      CoGrothendieck.forget (stableMapObjectProperty (Over.mk p').hom n).fullsubcategory ⋙ Over.map i).obj
                      (⟨U, X⟩ : (sliceExtension (stableMapSlicePseudofunctor p' n)).CoGrothendieck)).hom)
                  rw [← (r.hom.app (⟨U, X⟩ :
                    (sliceExtension (stableMapSlicePseudofunctor p' n)).CoGrothendieck)).w,
                    ← Category.assoc, IsIso.inv_hom_id, Category.id_comp]
        let aOver : X.val.base ⟶ Y.val.base := Over.homMk _ hcomm
        have haOver : aOver.left = inv (r.hom.app (⟨U, X⟩ :
              (sliceExtension (stableMapSlicePseudofunctor p' n)).CoGrothendieck)).left ≫
            ψ.1.base.left ≫ (r.hom.app (⟨U, Y⟩ :
              (sliceExtension (stableMapSlicePseudofunctor p' n)).CoGrothendieck)).left := rfl
        haveI hψiso : IsIso ψ.1.base.left := by
          haveI : IsIso (eqToHom ((α.app ⟨op U⟩).toFunctor.obj Y).property) :=
            ⟨eqToHom ((α.app ⟨op U⟩).toFunctor.obj Y).property.symm, by simp, by simp⟩
          have hψl : ψ.1.base.left = eqToHom ((α.app ⟨op U⟩).toFunctor.obj X).property ≫
              (eqToIso ((α.app ⟨op U⟩).toFunctor.obj Y).property).inv := by
            rw [← cancel_mono (eqToHom ((α.app ⟨op U⟩).toFunctor.obj Y).property), hψeq,
              Category.comp_id]
            simp [Category.assoc]
          exact ⟨(eqToIso ((α.app ⟨op U⟩).toFunctor.obj Y).property).hom ≫
              (eqToIso ((α.app ⟨op U⟩).toFunctor.obj X).property).inv,
            by simp [hψl, Category.assoc], by simp [hψl, Category.assoc]⟩
        haveI : IsIso aOver.left := haOver.symm ▸ inferInstance
        obtain ⟨h₁, h₂, h₃⟩ := hk (⟨U, X⟩ :
          (sliceExtension (stableMapSlicePseudofunctor p' n)).CoGrothendieck)
        obtain ⟨h₁', h₂', h₃'⟩ := hk (⟨U, Y⟩ :
          (sliceExtension (stableMapSlicePseudofunctor p' n)).CoGrothendieck)
        have hZ₁ : (e (⟨U, X⟩ : (sliceExtension (stableMapSlicePseudofunctor p' n)).CoGrothendieck)).inv ≫
              ((CoGrothendieck.map α ⋙
                sliceExtensionTotalComparison (stableMapObjectProperty (Over.mk p).hom n).fullsubcategory).obj
                  (⟨U, X⟩ : (sliceExtension (stableMapSlicePseudofunctor p' n)).CoGrothendieck)).fiber.obj.of.obj.curve.toBase =
            ((sliceExtensionTotalComparison (stableMapObjectProperty (Over.mk p').hom n).fullsubcategory).obj
              (⟨U, X⟩ : (sliceExtension (stableMapSlicePseudofunctor p' n)).CoGrothendieck)).fiber.obj.of.obj.curve.toBase ≫
              inv (r.hom.app (⟨U, X⟩ : (sliceExtension (stableMapSlicePseudofunctor p' n)).CoGrothendieck)).left := by
          apply (cancel_epi (e (⟨U, X⟩ : (sliceExtension (stableMapSlicePseudofunctor p' n)).CoGrothendieck)).hom).mp
          rw [← Category.assoc, Iso.hom_inv_id, Category.id_comp, ← Category.assoc, h₁,
            Category.assoc, IsIso.hom_inv_id, Category.comp_id]
        have hZ₂ : (e (⟨U, Y⟩ : (sliceExtension (stableMapSlicePseudofunctor p' n)).CoGrothendieck)).inv ≫
              ((CoGrothendieck.map α ⋙
                sliceExtensionTotalComparison (stableMapObjectProperty (Over.mk p).hom n).fullsubcategory).obj
                  (⟨U, Y⟩ : (sliceExtension (stableMapSlicePseudofunctor p' n)).CoGrothendieck)).fiber.obj.of.obj.curve.toBase =
            ((sliceExtensionTotalComparison (stableMapObjectProperty (Over.mk p').hom n).fullsubcategory).obj
              (⟨U, Y⟩ : (sliceExtension (stableMapSlicePseudofunctor p' n)).CoGrothendieck)).fiber.obj.of.obj.curve.toBase ≫
              inv (r.hom.app (⟨U, Y⟩ : (sliceExtension (stableMapSlicePseudofunctor p' n)).CoGrothendieck)).left := by
          apply (cancel_epi (e (⟨U, Y⟩ : (sliceExtension (stableMapSlicePseudofunctor p' n)).CoGrothendieck)).hom).mp
          rw [← Category.assoc, Iso.hom_inv_id, Category.id_comp, ← Category.assoc, h₁',
            Category.assoc, IsIso.hom_inv_id, Category.comp_id]
        have ψPull : IsPullback (markedMapTotalCurveMap (stableMapObjectProperty p n) ψ.1)
            ((α.app ⟨op U⟩).toFunctor.obj X).val.fiber.obj.of.obj.curve.toBase
            ((α.app ⟨op U⟩).toFunctor.obj Y).val.fiber.obj.of.obj.curve.toBase ψ.1.base.left :=
          (exists_markedMapTotalCurveMap_iff (stableMapObjectProperty p n) ψ.1.base
            (markedMapTotalCurveMap (stableMapObjectProperty p n) ψ.1)).mp ⟨ψ.1, rfl, rfl⟩ |>.1
        obtain ⟨φ₁, hφ₁base, hφ₁TCP⟩ := (exists_markedMapTotalCurveMap_iff
          (stableMapObjectProperty p' n) aOver
          ((e (⟨U, X⟩ : (sliceExtension (stableMapSlicePseudofunctor p' n)).CoGrothendieck)).inv ≫
            markedMapTotalCurveMap (stableMapObjectProperty p n) ψ.1 ≫
            (e (⟨U, Y⟩ : (sliceExtension (stableMapSlicePseudofunctor p' n)).CoGrothendieck)).hom)).mpr
          ⟨IsPullback.of_iso' ψPull (e ⟨U, X⟩).symm (e ⟨U, Y⟩).symm
              (asIso (r.hom.app (⟨U, X⟩ :
                (sliceExtension (stableMapSlicePseudofunctor p' n)).CoGrothendieck)).left).symm
              (asIso (r.hom.app (⟨U, Y⟩ :
                (sliceExtension (stableMapSlicePseudofunctor p' n)).CoGrothendieck)).left).symm
              (by simp [Category.assoc]) hZ₁ hZ₂ (by rw [haOver]; simp [Category.assoc]),
           fun l => by
             have key : ((sliceExtensionTotalComparison (stableMapObjectProperty (Over.mk p').hom n).fullsubcategory).obj
                    (⟨U, X⟩ : (sliceExtension (stableMapSlicePseudofunctor p' n)).CoGrothendieck)).fiber.obj.of.obj.curve.marking l ≫
                  (e (⟨U, X⟩ : (sliceExtension (stableMapSlicePseudofunctor p' n)).CoGrothendieck)).inv =
                inv (r.hom.app (⟨U, X⟩ :
                  (sliceExtension (stableMapSlicePseudofunctor p' n)).CoGrothendieck)).left ≫
                  ((CoGrothendieck.map α ⋙
                    sliceExtensionTotalComparison (stableMapObjectProperty (Over.mk p).hom n).fullsubcategory).obj
                      (⟨U, X⟩ : (sliceExtension (stableMapSlicePseudofunctor p' n)).CoGrothendieck)).fiber.obj.of.obj.curve.marking l := by
               apply (cancel_epi (r.hom.app (⟨U, X⟩ :
                 (sliceExtension (stableMapSlicePseudofunctor p' n)).CoGrothendieck)).left).mp
               rw [← Category.assoc, ← h₂, ← Category.assoc, IsIso.hom_inv_id, Category.id_comp,
                 Category.assoc, Iso.hom_inv_id, Category.comp_id]
             have comm21 : ((CoGrothendieck.map α ⋙
                    sliceExtensionTotalComparison (stableMapObjectProperty (Over.mk p).hom n).fullsubcategory).obj
                      (⟨U, X⟩ : (sliceExtension (stableMapSlicePseudofunctor p' n)).CoGrothendieck)).fiber.obj.of.obj.curve.marking l ≫
                  markedMapTotalCurveMap (stableMapObjectProperty p n) ψ.1 =
                ψ.1.base.left ≫ ((α.app ⟨op U⟩).toFunctor.obj Y).val.fiber.obj.of.obj.curve.marking l :=
               (markedMapTotalCurveMap_comm (stableMapObjectProperty p n) ψ.1).2.1 l
             have h₂'' : ((α.app ⟨op U⟩).toFunctor.obj Y).val.fiber.obj.of.obj.curve.marking l ≫
                  (e (⟨U, Y⟩ : (sliceExtension (stableMapSlicePseudofunctor p' n)).CoGrothendieck)).hom =
                (r.hom.app (⟨U, Y⟩ : (sliceExtension (stableMapSlicePseudofunctor p' n)).CoGrothendieck)).left ≫
                  ((sliceExtensionTotalComparison (stableMapObjectProperty (Over.mk p').hom n).fullsubcategory).obj
                    (⟨U, Y⟩ : (sliceExtension (stableMapSlicePseudofunctor p' n)).CoGrothendieck)).fiber.obj.of.obj.curve.marking l :=
               h₂' l
             calc ((sliceExtensionTotalComparison (stableMapObjectProperty (Over.mk p').hom n).fullsubcategory).obj
                    (⟨U, X⟩ : (sliceExtension (stableMapSlicePseudofunctor p' n)).CoGrothendieck)).fiber.obj.of.obj.curve.marking l ≫
                  ((e (⟨U, X⟩ : (sliceExtension (stableMapSlicePseudofunctor p' n)).CoGrothendieck)).inv ≫
                    markedMapTotalCurveMap (stableMapObjectProperty p n) ψ.1 ≫
                    (e (⟨U, Y⟩ : (sliceExtension (stableMapSlicePseudofunctor p' n)).CoGrothendieck)).hom)
                = ((((sliceExtensionTotalComparison (stableMapObjectProperty (Over.mk p').hom n).fullsubcategory).obj
                    (⟨U, X⟩ : (sliceExtension (stableMapSlicePseudofunctor p' n)).CoGrothendieck)).fiber.obj.of.obj.curve.marking l ≫
                  (e (⟨U, X⟩ : (sliceExtension (stableMapSlicePseudofunctor p' n)).CoGrothendieck)).inv) ≫
                    markedMapTotalCurveMap (stableMapObjectProperty p n) ψ.1) ≫
                  (e (⟨U, Y⟩ : (sliceExtension (stableMapSlicePseudofunctor p' n)).CoGrothendieck)).hom := by
                    simp only [Category.assoc]
              _ = ((inv (r.hom.app (⟨U, X⟩ :
                    (sliceExtension (stableMapSlicePseudofunctor p' n)).CoGrothendieck)).left ≫
                  ((CoGrothendieck.map α ⋙
                    sliceExtensionTotalComparison (stableMapObjectProperty (Over.mk p).hom n).fullsubcategory).obj
                      (⟨U, X⟩ : (sliceExtension (stableMapSlicePseudofunctor p' n)).CoGrothendieck)).fiber.obj.of.obj.curve.marking l) ≫
                    markedMapTotalCurveMap (stableMapObjectProperty p n) ψ.1) ≫
                  (e (⟨U, Y⟩ : (sliceExtension (stableMapSlicePseudofunctor p' n)).CoGrothendieck)).hom := by
                    rw [key]
              _ = (inv (r.hom.app (⟨U, X⟩ :
                    (sliceExtension (stableMapSlicePseudofunctor p' n)).CoGrothendieck)).left ≫
                  (((CoGrothendieck.map α ⋙
                    sliceExtensionTotalComparison (stableMapObjectProperty (Over.mk p).hom n).fullsubcategory).obj
                      (⟨U, X⟩ : (sliceExtension (stableMapSlicePseudofunctor p' n)).CoGrothendieck)).fiber.obj.of.obj.curve.marking l ≫
                    markedMapTotalCurveMap (stableMapObjectProperty p n) ψ.1)) ≫
                  (e (⟨U, Y⟩ : (sliceExtension (stableMapSlicePseudofunctor p' n)).CoGrothendieck)).hom := by
                    simp only [Category.assoc]
              _ = (inv (r.hom.app (⟨U, X⟩ :
                    (sliceExtension (stableMapSlicePseudofunctor p' n)).CoGrothendieck)).left ≫
                  (ψ.1.base.left ≫ ((α.app ⟨op U⟩).toFunctor.obj Y).val.fiber.obj.of.obj.curve.marking l)) ≫
                  (e (⟨U, Y⟩ : (sliceExtension (stableMapSlicePseudofunctor p' n)).CoGrothendieck)).hom := by
                    rw [comm21]
              _ = (inv (r.hom.app (⟨U, X⟩ :
                    (sliceExtension (stableMapSlicePseudofunctor p' n)).CoGrothendieck)).left ≫
                    ψ.1.base.left) ≫
                  (((α.app ⟨op U⟩).toFunctor.obj Y).val.fiber.obj.of.obj.curve.marking l ≫
                    (e (⟨U, Y⟩ : (sliceExtension (stableMapSlicePseudofunctor p' n)).CoGrothendieck)).hom) := by
                    simp only [Category.assoc]
              _ = (inv (r.hom.app (⟨U, X⟩ :
                    (sliceExtension (stableMapSlicePseudofunctor p' n)).CoGrothendieck)).left ≫
                    ψ.1.base.left) ≫
                  ((r.hom.app (⟨U, Y⟩ :
                    (sliceExtension (stableMapSlicePseudofunctor p' n)).CoGrothendieck)).left ≫
                    ((sliceExtensionTotalComparison (stableMapObjectProperty (Over.mk p').hom n).fullsubcategory).obj
                      (⟨U, Y⟩ : (sliceExtension (stableMapSlicePseudofunctor p' n)).CoGrothendieck)).fiber.obj.of.obj.curve.marking l) := by
                    rw [h₂'']
              _ = aOver.left ≫ ((sliceExtensionTotalComparison (stableMapObjectProperty (Over.mk p').hom n).fullsubcategory).obj
                    (⟨U, Y⟩ : (sliceExtension (stableMapSlicePseudofunctor p' n)).CoGrothendieck)).fiber.obj.of.obj.curve.marking l := by
                    rw [haOver]; simp only [Category.assoc],
           by
             have comm22 : markedMapTotalCurveMap (stableMapObjectProperty p n) ψ.1 ≫
                    ((α.app ⟨op U⟩).toFunctor.obj Y).val.fiber.obj.of.obj.map ≫
                    pullback.fst p ((α.app ⟨op U⟩).toFunctor.obj Y).val.base.hom =
                  ((α.app ⟨op U⟩).toFunctor.obj X).val.fiber.obj.of.obj.map ≫
                    pullback.fst p ((α.app ⟨op U⟩).toFunctor.obj X).val.base.hom :=
               (markedMapTotalCurveMap_comm (stableMapObjectProperty p n) ψ.1).2.2
             apply (cancel_mono u).mp
             calc (((e (⟨U, X⟩ : (sliceExtension (stableMapSlicePseudofunctor p' n)).CoGrothendieck)).inv ≫
                    markedMapTotalCurveMap (stableMapObjectProperty p n) ψ.1 ≫
                    (e (⟨U, Y⟩ : (sliceExtension (stableMapSlicePseudofunctor p' n)).CoGrothendieck)).hom) ≫
                  ((sliceExtensionTotalComparison (stableMapObjectProperty (Over.mk p').hom n).fullsubcategory).obj
                    (⟨U, Y⟩ : (sliceExtension (stableMapSlicePseudofunctor p' n)).CoGrothendieck)).fiber.obj.of.obj.map ≫
                    pullback.fst (Over.mk p').hom (((sliceExtensionTotalComparison (stableMapObjectProperty (Over.mk p').hom n).fullsubcategory).obj
                      (⟨U, Y⟩ : (sliceExtension (stableMapSlicePseudofunctor p' n)).CoGrothendieck)).base.hom)) ≫ u
                = ((e (⟨U, X⟩ : (sliceExtension (stableMapSlicePseudofunctor p' n)).CoGrothendieck)).inv ≫
                    markedMapTotalCurveMap (stableMapObjectProperty p n) ψ.1) ≫
                  ((e (⟨U, Y⟩ : (sliceExtension (stableMapSlicePseudofunctor p' n)).CoGrothendieck)).hom ≫
                    ((sliceExtensionTotalComparison (stableMapObjectProperty (Over.mk p').hom n).fullsubcategory).obj
                      (⟨U, Y⟩ : (sliceExtension (stableMapSlicePseudofunctor p' n)).CoGrothendieck)).fiber.obj.of.obj.map ≫
                    pullback.fst (Over.mk p').hom (((sliceExtensionTotalComparison (stableMapObjectProperty (Over.mk p').hom n).fullsubcategory).obj
                      (⟨U, Y⟩ : (sliceExtension (stableMapSlicePseudofunctor p' n)).CoGrothendieck)).base.hom) ≫ u) := by
                    simp only [Category.assoc]
              _ = ((e (⟨U, X⟩ : (sliceExtension (stableMapSlicePseudofunctor p' n)).CoGrothendieck)).inv ≫
                    markedMapTotalCurveMap (stableMapObjectProperty p n) ψ.1) ≫
                  (((CoGrothendieck.map α ⋙
                    sliceExtensionTotalComparison (stableMapObjectProperty (Over.mk p).hom n).fullsubcategory).obj
                      (⟨U, Y⟩ : (sliceExtension (stableMapSlicePseudofunctor p' n)).CoGrothendieck)).fiber.obj.of.obj.map ≫
                    pullback.fst (Over.mk p).hom (((CoGrothendieck.map α ⋙
                      sliceExtensionTotalComparison (stableMapObjectProperty (Over.mk p).hom n).fullsubcategory).obj
                        (⟨U, Y⟩ : (sliceExtension (stableMapSlicePseudofunctor p' n)).CoGrothendieck)).base.hom)) := by
                    rw [← h₃']
              _ = (e (⟨U, X⟩ : (sliceExtension (stableMapSlicePseudofunctor p' n)).CoGrothendieck)).inv ≫
                  (markedMapTotalCurveMap (stableMapObjectProperty p n) ψ.1 ≫
                    ((CoGrothendieck.map α ⋙
                      sliceExtensionTotalComparison (stableMapObjectProperty (Over.mk p).hom n).fullsubcategory).obj
                        (⟨U, Y⟩ : (sliceExtension (stableMapSlicePseudofunctor p' n)).CoGrothendieck)).fiber.obj.of.obj.map ≫
                    pullback.fst (Over.mk p).hom (((CoGrothendieck.map α ⋙
                      sliceExtensionTotalComparison (stableMapObjectProperty (Over.mk p).hom n).fullsubcategory).obj
                        (⟨U, Y⟩ : (sliceExtension (stableMapSlicePseudofunctor p' n)).CoGrothendieck)).base.hom)) := by
                    simp only [Category.assoc]
              _ = (e (⟨U, X⟩ : (sliceExtension (stableMapSlicePseudofunctor p' n)).CoGrothendieck)).inv ≫
                  (((α.app ⟨op U⟩).toFunctor.obj X).val.fiber.obj.of.obj.map ≫
                    pullback.fst p ((α.app ⟨op U⟩).toFunctor.obj X).val.base.hom) := by
                    show (e (⟨U, X⟩ : (sliceExtension (stableMapSlicePseudofunctor p' n)).CoGrothendieck)).inv ≫
                      (markedMapTotalCurveMap (stableMapObjectProperty p n) ψ.1 ≫
                        ((α.app ⟨op U⟩).toFunctor.obj Y).val.fiber.obj.of.obj.map ≫
                        pullback.fst p ((α.app ⟨op U⟩).toFunctor.obj Y).val.base.hom) =
                      (e (⟨U, X⟩ : (sliceExtension (stableMapSlicePseudofunctor p' n)).CoGrothendieck)).inv ≫
                        (((α.app ⟨op U⟩).toFunctor.obj X).val.fiber.obj.of.obj.map ≫
                          pullback.fst p ((α.app ⟨op U⟩).toFunctor.obj X).val.base.hom)
                    rw [comm22]
              _ = (e (⟨U, X⟩ : (sliceExtension (stableMapSlicePseudofunctor p' n)).CoGrothendieck)).inv ≫
                  (((CoGrothendieck.map α ⋙
                    sliceExtensionTotalComparison (stableMapObjectProperty (Over.mk p).hom n).fullsubcategory).obj
                      (⟨U, X⟩ : (sliceExtension (stableMapSlicePseudofunctor p' n)).CoGrothendieck)).fiber.obj.of.obj.map ≫
                    pullback.fst (Over.mk p).hom (((CoGrothendieck.map α ⋙
                      sliceExtensionTotalComparison (stableMapObjectProperty (Over.mk p).hom n).fullsubcategory).obj
                        (⟨U, X⟩ : (sliceExtension (stableMapSlicePseudofunctor p' n)).CoGrothendieck)).base.hom)) := rfl
              _ = (((sliceExtensionTotalComparison (stableMapObjectProperty (Over.mk p').hom n).fullsubcategory).obj
                    (⟨U, X⟩ : (sliceExtension (stableMapSlicePseudofunctor p' n)).CoGrothendieck)).fiber.obj.of.obj.map ≫
                    pullback.fst (Over.mk p').hom (((sliceExtensionTotalComparison (stableMapObjectProperty (Over.mk p').hom n).fullsubcategory).obj
                      (⟨U, X⟩ : (sliceExtension (stableMapSlicePseudofunctor p' n)).CoGrothendieck)).base.hom)) ≫ u := by
                    rw [h₃]
                    simp only [Category.assoc, Iso.inv_hom_id_assoc, Category.comp_id]⟩
        have hφlift : (totalProj (stableMapSlicePseudofunctor p' n)).IsHomLift (𝟙 U) φ₁ := by
          apply IsHomLift.of_commsq _ _ _ X.property Y.property
          have hφ₁l : (totalProj (stableMapSlicePseudofunctor p' n)).map φ₁ =
              inv (r.hom.app (⟨U, X⟩ :
                (sliceExtension (stableMapSlicePseudofunctor p' n)).CoGrothendieck)).left ≫
                ψ.1.base.left ≫ (r.hom.app (⟨U, Y⟩ :
                  (sliceExtension (stableMapSlicePseudofunctor p' n)).CoGrothendieck)).left :=
            congrArg Over.Hom.left hφ₁base
          rw [hφ₁l]
          exact haLeft.trans (Category.comp_id _).symm
        refine ⟨⟨φ₁, hφlift⟩, ?_⟩
        apply Subtype.ext
        apply markedMapTotalCurveMap_ext
        · haveI : (totalProj (stableMapSlicePseudofunctor p n)).IsHomLift (𝟙 U)
              (((α.app ⟨op U⟩).toFunctor.map ⟨φ₁, hφlift⟩).1) :=
            ((α.app ⟨op U⟩).toFunctor.map ⟨φ₁, hφlift⟩).2
          have hφeq : ((α.app ⟨op U⟩).toFunctor.map ⟨φ₁, hφlift⟩).1.base.left ≫
                eqToHom ((α.app ⟨op U⟩).toFunctor.obj Y).property =
              eqToHom ((α.app ⟨op U⟩).toFunctor.obj X).property ≫ 𝟙 U :=
            (IsHomLift.commSq (totalProj (stableMapSlicePseudofunctor p n)) (𝟙 U)
              (((α.app ⟨op U⟩).toFunctor.map ⟨φ₁, hφlift⟩).1)).w
          haveI : IsIso (eqToHom ((α.app ⟨op U⟩).toFunctor.obj Y).property) :=
            ⟨eqToHom ((α.app ⟨op U⟩).toFunctor.obj Y).property.symm, by simp, by simp⟩
          exact (cancel_mono (eqToHom ((α.app ⟨op U⟩).toFunctor.obj Y).property)).mp
            (hφeq.trans hψeq.symm)
        · have h1 := hTCP ⟨φ₁, hφlift⟩
          rw [hφ₁TCP] at h1
          apply (cancel_mono (e (⟨U, Y⟩ :
            (sliceExtension (stableMapSlicePseudofunctor p' n)).CoGrothendieck)).hom).mp
          rw [h1]
          simp [Category.assoc]
      exact ⟨fun {X Y} f => hFull f⟩
    · refine ⟨?_⟩
      intro X Y φ ψ h
      have h1 : ((α.app ⟨op U⟩).toFunctor.map φ).1 = ((α.app ⟨op U⟩).toFunctor.map ψ).1 :=
        congrArg Subtype.val h
      have hTCPφ := hTCP φ
      have hTCPψ := hTCP ψ
      rw [h1] at hTCPφ
      have hc : markedMapTotalCurveMap (stableMapObjectProperty p' n) φ.1 =
          markedMapTotalCurveMap (stableMapObjectProperty p' n) ψ.1 :=
        (cancel_epi (e (⟨U, X⟩ : (sliceExtension (stableMapSlicePseudofunctor p' n)).CoGrothendieck)).hom).mp
          (hTCPφ.symm.trans hTCPψ)
      haveI : (totalProj (stableMapSlicePseudofunctor p' n)).IsHomLift (𝟙 U) φ.1 := φ.2
      haveI : (totalProj (stableMapSlicePseudofunctor p' n)).IsHomLift (𝟙 U) ψ.1 := ψ.2
      have hφeq : φ.1.base.left ≫ eqToHom Y.property =
          eqToHom X.property ≫ 𝟙 U :=
        (IsHomLift.commSq (totalProj (stableMapSlicePseudofunctor p' n)) (𝟙 U) φ.1).w
      have hψeq : ψ.1.base.left ≫ eqToHom Y.property =
          eqToHom X.property ≫ 𝟙 U :=
        (IsHomLift.commSq (totalProj (stableMapSlicePseudofunctor p' n)) (𝟙 U) ψ.1).w
      haveI : IsIso (eqToHom Y.property) :=
        ⟨eqToHom Y.property.symm, by simp, by simp⟩
      have hb : φ.1.base.left = ψ.1.base.left :=
        (cancel_mono (eqToHom Y.property)).mp (hφeq.trans hψeq.symm)
      exact Subtype.ext (markedMapTotalCurveMap_ext (stableMapObjectProperty p' n) φ.1 ψ.1 hb hc)
  have hαEss : ∀ (U : Scheme.{0})
      (z : (sliceExtension (stableMapSlicePseudofunctor p n)).obj ⟨op U⟩)
      (y : z.val.base.left ⟶ B') (hy : y ≫ i = z.val.base.hom)
      (hproj : z.val.fiber.obj.of.obj.map ≫ pullback.fst p z.val.base.hom ≫ p =
        z.val.fiber.obj.of.obj.curve.toBase ≫ y ≫ i),
      (α.app ⟨op U⟩).toFunctor.essImage z := by
    intro U z y hy hproj
    let j' : pullback p' y ⟶ pullback p z.val.base.hom :=
      pullback.lift (pullback.fst p' y ≫ u) (pullback.snd p' y)
        (by rw [Category.assoc, sq.w, ← Category.assoc, pullback.condition, Category.assoc, hy])
    have hj₁ : j' ≫ pullback.fst p z.val.base.hom = pullback.fst p' y ≫ u :=
      pullback.lift_fst _ _ _
    have hj₂ : j' ≫ pullback.snd p z.val.base.hom = pullback.snd p' y :=
      pullback.lift_snd _ _ _
    have hmono : Mono j' := by
      constructor
      intro T a c e
      have hsnd : a ≫ pullback.snd p' y = c ≫ pullback.snd p' y := by
        rw [← hj₂, ← Category.assoc, e, Category.assoc]
      apply pullback.hom_ext
      · apply sq.hom_ext
        · rw [Category.assoc, Category.assoc, ← hj₁, ← Category.assoc, ← Category.assoc, e]
        · calc (a ≫ pullback.fst p' y) ≫ p' = (a ≫ pullback.snd p' y) ≫ y := by
                rw [Category.assoc, pullback.condition, ← Category.assoc]
            _ = (c ≫ pullback.snd p' y) ≫ y := by rw [hsnd]
            _ = (c ≫ pullback.fst p' y) ≫ p' := by
                rw [Category.assoc, ← pullback.condition, ← Category.assoc]
      · exact hsnd
    have hstable : z.val.fiber.obj.of.obj.IsStableMap := z.val.fiber.property
    let η : PrestableMap (pullback.snd p' y) n :=
      ⟨z.val.fiber.obj.of.obj.curve,
        pullback.lift (sq.lift (z.val.fiber.obj.of.obj.map ≫ pullback.fst p z.val.base.hom)
          (z.val.fiber.obj.of.obj.curve.toBase ≫ y) hproj)
          z.val.fiber.obj.of.obj.curve.toBase (by rw [sq.lift_snd]),
        pullback.lift_snd _ _ _⟩
    have he : η.postcomp j' hj₂ = z.val.fiber.obj.of.obj := by
      have hm : η.map ≫ j' = z.val.fiber.obj.of.obj.map := by
        apply pullback.hom_ext
        · rw [Category.assoc, hj₁, ← Category.assoc, pullback.lift_fst, sq.lift_fst]
        · rw [Category.assoc, hj₂, η.w, z.val.fiber.obj.of.obj.w]
      exact congrArg (fun m : {m : z.val.fiber.obj.of.obj.curve.total ⟶ pullback p z.val.base.hom //
          m ≫ pullback.snd _ _ = z.val.fiber.obj.of.obj.curve.toBase} =>
        (⟨z.val.fiber.obj.of.obj.curve, m.val, m.property⟩ :
          PrestableMap (pullback.snd p z.val.base.hom) n))
        (show (⟨η.map ≫ j', (η.postcomp j' hj₂).w⟩ :
            {m : z.val.fiber.obj.of.obj.curve.total ⟶ pullback p z.val.base.hom //
              m ≫ pullback.snd _ _ = z.val.fiber.obj.of.obj.curve.toBase}) =
          ⟨z.val.fiber.obj.of.obj.map, z.val.fiber.obj.of.obj.w⟩ from Subtype.ext hm)
    have hs : η.IsStableMap := (η.isStableMap_postcomp_iff j' hj₂).mp (he.symm ▸ hstable)
    let x : (sliceExtension (stableMapSlicePseudofunctor p' n)).obj ⟨op U⟩ :=
      ⟨⟨Over.mk y, ⟨⟨⟨η, z.val.fiber.obj.of.property⟩⟩, hs⟩⟩, z.property⟩
    let a : (sliceExtension (stableMapSlicePseudofunctor p' n)).CoGrothendieck := ⟨U, x⟩
    let w' := (α.app ⟨op U⟩).toFunctor.obj x
    let mm : w'.val.base ⟶ z.val.base :=
      r.hom.app a ≫ Over.homMk (𝟙 _) (by rw [Category.id_comp]; exact hy.symm)
    have hm : mm.left = (r.hom.app a).left := Category.comp_id _
    obtain ⟨h₁, h₂, h₃⟩ := hk a
    have hh : IsIso (r.hom.app a).left := (Over.forget B).map_isIso _
    have hthis : IsIso mm.left := hm.symm ▸ hh
    obtain ⟨g, hg, _⟩ := (exists_markedMapTotalCurveMap_iff (stableMapObjectProperty p n)
      (x := w'.val) (y := z.val) mm (e a).hom).mpr (by
      refine ⟨IsPullback.of_horiz_isIso ⟨?_⟩, ?_, ?_⟩
      · rw [hm]
        exact h₁
      · intro l
        rw [hm]
        exact h₂ l
      · have hηfst : η.map ≫ pullback.fst p' y =
            sq.lift (z.val.fiber.obj.of.obj.map ≫ pullback.fst p z.val.base.hom)
              (z.val.fiber.obj.of.obj.curve.toBase ≫ y) hproj := pullback.lift_fst _ _ _
        have eq : η.map ≫ pullback.fst p' y ≫ u =
            z.val.fiber.obj.of.obj.map ≫ pullback.fst p z.val.base.hom := by
          rw [← Category.assoc, hηfst, sq.lift_fst]
        rw [← eq]
        exact h₃.symm)
    have hg' : (totalProj (stableMapObjectProperty p n).fullsubcategory).IsHomLift (𝟙 U) g := by
      apply IsHomLift.of_commsq _ _ _ w'.property z.property
      change g.base.left ≫ _ = _
      rw [hg, hm, Category.comp_id]
      exact hr a
    have hgpd : IsGroupoid ((sliceExtension (stableMapSlicePseudofunctor p n)).obj ⟨op U⟩) := by
      apply sliceExtension_isGroupoid
      intro T
      constructor
      intro X Y f
      exact (ObjectProperty.isoMk ((stableMapObjectProperty p n).prop ⟨T⟩) (X := X) (Y := Y)
        (Core.isoMk f.hom.iso)).isIso_hom
    exact ⟨x, ⟨asIso (⟨g, hg'⟩ : w' ⟶ z)⟩⟩
  exact ⟨hαFF, hαEss⟩

end HodgeAtoms.Stack
