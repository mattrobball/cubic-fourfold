module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.extension_along_inclusion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square.geometry.hom_compatibility.family_target_values
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.tautological_curve
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.restriction_product
import HodgeAtoms.Nodes.Concepts.is_mixed_stable_map_target_map.point_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square.geometry.hom_compatibility.test_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_local
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_total_map_helpers
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square.cartesian_slice_comparison
import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_stack.is_groupoid
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism_public.forgetfulMorphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism.degree_specialization_public.degreeForgetfulMorphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism.degree_specialization_public.degreeForgetfulMorphism_realization
public import HodgeAtoms.Nodes.«def».stack_layer.stable_map_object_property.is_closed
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.vertical_stable_comparison
public import HodgeAtoms.Nodes.Concepts.marked_map_total_curve_natural
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.vertical_square.curve_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square.geometry.hom_compatibility.family_curve_iso

public section

open CategoryTheory Limits Opposite Bicategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Pseudofunctor.StrongTrans Bicategory

namespace HodgeAtoms

local notation "fib[" f "," b "]" => Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app f b)

set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
attribute [local instance] degreeStableMapProperty_isClosed
attribute [local irreducible] HodgeAtoms.Stack.markedMapPull HodgeAtoms.Stack.markedMapPullComp
attribute [local instance_reducible] StackOver.toOver StackOver.ofSlice stableMapDMRealization

/-- Whiskering by the forgetful pseudofunctor from schemes over a fixed base preserves
composition of strong transformations, up to the canonical isomorphism. -/
theorem verticalRelativeWhiskerLeftComp {S : Scheme.{0}}
    {F G H : LocallyDiscrete Scheme.{0}ᵒᵖ ⥤ᵖ Cat.{0, 1}} (α : F ⟶ G) (β : G ⟶ H) :
    Nonempty ((Over.forget S).op.toPseudofunctor.whiskerLeft (α ≫ β) ≅
      (Over.forget S).op.toPseudofunctor.whiskerLeft α ≫
        (Over.forget S).op.toPseudofunctor.whiskerLeft β) := by
  exact ⟨eqToIso rfl⟩

/-- Along an isomorphism of classifiers, the identification of the classified family with
its curve transports to an isomorphism given on total spaces by the inverse component
followed by the original identification. -/
theorem verticalRelativeTauIso {S Y : Scheme.{0}} {sY : Y ⟶ S} {n : ℕ}
    (P : (markedMapSlicePseudofunctor sY n).ObjectProperty) [P.IsClosedUnderMapObj]
    {b₀ b₁ : sliceExtension P.fullsubcategory ⟶ markedCurveStack n}
    (w : b₀ ≅ b₁)
    (τ₀ : ∀ x : (sliceExtension P.fullsubcategory).CoGrothendieck,
      (MarkedCurveSections.familyOf (T := x.base)
        ((b₀.app ⟨op x.base⟩).toFunctor.obj x.fiber)).space.left.obj ≅
        yoneda.obj x.fiber.1.fiber.obj.of.obj.curve.total) :
    ∃ τ : ∀ x : (sliceExtension P.fullsubcategory).CoGrothendieck,
      (MarkedCurveSections.familyOf (T := x.base)
        ((b₁.app ⟨op x.base⟩).toFunctor.obj x.fiber)).space.left.obj ≅
        yoneda.obj x.fiber.1.fiber.obj.of.obj.curve.total,
    ∀ x, (τ x).hom = (MarkedCurveSections.familyHom
        ((w.inv.as.app ⟨op x.base⟩).toNatTrans.app x.fiber)).left.hom ≫ (τ₀ x).hom := by
  have hcomp : ∀ x : (sliceExtension P.fullsubcategory).CoGrothendieck,
      (w.inv.as.app ⟨op x.base⟩).toNatTrans.app x.fiber ≫
          (w.hom.as.app ⟨op x.base⟩).toNatTrans.app x.fiber = 𝟙 _ ∧
      (w.hom.as.app ⟨op x.base⟩).toNatTrans.app x.fiber ≫
          (w.inv.as.app ⟨op x.base⟩).toNatTrans.app x.fiber = 𝟙 _ := by
    intro x
    constructor
    · have h := congrArg
        (fun τ : b₁ ⟶ b₁ => (τ.as.app ⟨op x.base⟩).toNatTrans.app x.fiber)
        (Iso.inv_hom_id w)
      exact h
    · have h := congrArg
        (fun τ : b₀ ⟶ b₀ => (τ.as.app ⟨op x.base⟩).toNatTrans.app x.fiber)
        (Iso.hom_inv_id w)
      exact h
  have hid : ∀ {T : Scheme.{0}} (X : MarkedCurveSections.Family n T),
      (MarkedCurveSections.familyHom (𝟙 X)).left.hom = 𝟙 _ := by
    intro T X
    rw [familyHom_id]
    rfl
  refine ⟨fun x => ⟨(MarkedCurveSections.familyHom
        ((w.inv.as.app ⟨op x.base⟩).toNatTrans.app x.fiber)).left.hom ≫ (τ₀ x).hom,
      (τ₀ x).inv ≫ (MarkedCurveSections.familyHom
        ((w.hom.as.app ⟨op x.base⟩).toNatTrans.app x.fiber)).left.hom, ?_, ?_⟩,
    fun x => rfl⟩
  · simp only [Category.assoc, Iso.hom_inv_id_assoc,
      ← familyHom_comp_left_hom, (hcomp x).1, hid]
  · rw [Category.assoc (τ₀ x).inv _ _,
      ← Category.assoc ((MarkedCurveSections.familyHom
        ((w.hom.as.app ⟨op x.base⟩).toNatTrans.app x.fiber)).left.hom)
        ((MarkedCurveSections.familyHom
          ((w.inv.as.app ⟨op x.base⟩).toNatTrans.app x.fiber)).left.hom) (τ₀ x).hom,
      ← familyHom_comp_left_hom, (hcomp x).2, hid, Category.id_comp, (τ₀ x).inv_hom_id]

/-- The transported identification of a classified family with its curve is natural in the
test category, lies over the base, and carries the markings to those of the curve. -/
theorem verticalRelativeTauCompat {S Y : Scheme.{0}} {sY : Y ⟶ S} {n : ℕ}
    (P : (markedMapSlicePseudofunctor sY n).ObjectProperty) [P.IsClosedUnderMapObj]
    {b₀ b₁ : sliceExtension P.fullsubcategory ⟶ markedCurveStack n}
    (w : b₀ ≅ b₁)
    (τ₀ : ∀ x : (sliceExtension P.fullsubcategory).CoGrothendieck,
      (MarkedCurveSections.familyOf (T := x.base)
        ((b₀.app ⟨op x.base⟩).toFunctor.obj x.fiber)).space.left.obj ≅
        yoneda.obj x.fiber.1.fiber.obj.of.obj.curve.total)
    (hτ₀ : ∀ (x y : (sliceExtension P.fullsubcategory).CoGrothendieck) (f : x ⟶ y),
      markedCurveTotalMap ((Pseudofunctor.CoGrothendieck.map b₀).map f) ≫ (τ₀ y).hom =
        (τ₀ x).hom ≫ yoneda.map (markedMapTotalCurveMap P
          ((sliceExtensionTotalComparison P.fullsubcategory).map f)))
    (hb₀ : ∀ x : (sliceExtension P.fullsubcategory).CoGrothendieck,
      (τ₀ x).hom ≫ yoneda.map
          (x.fiber.1.fiber.obj.of.obj.curve.toBase ≫ eqToHom x.fiber.2) =
        (MarkedCurveSections.familyOf (T := x.base)
          ((b₀.app ⟨op x.base⟩).toFunctor.obj x.fiber)).space.hom.hom)
    (hm₀ : ∀ (x : (sliceExtension P.fullsubcategory).CoGrothendieck) (i : Fin n),
      yoneda.map (eqToHom x.fiber.2) ≫
          ((MarkedCurveSections.familyOf (T := x.base)
            ((b₀.app ⟨op x.base⟩).toFunctor.obj x.fiber)).marking i).hom ≫ (τ₀ x).hom =
        yoneda.map (x.fiber.1.fiber.obj.of.obj.curve.marking i))
    (τ : ∀ x : (sliceExtension P.fullsubcategory).CoGrothendieck,
      (MarkedCurveSections.familyOf (T := x.base)
        ((b₁.app ⟨op x.base⟩).toFunctor.obj x.fiber)).space.left.obj ≅
        yoneda.obj x.fiber.1.fiber.obj.of.obj.curve.total)
    (hτhom : ∀ x, (τ x).hom = (MarkedCurveSections.familyHom
        ((w.inv.as.app ⟨op x.base⟩).toNatTrans.app x.fiber)).left.hom ≫ (τ₀ x).hom) :
    (∀ (x y : (sliceExtension P.fullsubcategory).CoGrothendieck) (f : x ⟶ y),
      markedCurveTotalMap ((Pseudofunctor.CoGrothendieck.map b₁).map f) ≫ (τ y).hom =
        (τ x).hom ≫ yoneda.map (markedMapTotalCurveMap P
          ((sliceExtensionTotalComparison P.fullsubcategory).map f))) ∧
    (∀ x : (sliceExtension P.fullsubcategory).CoGrothendieck,
      (τ x).hom ≫ yoneda.map
          (x.fiber.1.fiber.obj.of.obj.curve.toBase ≫ eqToHom x.fiber.2) =
        (MarkedCurveSections.familyOf (T := x.base)
          ((b₁.app ⟨op x.base⟩).toFunctor.obj x.fiber)).space.hom.hom) ∧
    (∀ (x : (sliceExtension P.fullsubcategory).CoGrothendieck) (i : Fin n),
      yoneda.map (eqToHom x.fiber.2) ≫
          ((MarkedCurveSections.familyOf (T := x.base)
            ((b₁.app ⟨op x.base⟩).toFunctor.obj x.fiber)).marking i).hom ≫ (τ x).hom =
        yoneda.map (x.fiber.1.fiber.obj.of.obj.curve.marking i)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x y f
    rw [hτhom y, hτhom x, ← Category.assoc, markedCurveTotalMap_cell w.inv f,
      Category.assoc, hτ₀ x y f, ← Category.assoc]
  · intro x
    rw [hτhom x, Category.assoc, hb₀ x]
    exact congrArg (fun φ => φ.hom) (Over.w (MarkedCurveSections.familyHom
      ((w.inv.as.app ⟨op x.base⟩).toNatTrans.app x.fiber)))
  · intro x i
    rw [hτhom x,
      show ((MarkedCurveSections.familyOf (T := x.base)
            ((b₁.app ⟨op x.base⟩).toFunctor.obj x.fiber)).marking i).hom ≫
            ((MarkedCurveSections.familyHom
              ((w.inv.as.app ⟨op x.base⟩).toNatTrans.app x.fiber)).left.hom ≫ (τ₀ x).hom) =
          (((MarkedCurveSections.familyOf (T := x.base)
            ((b₁.app ⟨op x.base⟩).toFunctor.obj x.fiber)).marking i).hom ≫
            (MarkedCurveSections.familyHom
              ((w.inv.as.app ⟨op x.base⟩).toNatTrans.app x.fiber)).left.hom) ≫ (τ₀ x).hom from
        (Category.assoc _ _ _).symm,
      familyHom_marking_hom ((w.inv.as.app ⟨op x.base⟩).toNatTrans.app x.fiber) i]
    exact hm₀ x i

/-- A classifier from a slice extension whose restriction along a slice inclusion is the
forgetful classifier identifies each classified family with the curve of the marked map,
naturally, over the base and with the same markings. -/
theorem verticalRelativeClassifierTau {S Y : Scheme.{0}} {sY : Y ⟶ S} {n : ℕ}
    (P : (markedMapSlicePseudofunctor sY n).ObjectProperty) [P.IsClosedUnderMapObj]
    (p₀ : P.fullsubcategory ⟶ prestableCurveStack n S)
    (mp : liftStrongTrans.{1} p₀ ≫ markedCurveStackLiftToFamilies n S ≅ forgetfulMorphismOn P)
    {iM : P.fullsubcategory ⟶
      (Over.forget S).op.toPseudofunctor.comp (sliceExtension P.fullsubcategory)}
    (hiM : IsSliceInclusion.{1, 0, 0, 1} P.fullsubcategory iM)
    {b' : sliceExtension P.fullsubcategory ⟶ markedCurveStack n}
    (hb' : Nonempty ((iM ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft b') ≅ p₀)) :
    ∃ τ : ∀ x : (sliceExtension P.fullsubcategory).CoGrothendieck,
      (MarkedCurveSections.familyOf (T := x.base)
        ((b'.app ⟨op x.base⟩).toFunctor.obj x.fiber)).space.left.obj ≅
        yoneda.obj x.fiber.1.fiber.obj.of.obj.curve.total,
    (∀ (x y : (sliceExtension P.fullsubcategory).CoGrothendieck) (f : x ⟶ y),
      markedCurveTotalMap ((Pseudofunctor.CoGrothendieck.map b').map f) ≫ (τ y).hom =
        (τ x).hom ≫ yoneda.map (markedMapTotalCurveMap P
          ((sliceExtensionTotalComparison P.fullsubcategory).map f))) ∧
    (∀ x : (sliceExtension P.fullsubcategory).CoGrothendieck,
      (τ x).hom ≫ yoneda.map
          (x.fiber.1.fiber.obj.of.obj.curve.toBase ≫ eqToHom x.fiber.2) =
        (MarkedCurveSections.familyOf (T := x.base)
          ((b'.app ⟨op x.base⟩).toFunctor.obj x.fiber)).space.hom.hom) ∧
    (∀ (x : (sliceExtension P.fullsubcategory).CoGrothendieck) (i : Fin n),
      yoneda.map (eqToHom x.fiber.2) ≫
          ((MarkedCurveSections.familyOf (T := x.base)
            ((b'.app ⟨op x.base⟩).toFunctor.obj x.fiber)).marking i).hom ≫ (τ x).hom =
        yoneda.map (x.fiber.1.fiber.obj.of.obj.curve.marking i)) := by
  obtain ⟨iB, hiB⟩ := exists_isSliceInclusion (prestableCurveStack n S)
  obtain ⟨iC, hiC⟩ := exists_isSliceInclusion ((universalPrestableCurve.{0} n).over S)
  obtain ⟨b, ⟨ib⟩⟩ := exists_extension_of_sliceInclusion (V := markedCurveStack n)
    (markedCurveStack_isGroupoid n) hiB (𝟙 (prestableCurveStack n S))
  have hBG : ∀ V : (Over S)ᵒᵖ, IsGroupoid ((prestableCurveStack n S).obj ⟨V⟩) :=
    fun V => markedCurveStack_isGroupoid n (op V.unop.left)
  obtain ⟨ip⟩ := sliceInclusion_mapIso p₀ hiM hiB
  obtain ⟨iq⟩ := sliceInclusion_mapIso
    ((universalPrestableCurve.{0} n).projectionOver S) hiC hiB
  obtain ⟨hM₀, hB₀, hC₀, εp, εq, c₁, e, τ', hεp, hεq, hb₁, hc₁, h1, h2, h3, hv⟩ :=
    exists_family_target_values P p₀ mp hBG hiM hiB hiC (sliceExtensionMap p₀)
      (sliceExtensionMap ((universalPrestableCurve.{0} n).projectionOver S)) ip iq b ib
  obtain ⟨hb'⟩ := hb'
  obtain ⟨hcomp⟩ := verticalRelativeWhiskerLeftComp (sliceExtensionMap p₀) b
  have hw : Nonempty (sliceExtensionMap p₀ ≫ b ≅ b') := by
    apply nonempty_iso_of_sliceInclusion_restriction hiM
    refine ⟨Bicategory.whiskerLeftIso iM hcomp ≪≫
      (Bicategory.associator iM _ _).symm ≪≫
      Bicategory.whiskerRightIso ip _ ≪≫
      Bicategory.associator p₀ iB _ ≪≫
      Bicategory.whiskerLeftIso p₀ ib ≪≫
      Bicategory.rightUnitor p₀ ≪≫ hb'.symm⟩
  obtain ⟨w⟩ := hw
  obtain ⟨τ, hτhom⟩ := verticalRelativeTauIso P w τ'
  exact ⟨τ, verticalRelativeTauCompat P w τ' h1 h2 h3 τ hτhom⟩

/-- The identification of a classified family with its curve for a classifier extending
the relative forgetful morphism. -/
theorem verticalRelativeTauOfForgetful {S Y : Scheme.{0}} (sY : Y ⟶ S) (n : ℕ)
    [(stableMapObjectProperty sY n).IsClosedUnderMapObj]
    (p₀ : (stableMapObjectProperty sY n).fullsubcategory ⟶ prestableCurveStack n S)
    (mp : liftStrongTrans.{1} p₀ ≫ markedCurveStackLiftToFamilies n S ≅ forgetfulMorphism sY n)
    {iM : (stableMapObjectProperty sY n).fullsubcategory ⟶
      (Over.forget S).op.toPseudofunctor.comp (sliceExtension (stableMapObjectProperty sY n).fullsubcategory)}
    (hiM : IsSliceInclusion.{1, 0, 0, 1} (stableMapObjectProperty sY n).fullsubcategory iM)
    {b' : sliceExtension (stableMapObjectProperty sY n).fullsubcategory ⟶ markedCurveStack n}
    (hb' : Nonempty ((iM ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft b') ≅ p₀)) :
    ∃ τ : ∀ x : (sliceExtension (stableMapObjectProperty sY n).fullsubcategory).CoGrothendieck,
      (MarkedCurveSections.familyOf (T := x.base)
        ((b'.app ⟨op x.base⟩).toFunctor.obj x.fiber)).space.left.obj ≅
        yoneda.obj x.fiber.1.fiber.obj.of.obj.curve.total,
    (∀ (x y : (sliceExtension (stableMapObjectProperty sY n).fullsubcategory).CoGrothendieck) (f : x ⟶ y),
      markedCurveTotalMap ((Pseudofunctor.CoGrothendieck.map b').map f) ≫ (τ y).hom =
        (τ x).hom ≫ yoneda.map (markedMapTotalCurveMap (stableMapObjectProperty sY n)
          ((sliceExtensionTotalComparison (stableMapObjectProperty sY n).fullsubcategory).map f))) ∧
    (∀ x : (sliceExtension (stableMapObjectProperty sY n).fullsubcategory).CoGrothendieck,
      (τ x).hom ≫ yoneda.map
          (x.fiber.1.fiber.obj.of.obj.curve.toBase ≫ eqToHom x.fiber.2) =
        (MarkedCurveSections.familyOf (T := x.base)
          ((b'.app ⟨op x.base⟩).toFunctor.obj x.fiber)).space.hom.hom) ∧
    (∀ (x : (sliceExtension (stableMapObjectProperty sY n).fullsubcategory).CoGrothendieck) (i : Fin n),
      yoneda.map (eqToHom x.fiber.2) ≫
          ((MarkedCurveSections.familyOf (T := x.base)
            ((b'.app ⟨op x.base⟩).toFunctor.obj x.fiber)).marking i).hom ≫ (τ x).hom =
        yoneda.map (x.fiber.1.fiber.obj.of.obj.curve.marking i)) :=
  verticalRelativeClassifierTau (stableMapObjectProperty sY n) p₀ mp hiM hb'

/-- The identification of a classified family with its curve for a classifier extending
the degree forgetful morphism. -/
theorem verticalRelativeTauOfDegree (V : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint V.over))
    (p₀ : (degreeStableMapProperty V n β).fullsubcategory ⟶
      prestableCurveStack n (Spec (CommRingCat.of ℂ)))
    (mp : liftStrongTrans.{1} p₀ ≫
        markedCurveStackLiftToFamilies n (Spec (CommRingCat.of ℂ)) ≅
        degreeForgetfulMorphism V n β)
    {iM : (degreeStableMapProperty V n β).fullsubcategory ⟶
      (Over.forget (Spec (CommRingCat.of ℂ))).op.toPseudofunctor.comp
        (sliceExtension (degreeStableMapProperty V n β).fullsubcategory)}
    (hiM : IsSliceInclusion.{1, 0, 0, 1} (degreeStableMapProperty V n β).fullsubcategory iM)
    {b' : (sliceExtension (degreeStableMapProperty V n β).fullsubcategory) ⟶ markedCurveStack n}
    (hb' : Nonempty ((iM ≫
        (Over.forget (Spec (CommRingCat.of ℂ))).op.toPseudofunctor.whiskerLeft b') ≅ p₀)) :
    ∃ τ : ∀ x : (sliceExtension (degreeStableMapProperty V n β).fullsubcategory).CoGrothendieck,
      (MarkedCurveSections.familyOf (T := x.base)
        ((b'.app ⟨op x.base⟩).toFunctor.obj x.fiber)).space.left.obj ≅
        yoneda.obj x.fiber.1.fiber.obj.of.obj.curve.total,
    (∀ (x y : (sliceExtension (degreeStableMapProperty V n β).fullsubcategory).CoGrothendieck) (f : x ⟶ y),
      markedCurveTotalMap ((Pseudofunctor.CoGrothendieck.map b').map f) ≫ (τ y).hom =
        (τ x).hom ≫ yoneda.map (markedMapTotalCurveMap (degreeStableMapProperty V n β)
          ((sliceExtensionTotalComparison (degreeStableMapProperty V n β).fullsubcategory).map f))) ∧
    (∀ x : (sliceExtension (degreeStableMapProperty V n β).fullsubcategory).CoGrothendieck,
      (τ x).hom ≫ yoneda.map
          (x.fiber.1.fiber.obj.of.obj.curve.toBase ≫ eqToHom x.fiber.2) =
        (MarkedCurveSections.familyOf (T := x.base)
          ((b'.app ⟨op x.base⟩).toFunctor.obj x.fiber)).space.hom.hom) ∧
    (∀ (x : (sliceExtension (degreeStableMapProperty V n β).fullsubcategory).CoGrothendieck) (i : Fin n),
      yoneda.map (eqToHom x.fiber.2) ≫
          ((MarkedCurveSections.familyOf (T := x.base)
            ((b'.app ⟨op x.base⟩).toFunctor.obj x.fiber)).marking i).hom ≫ (τ x).hom =
        yoneda.map (x.fiber.1.fiber.obj.of.obj.curve.marking i)) := by
  haveI : (degreeStableMapProperty V n β).IsClosedUnderMapObj :=
    degreeStableMapProperty_isClosed V n β
  exact verticalRelativeClassifierTau (degreeStableMapProperty V n β) p₀ mp hiM hb'

/-- The natural isomorphism of total curves for a family over a common stack, from the
vertical comparison. -/
theorem verticalRelativeCurveIso {S B Y : Scheme.{0}} (p : Y ⟶ B) (b : B ⟶ S) (n : ℕ)
    (m : Fin n) (D : (markedMapSlicePseudofunctor (p ≫ b) n).ObjectProperty)
    [D.IsClosedUnderMapObj] [(stableMapObjectProperty p n).IsClosedUnderMapObj]
    [(stableMapObjectProperty (p ≫ b) n).IsClosedUnderMapObj] {C : SchPseudofunctor.{0}}
    (Φ : C ⟶ sliceExtension (stableMapObjectProperty p n).fullsubcategory)
    (q : C ⟶ sliceExtension D.fullsubcategory)
    (hcell : Nonempty (q ≫ sliceExtensionMap D.ι ≅
      (Φ ≫ (verticalStableMapComparison p b n m).choose) ≫
        sliceExtensionMap (stableMapObjectProperty (p ≫ b) n).ι)) :
    ∃ (hx : ∀ x, ((Pseudofunctor.CoGrothendieck.map Φ ⋙ sliceExtensionTotalComparison (stableMapObjectProperty p n).fullsubcategory).obj x).base.left = x.base) (hz : ∀ x, ((Pseudofunctor.CoGrothendieck.map q ⋙ sliceExtensionTotalComparison D.fullsubcategory).obj x).base.left = x.base)
      (κ : ∀ x, ((Pseudofunctor.CoGrothendieck.map Φ ⋙ sliceExtensionTotalComparison (stableMapObjectProperty p n).fullsubcategory).obj x).fiber.obj.of.obj.curve.total ≅ ((Pseudofunctor.CoGrothendieck.map q ⋙ sliceExtensionTotalComparison D.fullsubcategory).obj x).fiber.obj.of.obj.curve.total),
      MarkedMapTotalCurveNatural (stableMapObjectProperty p n) D (Pseudofunctor.CoGrothendieck.map Φ ⋙ sliceExtensionTotalComparison (stableMapObjectProperty p n).fullsubcategory) (Pseudofunctor.CoGrothendieck.map q ⋙ sliceExtensionTotalComparison D.fullsubcategory) κ ∧ ∀ x,
      let ξ := ((Pseudofunctor.CoGrothendieck.map q ⋙ sliceExtensionTotalComparison D.fullsubcategory).obj x).fiber.obj.of.obj
      let ζ := ((Pseudofunctor.CoGrothendieck.map Φ ⋙ sliceExtensionTotalComparison (stableMapObjectProperty p n).fullsubcategory).obj x).fiber.obj.of.obj
      let d := eqToHom ((hx x).trans (hz x).symm)
      (κ x).hom ≫ ξ.curve.toBase = ζ.curve.toBase ≫ d ∧
      (∀ i, ζ.curve.marking i ≫ (κ x).hom = d ≫ ξ.curve.marking i) ∧
      (κ x).hom ≫ ξ.map ≫ pullback.fst (p ≫ b) ((Pseudofunctor.CoGrothendieck.map q ⋙ sliceExtensionTotalComparison D.fullsubcategory).obj x).base.hom =
        ζ.map ≫ pullback.fst p ((Pseudofunctor.CoGrothendieck.map Φ ⋙ sliceExtensionTotalComparison (stableMapObjectProperty p n).fullsubcategory).obj x).base.hom :=
  verticalFamilyCurveIso p b n m D Φ q hcell

/-- Transport a comparison of composites along a heterogeneous equality of the first
factors. -/
theorem verticalRelativeHeqComp {C X Y Z : SchPseudofunctor.{0}} {Ψ₂ q' : C ⟶ X}
    (heq : HEq q' Ψ₂) {b₂ : X ⟶ Y} {Ψ₁ : C ⟶ Z} {b₁ : Z ⟶ Y}
    (w : Ψ₁ ≫ b₁ ≅ Ψ₂ ≫ b₂) :
    Nonempty ((q' ≫ b₂ : C ⟶ Y) ≅ Ψ₁ ≫ b₁) := by
  have hqq : q' = Ψ₂ := eq_of_heq heq
  rw [hqq]
  exact ⟨w.symm⟩

set_option backward.isDefEq.respectTransparency true in
/-- The comparison of the absolute and relative classifiers over a common stack, from the
identifications of both classified families with their curves and the natural isomorphism
of total curves. -/
theorem verticalRelativeComparisonOfTau {B : Scheme.{0}} (b₀ : B ⟶ Spec (CommRingCat.of ℂ))
    (Yb : Over B) (d : ℕ) [IsIntegral Yb.left] [IsProjective (Yb.hom ≫ b₀)]
    [SmoothOfRelativeDimension d (Yb.hom ≫ b₀)] (N : StackOver (Spec (CommRingCat.of ℂ))) :
    let V : SmoothProjectiveComplexVariety :=
      { scheme := Yb.left
        structureMap := Yb.hom ≫ b₀
        smooth := SmoothOfRelativeDimension.smooth d _ }
    ∀ (n : ℕ) (_m : Fin n)
      (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint V.over)),
        let D := degreeStableMapProperty V n β
        letI hd : D.IsClosedUnderMapObj := degreeStableMapProperty_isClosed V n β
        let Q := stableMapObjectProperty V.structureMap n
        letI : Q.IsClosedUnderMapObj := stableMapObjectProperty_isClosed V.structureMap n
        ∀ Φ : N.X.toSchPseudofunctor ⟶ sliceExtension (stableMapSlicePseudofunctor Yb.hom n),
          let α := (verticalStableMapComparison Yb.hom b₀ n _m).choose
          ∀ (q : N.X.toSchPseudofunctor ⟶ sliceExtension D.fullsubcategory),
            Nonempty (((show N.X.toSchPseudofunctor ⟶ sliceExtension D.fullsubcategory from
              q) ≫ sliceExtensionMap D.ι) ≅ (Φ ≫ α) ≫ sliceExtensionMap Q.ι) →
            ∀ (q' : N.X.toSchPseudofunctor ⟶ (sliceExtension D.fullsubcategory)), HEq q' q →
            let S := Spec (CommRingCat.of ℂ)
            let abs := (Over.forget S).op.toPseudofunctor
            ∀ (g : (sliceExtension D.fullsubcategory) ⟶ markedCurveStack n)
              (j : D.fullsubcategory ⟶ abs.comp (sliceExtension D.fullsubcategory)),
              IsSliceInclusion.{1, 0, 0, 1} D.fullsubcategory j →
              Nonempty (liftStrongTrans.{1} (j ≫ abs.whiskerLeft g) ≫
                markedCurveStackLiftToFamilies n S ≅ degreeForgetfulMorphism V n β) →
    let R := stableMapSlicePseudofunctor Yb.hom n
    let res := (Over.forget B).op.toPseudofunctor
    ∀ (f : sliceExtension R ⟶ markedCurveStack n)
      (jR : R ⟶ res.comp (sliceExtension R)),
      IsSliceInclusion.{1, 0, 0, 1} R jR →
      Nonempty (liftStrongTrans.{1} (jR ≫ res.whiskerLeft f) ≫
        markedCurveStackLiftToFamilies n B ≅ forgetfulMorphism Yb.hom n) →
      Nonempty ((q' ≫ g : N.X.toSchPseudofunctor ⟶ markedCurveStack n) ≅ Φ ≫ f) := by
  dsimp only
  intro n m β Φ q hcell q' heq g j hj hg f jR hjR hfR
  obtain ⟨hfR⟩ := hfR
  haveI : (stableMapObjectProperty Yb.hom n).IsClosedUnderMapObj :=
    stableMapObjectProperty_isClosed Yb.hom n
  obtain ⟨τR, hτR, hbR, hmR⟩ := verticalRelativeTauOfForgetful Yb.hom n
    (jR ≫ (Over.forget B).op.toPseudofunctor.whiskerLeft f) hfR hjR ⟨Iso.refl _⟩
  obtain ⟨hgiso⟩ := hg
  obtain ⟨τA, hτA, hbA, hmA⟩ := verticalRelativeTauOfDegree _ n β (iM := j) (b' := g)
    (j ≫ (Over.forget (Spec (CommRingCat.of ℂ))).op.toPseudofunctor.whiskerLeft g)
    hgiso hj ⟨Iso.refl _⟩
  haveI := degreeStableMapProperty_isClosed _ n β
  haveI : (stableMapObjectProperty (Yb.hom ≫ b₀) n).IsClosedUnderMapObj :=
    stableMapObjectProperty_isClosed _ _
  obtain ⟨hx, hz, κ, hκ, hκrest⟩ :=
    verticalRelativeCurveIso Yb.hom b₀ n m _ Φ q hcell
  obtain ⟨w, -⟩ := exists_familyCurve_iso (stableMapObjectProperty Yb.hom n) _ f g
    τR hτR hbR hmR τA hτA hbA hmA Φ q hx hz κ hκ
    (fun x => (hκrest x).1) (fun x i => (hκrest x).2.1 i)
  exact verticalRelativeHeqComp heq w

end HodgeAtoms
