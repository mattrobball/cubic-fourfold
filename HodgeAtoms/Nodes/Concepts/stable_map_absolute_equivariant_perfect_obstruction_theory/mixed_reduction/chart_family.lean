module

import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.chart_reassoc
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.is_mixed_stable_map_target_map
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.section_family.curve
public import StacksFrontier.CategoryTheory.TwoFibreProduct.CategoricalPullbackSquareDiagonal
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_public.ofSlice
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.stable_map_obstruction_complex_with
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.section_family.curve.api
import HodgeAtoms.Nodes.Concepts.is_mixed_stable_map_target_map.low_degree
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.restriction_product
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products.lift_app_squareComparison
import HodgeAtoms.Nodes.Concepts.is_mixed_stable_map_target_map.two_families_low_degree
import HodgeAtoms.Nodes.Concepts.is_mixed_stable_map_target_map.values
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.is_representable_with_fst
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.dm_of_closed_immersion
import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack.hom_schemeStack_eq_of_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square.geometry.hom_compatibility.family_curve_iso
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.restriction_product
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.child3
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_common_refinement
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square.geometry.hom_compatibility.universal_curve_product
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.cube_geometry
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.universal_stable_map_target_absolute_lift.low_degree
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.chart_classifier
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.common_section
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.chart_values.api
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.section_family.low_degree
public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry MonoidalCategory
open TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open Stacks.CategoryTheory.Limits.CategoricalPullback (squareComparison)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

attribute [local instance] _root_.Child1

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

local notation "S₀" => Spec (CommRingCat.of ℂ)
local notation "Mod[" X "]" => HodgeAtoms.Stack.DifferentialStackModules X
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g
local notation "fib[" f "," b "]" => Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app f b)
local notation "cell[" e "," b "]" => Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp e b)

open scoped MonObj
open Pseudofunctor.CoGrothendieck (map)
open CartesianMonoidalCategory
set_option cleanup.letToHave false

/-- The comparison of families supplies a map of the pointed curves and
a map to the product target, with all three projection equations. -/
theorem mixedChartFamilyIso (X : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint X.over))
    {U Q : Over S₀} (Y : Over Q.left) (cover : U ⊗ X.over ⟶ (Over.map Q.hom).obj Y)
    [(degreeStableMapProperty X n β).IsClosedUnderMapObj]
    [(stableMapObjectProperty Y.hom n).IsClosedUnderMapObj]
    {C Z : SchPseudofunctor.{0}} (q : C ⟶ Z)
    (Φ : Z ⟶ sliceExtension (stableMapSlicePseudofunctor Y.hom n))
    (p : C ⟶ sliceExtension (degreeStableMapProperty X n β).fullsubcategory)
    (u : ∀ x : C.CoGrothendieck, x.base ⟶ U.left)
    (hcomp : mixedSectionCurveComparison X n β Q.hom U Y cover q u p Φ)
    (b₁ : sliceExtension (stableMapSlicePseudofunctor Y.hom n) ⟶ markedCurveStack n)
    (b₂ : sliceExtension (degreeStableMapProperty X n β).fullsubcategory ⟶ markedCurveStack n)
    (τ₁ : ∀ x : (sliceExtension (stableMapSlicePseudofunctor Y.hom n)).CoGrothendieck,
      (MarkedCurveSections.familyOf (T := x.base)
        (fib[b₁,⟨op x.base⟩].obj x.fiber)).space.left.obj ≅
        yoneda.obj x.fiber.1.fiber.obj.of.obj.curve.total)
    (hτ₁ : ∀ (x y : (sliceExtension (stableMapSlicePseudofunctor Y.hom n)).CoGrothendieck) (f : x ⟶ y),
      markedCurveTotalMap ((Pseudofunctor.CoGrothendieck.map b₁).map f) ≫ (τ₁ y).hom =
        (τ₁ x).hom ≫ yoneda.map (markedMapTotalCurveMap (stableMapObjectProperty Y.hom n)
          ((sliceExtensionTotalComparison (stableMapSlicePseudofunctor Y.hom n)).map f)))
    (hb₁ : ∀ x : (sliceExtension (stableMapSlicePseudofunctor Y.hom n)).CoGrothendieck,
      (τ₁ x).hom ≫ yoneda.map (x.fiber.1.fiber.obj.of.obj.curve.toBase ≫ eqToHom x.fiber.2) =
        (MarkedCurveSections.familyOf (T := x.base)
          (fib[b₁,⟨op x.base⟩].obj x.fiber)).space.hom.hom)
    (hm₁ : ∀ (x : (sliceExtension (stableMapSlicePseudofunctor Y.hom n)).CoGrothendieck) (i : Fin n),
      yoneda.map (eqToHom x.fiber.2) ≫ ((MarkedCurveSections.familyOf (T := x.base)
          (fib[b₁,⟨op x.base⟩].obj x.fiber)).marking i).hom ≫ (τ₁ x).hom =
        yoneda.map (x.fiber.1.fiber.obj.of.obj.curve.marking i))
    (τ₂ : ∀ x : (sliceExtension (degreeStableMapProperty X n β).fullsubcategory).CoGrothendieck,
      (MarkedCurveSections.familyOf (T := x.base)
        (fib[b₂,⟨op x.base⟩].obj x.fiber)).space.left.obj ≅
        yoneda.obj x.fiber.1.fiber.obj.of.obj.curve.total)
    (hτ₂ : ∀ (x y : (sliceExtension (degreeStableMapProperty X n β).fullsubcategory).CoGrothendieck) (f : x ⟶ y),
      markedCurveTotalMap ((Pseudofunctor.CoGrothendieck.map b₂).map f) ≫ (τ₂ y).hom =
        (τ₂ x).hom ≫ yoneda.map (markedMapTotalCurveMap (degreeStableMapProperty X n β)
          ((sliceExtensionTotalComparison (degreeStableMapProperty X n β).fullsubcategory).map f)))
    (hb₂ : ∀ x : (sliceExtension (degreeStableMapProperty X n β).fullsubcategory).CoGrothendieck,
      (τ₂ x).hom ≫ yoneda.map (x.fiber.1.fiber.obj.of.obj.curve.toBase ≫ eqToHom x.fiber.2) =
        (MarkedCurveSections.familyOf (T := x.base)
          (fib[b₂,⟨op x.base⟩].obj x.fiber)).space.hom.hom)
    (hm₂ : ∀ (x : (sliceExtension (degreeStableMapProperty X n β).fullsubcategory).CoGrothendieck) (i : Fin n),
      yoneda.map (eqToHom x.fiber.2) ≫ ((MarkedCurveSections.familyOf (T := x.base)
          (fib[b₂,⟨op x.base⟩].obj x.fiber)).marking i).hom ≫ (τ₂ x).hom =
        yoneda.map (x.fiber.1.fiber.obj.of.obj.curve.marking i)) :
    let ξ := fun x => ((map p).obj x).fiber.1.fiber.obj.of.obj
    let ζ := fun x => ((map (q ≫ Φ)).obj x).fiber.1.fiber.obj.of.obj
    ∃ (w : (q ≫ Φ) ≫ b₁ ≅ p ≫ b₂)
      (κ : ∀ x, (ζ x).curve.total ⟶ (ξ x).curve.total)
      (j : ∀ x, (ξ x).curve.total ⟶ (U ⊗ X.over).left),
      (∀ x : C.CoGrothendieck,
        (MarkedCurveSections.familyHom (T := x.base) (cellAt w.hom ⟨op x.base⟩ x.fiber)).left.hom ≫
          (τ₂ ((map p).obj x)).hom = (τ₁ ((map (q ≫ Φ)).obj x)).hom ≫ yoneda.map (κ x)) ∧
      (∀ x, j x ≫ (fst U X.over).left = (ξ x).curve.toBase ≫ eqToHom ((map p).obj x).fiber.2 ≫ u x) ∧
      (∀ x, j x ≫ (snd U X.over).left = (ξ x).map ≫ pullback.fst X.structureMap ((map p).obj x).fiber.1.base.hom) ∧
      (∀ x, (ζ x).map ≫ pullback.fst Y.hom ((map (q ≫ Φ)).obj x).fiber.1.base.hom =
        κ x ≫ j x ≫ cover.left) := by
  obtain ⟨h₁,h₃,κ,hκ,hx⟩ := hcomp.exists_curve_iso
  obtain ⟨w,hw⟩ := exists_familyCurve_iso (stableMapObjectProperty Y.hom n)
    (degreeStableMapProperty X n β) b₁ b₂ τ₁ hτ₁ hb₁ hm₁ τ₂ hτ₂ hb₂ hm₂
    (q ≫ Φ) p h₃ h₁ κ hκ (fun x => (hx x).1) (fun x => (hx x).2.1)
  choose j hjr hjs hjt using fun x => (hx x).2.2
  exact ⟨w, fun x => (κ x).hom, j, fun x => hw x.base x.fiber, hjr, hjs, hjt⟩

end HodgeAtoms
