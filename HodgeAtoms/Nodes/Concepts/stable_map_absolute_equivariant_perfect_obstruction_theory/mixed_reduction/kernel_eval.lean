module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.is_mixed_stable_map_target_map.point_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square.geometry.hom_compatibility.map_on_family
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.effective_descent.cgMap_iota_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square.geometry.hom_compatibility.test_map

public import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.lift_with_cells
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.mixed_eval
public section
open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack
open MarkedCurveSections
open Pseudofunctor.CoGrothendieck (map ι)
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
local notation "fib[" f "," b "]" => Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app f b)

/-- The comparison with the mixed universal family carries the two lifted
evaluations to the same map into the associated target on the kernel pair. -/
theorem mixedKernelEvaluation {B Y : Scheme.{0}} {sY : Y ⟶ B} {n : ℕ}
    (P : (markedMapSlicePseudofunctor sY n).ObjectProperty) [P.IsClosedUnderMapObj]
    (r : sliceExtension P.fullsubcategory ⟶ markedCurveStack.{0} n)
    (τ : ∀ x : (sliceExtension P.fullsubcategory).CoGrothendieck,
      (familyOf (T := x.base) (fib[r,⟨op x.base⟩].obj x.fiber)).space.left.obj ≅
        yoneda.obj x.fiber.1.fiber.obj.of.obj.curve.total)
    (hτ : ∀ (x y : (sliceExtension P.fullsubcategory).CoGrothendieck) (f : x ⟶ y),
      markedCurveTotalMap ((map r).map f) ≫ (τ y).hom = (τ x).hom ≫
        yoneda.map (markedMapTotalCurveMap P ((sliceExtensionTotalComparison P.fullsubcategory).map f)))
    {C N : SchPseudofunctor.{0}} (q : C ⟶ N) (Φ : N ⟶ sliceExtension P.fullsubcategory)
    (d : C ⟶ markedCurveStack.{0} n) (w : @Iso _ (Pseudofunctor.StrongTrans.homCategory (F := C) (G := markedCurveStack.{0} n)) (q.vcomp (Φ.vcomp r)) d)
    {W : Scheme.{0}} (cover : W ⟶ Y) :
    let A := fun x : C.CoGrothendieck => familyOf (T := x.base) (fib[d,⟨op x.base⟩].obj x.fiber)
    let m := map (q ≫ Φ)
    ∀ (Z : C.CoGrothendieck → Scheme.{0})
      (s : ∀ x, (A x).space.left.obj ⟶ yoneda.obj (Z x))
      (κ : ∀ x, (m.obj x).fiber.1.fiber.obj.of.obj.curve.total ⟶ Z x)
      (j : ∀ x, Z x ⟶ W),
      (∀ x : C.CoGrothendieck, (familyHom (T := x.base) (cellAt w.hom ⟨op x.base⟩ x.fiber)).left.hom ≫ s x =
        (τ (m.obj x)).hom ≫ yoneda.map (κ x)) →
      (∀ x : C.CoGrothendieck, (m.obj x).fiber.1.fiber.obj.of.obj.map ≫
        pullback.fst sY (m.obj x).fiber.1.base.hom = κ x ≫ j x ≫ cover) →
    ∀ (T : Scheme.{0}) (x y : C.obj ⟨op T⟩)
      (f : fib[q,⟨op T⟩].obj x ⟶ fib[q,⟨op T⟩].obj y),
      let a := (⟨T,x⟩ : C.CoGrothendieck)
      let b := (⟨T,y⟩ : C.CoGrothendieck)
      let l := cellAt w.inv ⟨op T⟩ x ≫ fib[Φ ≫ r,⟨op T⟩].map f ≫ cellAt w.hom ⟨op T⟩ y
      (familyHom (T := T) l).left.hom ≫ (s b ≫ yoneda.map (j b)) ≫ yoneda.map cover =
        (s a ≫ yoneda.map (j a)) ≫ yoneda.map cover := by
  intro A m Z s κ j hw hj T x y f a b l
  have he (z : C.CoGrothendieck) :
      (familyHom (T := z.base) (cellAt w.hom ⟨op z.base⟩ z.fiber)).left.hom ≫
          (s z ≫ yoneda.map (j z)) ≫ yoneda.map cover =
        (τ (m.obj z)).hom ≫ yoneda.map ((m.obj z).fiber.1.fiber.obj.of.obj.map ≫
          pullback.fst sY (m.obj z).fiber.1.base.hom) := by
    rw [← Category.assoc, ← Category.assoc, hw, hj]
    simp only [Category.assoc, yoneda.map_comp]
  refine mixedFamilyEvaluationFace P r τ hτ T (fib[Φ,⟨op T⟩].map f)
    (cellAt w.hom ⟨op T⟩ x) (cellAt w.hom ⟨op T⟩ y) l _ _ ?_ (he a) (he b)
  have hi : cellAt w.hom ⟨op T⟩ x ≫ cellAt w.inv ⟨op T⟩ x = 𝟙 _ :=
    congrArg (fun e => cellAt e ⟨op T⟩ x) w.hom_inv_id
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) hi).trans (Category.id_comp _))

end HodgeAtoms.Stack
