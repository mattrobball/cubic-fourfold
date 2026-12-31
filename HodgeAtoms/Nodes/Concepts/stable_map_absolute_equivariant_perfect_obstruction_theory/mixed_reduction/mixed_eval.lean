module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.is_mixed_stable_map_target_map.point_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square.geometry.hom_compatibility.map_on_family
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.effective_descent.cgMap_iota_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square.geometry.hom_compatibility.test_map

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

/-- Transport of a section through a change of representative of the
mixed map preserves its evaluation in the associated bundle. -/
theorem mixedFamilyEvaluationFace {B Y : Scheme.{0}} {sY : Y ⟶ B} {n : ℕ}
    (P : (markedMapSlicePseudofunctor sY n).ObjectProperty) [P.IsClosedUnderMapObj]
    (r : sliceExtension P.fullsubcategory ⟶ markedCurveStack.{0} n)
    (τ : ∀ x : (sliceExtension P.fullsubcategory).CoGrothendieck,
      (familyOf (T := x.base) (fib[r,⟨op x.base⟩].obj x.fiber)).space.left.obj ≅
        yoneda.obj x.fiber.1.fiber.obj.of.obj.curve.total)
    (hτ : ∀ (x y : (sliceExtension P.fullsubcategory).CoGrothendieck) (f : x ⟶ y),
      markedCurveTotalMap ((map r).map f) ≫ (τ y).hom = (τ x).hom ≫
        yoneda.map (markedMapTotalCurveMap P ((sliceExtensionTotalComparison P.fullsubcategory).map f)))
    (T : Scheme.{0}) :
    let V := LocallyDiscrete.mk (op T)
    let M := sliceExtension P.fullsubcategory
    let ev := fun x : M.obj V => (τ ⟨T,x⟩).hom ≫ yoneda.map
      (x.1.fiber.obj.of.obj.map ≫ pullback.fst sY x.1.base.hom)
    ∀ {x y : M.obj V} (f : x ⟶ y) {A D : (markedCurveStack.{0} n).obj V}
      (w : fib[r,V].obj x ⟶ A) (v : fib[r,V].obj y ⟶ D) (l : A ⟶ D)
      (a : (familyOf (T := T) A).space.left.obj ⟶ yoneda.obj Y)
      (b : (familyOf (T := T) D).space.left.obj ⟶ yoneda.obj Y),
      w ≫ l = fib[r,V].map f ≫ v →
      (familyHom (T := T) w).left.hom ≫ a = ev x →
      (familyHom (T := T) v).left.hom ≫ b = ev y →
      (familyHom (T := T) l).left.hom ≫ b = a := by
  intro V M ev x y f A D w v l a b hl ha hb
  let g := (ι M T).map f
  have he : (familyHom (T := T) (fib[r,V].map f)).left.hom ≫ ev y = ev x := by
    have hn := hτ _ _ g
    dsimp only [g, M] at hn
    rw [cgMap_ι_map, markedCurveTotalMap_ι] at hn
    dsimp only [ev]
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hn).trans ?_)
    refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)
    exact (curvePoint_map_naturality P g).symm
  obtain ⟨i, hi, -⟩ := exists_total_iso_of_familyHom (W := T) w
  apply (cancel_epi i.hom).mp
  rw [hi, ← Category.assoc, ← familyHom_comp_left_hom, hl,
    familyHom_comp_left_hom, Category.assoc, hb, he, ha]

end HodgeAtoms.Stack
