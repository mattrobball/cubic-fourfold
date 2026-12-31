module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.marked_map_total_curve_map.api
import all HodgeAtoms.Nodes.Concepts.marked_map_total_curve_map
public import HodgeAtoms.Nodes.def.stack_layer.cogrothendieck_precomp
import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf3.slice_vertical_maps
import StacksFrontier.AlgebraicGeometry.Spaces.Groupoids.QuotientStackSquares.FunctorialityComparisonFullness
import TauCeti.CategoryTheory.FiberedCategory.CoGrothendieck.Map

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
open CategoryTheory.Pseudofunctor.CoGrothendieck

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false

/-- Total naturality gives the two equations on curves needed for the
forgetful morphism, on fibre arrows and on change of test scheme. -/
theorem stableMapSliceCurve_naturality {S B Y Z₀ : Scheme.{0}}
    {p : Y ⟶ B} (b : B ⟶ S) {q : Z₀ ⟶ S} {n : ℕ}
    (P : (markedMapSlicePseudofunctor p n).ObjectProperty) [P.IsClosedUnderMapObj]
    (Q : (markedMapSlicePseudofunctor q n).ObjectProperty) [Q.IsClosedUnderMapObj] :
    let A := P.fullsubcategory
    let D := Q.fullsubcategory
    ∀ α : A ⟶ (Over.map b).op.toPseudofunctor.comp D,
      let Z := map α ⋙ coGrothendieckPrecomp (Over.map b) D
      ∀ e : ∀ x, (Z.obj x).fiber.obj.of.obj.curve.total ≅ x.fiber.obj.of.obj.curve.total,
      (∀ {x y} (f : x ⟶ y), markedMapTotalCurveMap Q (Z.map f) ≫ (e y).hom =
        (e x).hom ≫ markedMapTotalCurveMap P f) →
      (∀ (T : Over B) {x y : A.obj ⟨op T⟩} (f : x ⟶ y),
        ((α.app ⟨op T⟩).toFunctor.map f).hom.iso.hom.hom.curve.hom ≫ (e ⟨T,y⟩).hom =
          (e ⟨T,x⟩).hom ≫ f.hom.iso.hom.hom.curve.hom) ∧
      ∀ {V T : Over B} (a : V ⟶ T) (x : A.obj ⟨op T⟩),
        ((α.naturality a.op.toLoc).hom.toNatTrans.app x).hom.iso.hom.hom.curve.hom ≫
            pullback.fst ((α.app ⟨op T⟩).toFunctor.obj x).obj.of.obj.curve.toBase a.left ≫
              (e ⟨T,x⟩).hom =
          (e ⟨V,(A.map a.op.toLoc).toFunctor.obj x⟩).hom ≫
            pullback.fst x.obj.of.obj.curve.toBase a.left := by
  intro A D α Z e he
  have vert {R X : Scheme.{0}} {r : X ⟶ R}
      (L : (markedMapSlicePseudofunctor r n).ObjectProperty) [L.IsClosedUnderMapObj]
      (T : Over R) {x y : L.fullsubcategory.obj ⟨op T⟩} (f : x ⟶ y) :
      markedMapTotalCurveMap L ((ι L.fullsubcategory T).map f) = f.hom.iso.hom.hom.curve.hom := by
    let z : L.fullsubcategory.CoGrothendieck := ⟨T,y⟩
    change (f.hom.iso.hom.hom.curve.hom ≫ (Pseudofunctor.CoGrothendieck.Hom.fiber (𝟙 z)).hom.iso.hom.hom.curve.hom) ≫
      pullback.fst y.obj.of.obj.curve.toBase (𝟙 T.left) = _
    rw [Category.assoc]
    exact (congrArg (f.hom.iso.hom.hom.curve.hom ≫ ·) (markedMapTotalCurveMap_id L z)).trans
      (Category.comp_id _)
  constructor
  · intro T x y f
    have h := he ((ι A T).map f)
    dsimp only [Z, Functor.comp_map] at h
    rw [Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.map_ι, coGrothendieckPrecomp_ι,
      vert Q, vert P] at h
    exact h
  · intro V T a x
    have h := he (cartesianLift (F := A) x a)
    unfold markedMapTotalCurveMap at h
    dsimp only [Z, Functor.comp_map, coGrothendieckPrecomp] at h
    rw [map_map_cartesianLift_fiber, Category.assoc] at h
    exact h.trans (congrArg ((e _).hom ≫ ·) (Category.id_comp _))

end HodgeAtoms.Stack
