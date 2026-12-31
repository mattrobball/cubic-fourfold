module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.coherent_action_realization.marked_map.api
import all HodgeAtoms.Nodes.Concepts.coherent_action_realization.marked_map.api
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.target_point
import HodgeAtoms.Nodes.«def».stack_layer.marked_map_slice_pseudofunctor.is_prestack

public section
open CategoryTheory AlgebraicGeometry Limits Opposite HodgeAtoms.Stack
open TauCeti.AlgebraicGeometry HodgeAtoms.Stack.MarkedMapPrestack
open scoped Bicategory MonObj Pseudofunctor.StrongTrans
namespace HodgeAtoms
universe u
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
variable {S : Scheme.{u}} (T : Grp (Over S)) (Y : Over S)
    (A : TargetPresheafAction Y.hom (yonedaGrp.obj T)) (n : ℕ)
    (P : (markedMapSlicePseudofunctor Y.hom n).ObjectProperty) [P.IsClosedUnderMapObj]
    (hP : ∀ (U : Over S) (g : (yonedaGrp.obj T).obj (op U))
      (X : MarkedMapObject Y.hom U.hom n),
      P.prop ⟨op U⟩ X → P.prop ⟨op U⟩ ((markedMapPostcompAct A n U g).obj X))

set_option quotPrecheck false

local notation "Bₘ" => (restrictMarkedMapCoherentAction A n P hP).action
local notation "πₘ" => markedLabelCurve T Y A n P hP

theorem markedLabelCurve_id (x : LabelledTotal Bₘ) : πₘ (𝟙 x) = 𝟙 _ := by
  have hi : IsIso (πₘ (𝟙 x)) := by
    let h : x ⟶ x := 𝟙 x
    let f := h.fiber.hom
    have : IsIso f.iso.hom.hom.curve.hom :=
      ⟨⟨f.iso.inv.hom.curve.hom, curve_hom_inv f, curve_inv_hom f⟩⟩
    change IsIso (f.iso.hom.hom.curve.hom ≫ pullback.fst x.fiber.obj.of.obj.curve.toBase
      (𝟙 x.base.unop.base.unop.left))
    infer_instance
  apply (cancel_epi (πₘ (𝟙 x))).mp
  rw [← markedLabelCurve_comp, Category.id_comp, Category.comp_id]

theorem markedLabelCurve_cartesian {x y : LabelledTotal Bₘ} (f : x ⟶ y) :
    IsPullback (πₘ f) x.fiber.obj.of.obj.curve.toBase y.fiber.obj.of.obj.curve.toBase
      f.base.unop.base.unop.left ∧
    ∀ i, x.fiber.obj.of.obj.curve.marking i ≫ πₘ f =
      f.base.unop.base.unop.left ≫ y.fiber.obj.of.obj.curve.marking i := by
  let m := f.fiber.hom
  let a := f.base.unop.base.unop
  constructor
  · have : IsIso m.iso.hom.hom.curve.hom :=
      ⟨⟨m.iso.inv.hom.curve.hom, curve_hom_inv m, curve_inv_hom m⟩⟩
    refine (IsPullback.of_hasPullback y.fiber.obj.of.obj.curve.toBase a.left).of_iso'
      (asIso m.iso.hom.hom.curve.hom) (Iso.refl _) (Iso.refl _) (Iso.refl _)
      ?_ ?_ (by simp) (by simp [a])
    · rw [Iso.refl_hom, Category.comp_id]
      rfl
    · rw [Iso.refl_hom, Category.comp_id]
      exact m.iso.hom.hom.curve.hom_comp_toBase
  intro i
  unfold markedLabelCurve
  rw [← Category.assoc, m.iso.hom.hom.curve.marking_comp_hom]
  change pullback.lift (a.left ≫ y.fiber.obj.of.obj.curve.marking i) (𝟙 _) _ ≫
    pullback.fst y.fiber.obj.of.obj.curve.toBase a.left = _
  exact pullback.lift_fst _ _ _

section
variable [ModObj T.X Y]
local notation "A₀" => TargetPresheafAction.ofModObj T Y
omit [ModObj T.X Y] in
theorem markedPostcompArrow_map {V : Over S} (g : (yonedaGrp.obj T).obj (op V))
    (X R : MarkedMapObject Y.hom V.hom n) (m : X ⟶ (markedMapPostcompAct A n V g).obj R) :
    (m.iso.hom.hom.curve.hom ≫ R.of.obj.map) ≫ (A.act V g).hom = X.of.obj.map := by
  rw [Category.assoc]
  exact m.iso.hom.hom.hom_comp_map

theorem markedPostcompPointEquation {V D : Over S} (g : V ⟶ T.X)
    (v : D ⟶ V) (b c : D.left ⟶ pullback Y.hom V.hom)
    (hv : b ≫ pullback.snd Y.hom V.hom = v.left)
    (hw : b ≫ ((A₀).act V g).hom = c) :
    ∃ t : D ⟶ Y, b ≫ pullback.fst Y.hom V.hom = t.left ∧
      c ≫ pullback.fst Y.hom V.hom = ((v ≫ g) • t).left := by
  let t : D ⟶ Y := Over.homMk (b ≫ pullback.fst Y.hom V.hom) (by
    rw [Category.assoc, pullback.condition, ← Category.assoc, hv, Over.w])
  refine ⟨t, rfl, ?_⟩
  rw [← hw, Category.assoc]
  exact schemeTargetAction_point T Y V g b v t hv rfl

theorem markedMapActPull_evaluation {V W : Over S} (a : V ⟶ W) (g : V ⟶ T.X)
    (X : MarkedMapObject Y.hom V.hom n) (Z : MarkedMapObject Y.hom W.hom n)
    (m : X ⟶ (markedMapPostcompAct A₀ n V g).obj ((markedMapPull Y.hom n a).obj Z)) :
    let D : Over S := Over.mk (X.of.obj.curve.toBase ≫ V.hom)
    let v : D ⟶ V := Over.homMk X.of.obj.curve.toBase rfl
    ∃ t : D ⟶ Y,
      (m.iso.hom.hom.curve.hom ≫ pullback.fst Z.of.obj.curve.toBase a.left) ≫
        Z.of.obj.map ≫ pullback.fst Y.hom W.hom = t.left ∧
      X.of.obj.map ≫ pullback.fst Y.hom V.hom = ((v ≫ g) • t).left := by
  intro D v
  let R := (markedMapPull Y.hom n a).obj Z
  let φ := m.iso.hom.hom
  let b := φ.curve.hom ≫ R.of.obj.map
  have hv : b ≫ pullback.snd Y.hom V.hom = v.left := by
    dsimp only [b]
    rw [Category.assoc, R.of.obj.w]
    exact φ.curve.hom_comp_toBase
  obtain ⟨t, ht, he⟩ := markedPostcompPointEquation T Y g v b X.of.obj.map hv
    (markedPostcompArrow_map T Y A₀ n g X R m)
  refine ⟨t, ?_, he⟩
  rw [Category.assoc, ← pull_map_fst a Z, ← Category.assoc]
  exact ht

/-- The label acts on the evaluation pulled back from the target curve. -/
theorem markedLabelCurve_evaluation
    (h : ∀ (U : Over S) (g : (yonedaGrp.obj T).obj (op U))
      (X : MarkedMapObject Y.hom U.hom n),
      P.prop ⟨op U⟩ X → P.prop ⟨op U⟩ ((markedMapPostcompAct A₀ n U g).obj X))
    {x y : LabelledTotal (restrictMarkedMapCoherentAction A₀ n P h).action} (f : x ⟶ y) :
    let V := x.base.unop.base.unop
    let D : Over S := Over.mk (x.fiber.obj.of.obj.curve.toBase ≫ V.hom)
    let v : D ⟶ V := Over.homMk x.fiber.obj.of.obj.curve.toBase rfl
    let g : V ⟶ T.X := (yonedaGrp.obj T).singleObjFiber f.base.unop
    ∃ t : D ⟶ Y,
      markedLabelCurve T Y A₀ n P h f ≫ y.fiber.obj.of.obj.map ≫
        pullback.fst Y.hom y.base.unop.base.unop.hom = t.left ∧
      x.fiber.obj.of.obj.map ≫ pullback.fst Y.hom V.hom = ((v ≫ g) • t).left := by
  exact markedMapActPull_evaluation T Y n f.base.unop.base.unop
    ((yonedaGrp.obj T).singleObjFiber f.base.unop) x.fiber.obj y.fiber.obj f.fiber.hom

end
end HodgeAtoms
