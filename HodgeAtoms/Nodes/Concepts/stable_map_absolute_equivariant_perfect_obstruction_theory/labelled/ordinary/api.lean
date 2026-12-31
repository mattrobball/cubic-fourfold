module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.coherent_action_realization.marked_map.api
import all HodgeAtoms.Nodes.Concepts.coherent_action_realization.marked_map.api
public import HodgeAtoms.Nodes.Concepts.marked_map_total_curve_map
import all HodgeAtoms.Nodes.Concepts.marked_map_total_curve_map
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.labelled.fibre.api

public section
open CategoryTheory AlgebraicGeometry Limits Opposite HodgeAtoms.Stack
open scoped Bicategory MonObj
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
universe u v r w z

theorem unitLabelledRestrictionWith {C : Type u} [Category.{v} C] (G : Cᵒᵖ ⥤ GrpCat.{r})
    {F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w,z}} (A : CoherentGroupPresheafAction G F)
    [∀ b, IsGroupoid (A.action.obj b)] {D : Type*} [Category* D] (R : D ⥤ C)
    (E : Dᵒᵖ ⥤ A.action.Grothendieck)
    (hE : E ⋙ Pseudofunctor.Grothendieck.forget A.action = R.op ⋙ G.singleObjSection.toFunctor) :
    let J := G.singleObjSection.toFunctor
    let P := A.action
    let L := grothSectionFunctor P (unopUnop _)
    ∀ (hF : ∀ b : Cᵒᵖ, IsGroupoid (F.obj ⟨b⟩))
      (m : ∀ x, F.obj ⟨op (R.obj x)⟩)
      (m' : ∀ x, P.obj ⟨J.obj (op (R.obj x))⟩)
      (_hm : ∀ x, HEq (m x) (m' x)),
      let X (x : D) : F.CoGrothendieck := ⟨R.obj x, m x⟩
      let Z (x : D) : LabelledTotal P := ⟨op (J.obj (op (R.obj x))), m' x⟩
      ∀ (c : ∀ {x y : D}, (x ⟶ y) → (Z x ⟶ Z y))
        (_hi : ∀ x, c (𝟙 x) = 𝟙 _)
        (_hc : ∀ {x y z} (f : x ⟶ y) (g : y ⟶ z), c (f ≫ g) = c f ≫ c g)
        (e : ∀ x, L.obj (op (Z x)) = E.obj (op x))
        (_he : ∀ {x y} (f : x ⟶ y), L.map (c f).op ≫ eqToHom (e x) =
          eqToHom (e y) ≫ E.map f.op),
        ∀ (Q : ∀ x y, (X x ⟶ X y) → (Z x ⟶ Z y) → Prop)
          (_q : ∀ x y (k : X x ⟶ X y) (g : Z x ⟶ Z y),
            k.base = g.base.unop.base.unop →
            HEq ((F.map k.base.op.toLoc).toFunctor.obj (m y))
              ((P.map g.base.unop.toLoc).toFunctor.obj (m' y)) →
            HEq k.fiber g.fiber → Q x y k g),
      ∃ (V : D ⥤ F.CoGrothendieck) (a : ∀ x, V.obj x = X x)
        (i : (coherentActionUnitLabelledDiagram A hF R E hE).val ≅ V),
        (∀ {x y} (f : x ⟶ y),
          Q x y (eqToHom (a x).symm ≫ V.map f ≫ eqToHom (a y)) (c f)) ∧
        ∀ x, (Pseudofunctor.CoGrothendieck.forget F).IsHomLift (𝟙 (R.obj x)) (i.hom.app x) := by
  intro J P L hF m m' hm X Z c hi hc e he Q q
  obtain ⟨V, a, i, hV, hI⟩ := unitLabelledFibreRestriction G A R E hE hF m m' hm c hi hc e he
  exact ⟨V, a, i, fun {x y} f => q x y _ _ (hV f).1 (hV f).2.1 (hV f).2.2, hI⟩

variable {S : Scheme.{0}} (T : Grp (Over S)) (Y : Over S)
    (A : TargetPresheafAction Y.hom (yonedaGrp.obj T)) (n : ℕ)
    (P : (markedMapSlicePseudofunctor Y.hom n).ObjectProperty) [P.IsClosedUnderMapObj]
    (hP : ∀ (U : Over S) (g : (yonedaGrp.obj T).obj (op U))
      (X : MarkedMapObject Y.hom U.hom n),
      P.prop ⟨op U⟩ X → P.prop ⟨op U⟩ ((markedMapPostcompAct A n U g).obj X))

set_option quotPrecheck false

local notation "Bₘ" => (restrictMarkedMapCoherentAction A n P hP).action
local notation "Jₘ" => (yonedaGrp.obj T).singleObjSection.toFunctor
local notation "πₘ" => markedLabelCurve T Y A n P hP

/-- Transporting a labelled arrow to the original fibre over the unit
section preserves its map of total curves. -/
theorem markedLabelCurve_restriction {x y : P.fullsubcategory.CoGrothendieck} (f : x ⟶ y)
    (g : (⟨op ((Jₘ).obj (op x.base)), x.fiber⟩ : LabelledTotal Bₘ) ⟶
      ⟨op ((Jₘ).obj (op y.base)), y.fiber⟩)
    (hb : f.base = g.base.unop.base.unop)
    (ht : HEq ((P.fullsubcategory.map f.base.op.toLoc).toFunctor.obj y.fiber)
      (((Bₘ).map g.base.unop.toLoc).toFunctor.obj y.fiber))
    (hf : HEq f.fiber g.fiber) : markedMapTotalCurveMap P f = πₘ g := by
  have hcurve {X Y Z : P.fullsubcategory.obj ⟨op x.base⟩} (u : X ⟶ Y) (v : X ⟶ Z)
      (e : HEq Y Z) (h : HEq u v) :
      HEq u.hom.iso.hom.hom.curve.hom v.hom.iso.hom.hom.curve.hom := by
    cases eq_of_heq e
    rw [eq_of_heq h]
  have h := hcurve f.fiber g.fiber ht hf
  have aux {a b : x.base ⟶ y.base}
      (p : x.fiber.obj.of.obj.curve.total ⟶ pullback y.fiber.obj.of.obj.curve.toBase a.left)
      (q : x.fiber.obj.of.obj.curve.total ⟶ pullback y.fiber.obj.of.obj.curve.toBase b.left)
      (e : a = b) (h : HEq p q) :
      p ≫ pullback.fst _ a.left = q ≫ pullback.fst _ b.left := by
    subst b
    rw [eq_of_heq h]
  exact aux _ _ hb h

end HodgeAtoms
