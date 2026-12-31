module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.marked_map_slice_pseudofunctor
public import Mathlib.CategoryTheory.Bicategory.Grothendieck

public section
open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
namespace HodgeAtoms
open Stack
universe u

/-- The marks left after removing one mark from each of two sets of marks. -/
abbrev OneNodeMarks {n₁ n₂ : ℕ} (i₁ : Fin n₁) (i₂ : Fin n₂) : Type :=
  {t // t ≠ i₁} ⊕ {t // t ≠ i₂}

set_option quotPrecheck false in
local notation "Fam(" p "," m ")" => Pseudofunctor.CoGrothendieck (markedMapSlicePseudofunctor p m)

/-- The family of marked maps `a` is glued from the families `a₁` and `a₂` along their marks `i₁`
and `i₂`, over identifications of the three bases. The curve of `a` is the pushout along these two
sections, its map restricts to the two maps, and its marks are the remaining marks of the two
pieces, numbered by `e`. -/
structure OneNodeGlued {S Y : Scheme.{u}} {sY : Y ⟶ S} {n₁ n₂ k : ℕ} (i₁ : Fin n₁) (i₂ : Fin n₂)
    (e : OneNodeMarks i₁ i₂ ≃ Fin k) (a₁ : Fam(sY,n₁)) (a₂ : Fam(sY,n₂)) (a : Fam(sY,k)) where
  /-- The base of the first piece is the base of the glued family. -/
  baseLeft : a₁.base ≅ a.base
  /-- The base of the second piece is the base of the glued family. -/
  baseRight : a₂.base ≅ a.base
  /-- The first piece in the glued curve. -/
  left : a₁.fiber.of.obj.curve.total ⟶ a.fiber.of.obj.curve.total
  /-- The second piece in the glued curve. -/
  right : a₂.fiber.of.obj.curve.total ⟶ a.fiber.of.obj.curve.total
  isPushout : IsPushout (baseLeft.inv.left ≫ a₁.fiber.of.obj.curve.marking i₁)
    (baseRight.inv.left ≫ a₂.fiber.of.obj.curve.marking i₂) left right
  left_base : left ≫ a.fiber.of.obj.curve.toBase =
    a₁.fiber.of.obj.curve.toBase ≫ baseLeft.hom.left
  right_base : right ≫ a.fiber.of.obj.curve.toBase =
    a₂.fiber.of.obj.curve.toBase ≫ baseRight.hom.left
  left_map : left ≫ a.fiber.of.obj.map ≫ pullback.fst sY a.base.hom =
    a₁.fiber.of.obj.map ≫ pullback.fst sY a₁.base.hom
  right_map : right ≫ a.fiber.of.obj.map ≫ pullback.fst sY a.base.hom =
    a₂.fiber.of.obj.map ≫ pullback.fst sY a₂.base.hom
  left_mark (t : {t // t ≠ i₁}) : a₁.fiber.of.obj.curve.marking t.1 ≫ left =
    baseLeft.hom.left ≫ a.fiber.of.obj.curve.marking (e (.inl t))
  right_mark (t : {t // t ≠ i₂}) : a₂.fiber.of.obj.curve.marking t.1 ≫ right =
    baseRight.hom.left ≫ a.fiber.of.obj.curve.marking (e (.inr t))

end HodgeAtoms
