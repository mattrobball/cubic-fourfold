module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.points.basic

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- The map `|F| → |G|` induced by a morphism `φ : F ⟶ G` of presheaves of sets on the category of
all schemes: the class of a field-valued point `(S, x)` of `F` goes to the class of `(S, φ_S x)`. -/
@[blueprint "def.stack_layer.points_map"]
def Points.map {F G : SchemePresheaf.{u}} (φ : F ⟶ G) : Points F → Points G :=
  Points.mapRep (fun a => ⟨a.S, a.isSpecOfField, φ.app _ a.x⟩) (by
    rintro a b ⟨L, hL, i, j, h⟩
    exact ⟨L, hL, i, j, by simpa [NatTrans.naturality_apply] using congrArg (φ.app (op L)) h⟩)

/-- The map on points sends a representative to its image under the presheaf morphism. -/
@[simp] theorem Points.map_mk {F G : SchemePresheaf.{u}} (φ : F ⟶ G) (a : FieldPoint F) :
    Points.map φ (Points.mk a) = Points.mk ⟨a.S, a.isSpecOfField, φ.app _ a.x⟩ :=
  Points.mapRep_mk _ _ a

/-- The identity morphism induces the identity on points. -/
theorem pointsMap_id (X : SchemePresheaf.{u}) (x : Points X) :
    Points.map (𝟙 X) x = x := by
  induction x using Points.ind with
  | mk a =>
    cases a
    rw [Points.map_mk]
    rfl

/-- The map on points of a composite is the composite of the maps on points. -/
theorem pointsMap_comp {X Y Z : SchemePresheaf.{u}}
    (φ : X ⟶ Y) (ψ : Y ⟶ Z) (x : Points X) :
    Points.map (φ ≫ ψ) x = Points.map ψ (Points.map φ x) := by
  induction x using Points.ind with
  | mk a =>
    simp only [Points.map_mk]
    rfl

end HodgeAtoms.Stack
