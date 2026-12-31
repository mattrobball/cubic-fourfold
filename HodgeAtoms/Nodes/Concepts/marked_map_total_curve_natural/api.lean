module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.marked_map_total_curve_natural
import all HodgeAtoms.Nodes.Concepts.marked_map_total_curve_natural

public noncomputable section
open CategoryTheory AlgebraicGeometry HodgeAtoms.Stack
namespace HodgeAtoms

/-- The fibrewise isomorphisms of source curves commute with arrows in the test category. -/
theorem markedMapTotalCurveNatural_iff {C : Type 1} [Category.{0} C]
    {B V B' V' : Scheme.{0}} {s : V ⟶ B} {s' : V' ⟶ B'} {n : ℕ}
    (P : (markedMapSlicePseudofunctor s n).ObjectProperty) [P.IsClosedUnderMapObj]
    (Q : (markedMapSlicePseudofunctor s' n).ObjectProperty) [Q.IsClosedUnderMapObj]
    (GY : C ⥤ P.fullsubcategory.CoGrothendieck) (GX : C ⥤ Q.fullsubcategory.CoGrothendieck)
    (κ : ∀ x, (GY.obj x).fiber.obj.of.obj.curve.total ≅ (GX.obj x).fiber.obj.of.obj.curve.total) :
    MarkedMapTotalCurveNatural P Q GY GX κ ↔
  ∀ x x' (φ : x ⟶ x'), markedMapTotalCurveMap P (GY.map φ) ≫ (κ x').hom =
    (κ x).hom ≫ markedMapTotalCurveMap Q (GX.map φ) := Iff.rfl

end HodgeAtoms
