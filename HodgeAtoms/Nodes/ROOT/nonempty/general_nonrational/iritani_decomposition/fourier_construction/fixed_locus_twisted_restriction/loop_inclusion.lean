module
public import HodgeAtoms.Nodes.Concepts.marked_map_total_curve_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.marked_map_total
import HodgeAtoms.Nodes.Concepts.marked_map_total_curve_map.formula.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.marked_map_total.api
public section
open CategoryTheory AlgebraicGeometry Limits Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms

/-- Inclusion of a full subcategory of marked maps preserves the total curve arrow. -/
theorem bigJFixed_loop_inclusion {S Y : Scheme.{0}} {f : Y ⟶ S} {n : ℕ}
    (P : (markedMapSlicePseudofunctor f n).ObjectProperty) [P.IsClosedUnderMapObj]
    {x y : P.fullsubcategory.CoGrothendieck} (a : x ⟶ y) :
    markedMapCurveMap ((Pseudofunctor.CoGrothendieck.map P.ι).map a) =
      markedMapTotalCurveMap P a := by
  rw [markedMapCurveMap_eq,markedMapTotalCurveMap_eq]
  change (a.fiber.hom ≫ 𝟙 _).iso.hom.hom.curve.hom ≫ _ = _
  rw [Category.comp_id]
  rfl
end HodgeAtoms
