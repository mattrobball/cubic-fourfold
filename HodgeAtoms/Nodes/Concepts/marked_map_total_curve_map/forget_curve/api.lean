module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.marked_map_total_curve_map
import all HodgeAtoms.Nodes.Concepts.marked_map_total_curve_map
public import Mathlib.CategoryTheory.FiberedCategory.Grothendieck
import HodgeAtoms.Nodes.«def».stack_layer.marked_map_slice_pseudofunctor.is_prestack
import HodgeAtoms.Nodes.Concepts.marked_map_total_curve_map.api

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.marked_map_total.api
public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false

variable {B Y : Scheme.{0}} {sY : Y ⟶ B} {n : ℕ}
    (P : (markedMapSlicePseudofunctor sY n).ObjectProperty) [P.IsClosedUnderMapObj]
/-- Forgetting a condition on marked maps preserves the map of total curves. -/
theorem bigJFixed_curveForget {x y : P.fullsubcategory.CoGrothendieck} (f : x ⟶ y) :
    markedMapCurveMap ((Pseudofunctor.CoGrothendieck.map P.ι).map f) =
      markedMapTotalCurveMap P f := by
  rw [markedMapCurveMap_eq]
  rfl
end HodgeAtoms
