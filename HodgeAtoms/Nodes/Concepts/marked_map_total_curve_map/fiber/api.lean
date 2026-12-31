module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.marked_map_total_curve_map
import all HodgeAtoms.Nodes.Concepts.marked_map_total_curve_map
public import Mathlib.CategoryTheory.FiberedCategory.Grothendieck
import HodgeAtoms.Nodes.«def».stack_layer.marked_map_slice_pseudofunctor.is_prestack
import HodgeAtoms.Nodes.Concepts.marked_map_total_curve_map.api

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false

variable {B Y : Scheme.{0}} {sY : Y ⟶ B} {n : ℕ}
    (P : (markedMapSlicePseudofunctor sY n).ObjectProperty) [P.IsClosedUnderMapObj]

/-- The map of total curves of the chosen Cartesian arrow over `f` is the projection from the
restricted curve. -/
theorem markedMapTotalCurveMap_cartesianLift {s s' : Over B} (f : s' ⟶ s)
    (u : P.fullsubcategory.obj ⟨op s⟩) :
    markedMapTotalCurveMap P (Pseudofunctor.CoGrothendieck.cartesianLift u f) =
      pullback.fst u.obj.of.obj.curve.toBase f.left := by
  unfold markedMapTotalCurveMap
  exact Category.id_comp _

/-- The map of total curves of a morphism of marked maps over a fixed scheme is its map of
curves. -/
theorem markedMapTotalCurveMap_ι {s : Over B} {u u' : P.fullsubcategory.obj ⟨op s⟩} (α : u ⟶ u') :
    markedMapTotalCurveMap P ((Pseudofunctor.CoGrothendieck.ι P.fullsubcategory s).map α) =
      α.hom.iso.hom.hom.curve.hom := by
  have h := markedMapTotalCurveMap_id P (⟨s, u'⟩ : P.fullsubcategory.CoGrothendieck)
  unfold markedMapTotalCurveMap at h ⊢
  refine (congrArg (· ≫ _) (MarkedMapPrestack.crv_comp α.hom _)).trans ?_
  refine (Category.assoc _ _ _).trans ?_
  exact (congrArg (α.hom.iso.hom.hom.curve.hom ≫ ·) h).trans (Category.comp_id _)

end HodgeAtoms
