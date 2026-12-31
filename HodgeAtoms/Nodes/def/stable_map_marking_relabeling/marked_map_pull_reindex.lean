module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.marked_map_slice_pseudofunctor

public section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Pullback of a genus-zero marked map commutes with reindexing its markings. -/
@[blueprint "marked_map_pull_reindex"]
theorem markedMapPull_reindex {B Y : Scheme.{u}} (sY : Y ⟶ B) {n m : ℕ}
    {U T : Over B} (f : U ⟶ T) (η : MarkedMapObject sY T.hom n) (e : Fin m ↪ Fin n) :
    (markedMapPull sY m f).obj
        (⟨⟨η.of.obj.reindex e, η.of.property⟩⟩ : MarkedMapObject sY T.hom m) =
      (⟨⟨((markedMapPull sY n f).obj η).of.obj.reindex e,
        ((markedMapPull sY n f).obj η).of.property⟩⟩ : MarkedMapObject sY U.hom m) := by
  rfl

end HodgeAtoms.Stack
