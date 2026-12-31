module

public import HodgeAtoms.Nodes.«def».stack_layer.stable_map_object_property
import all HodgeAtoms.Nodes.«def».stack_layer.stable_map_object_property

public section

open CategoryTheory AlgebraicGeometry Opposite

namespace HodgeAtoms.Stack

universe u

/-- The slice stability predicate tests stability on the underlying prestable map. -/
theorem stableMapObjectProperty_prop_iff {S Y : Scheme.{u}} {sY : Y ⟶ S} {n : ℕ}
    {T : LocallyDiscrete (Over S)ᵒᵖ} {ξ : (markedMapSlicePseudofunctor sY n).obj T} :
    (stableMapObjectProperty sY n).prop T ξ ↔
      TauCeti.AlgebraicGeometry.PrestableMap.IsStableMap ξ.of.obj := by
  rfl

end HodgeAtoms.Stack
