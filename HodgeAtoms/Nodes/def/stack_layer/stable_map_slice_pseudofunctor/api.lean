module

public import HodgeAtoms.Nodes.«def».stack_layer.stable_map_slice_pseudofunctor
import all HodgeAtoms.Nodes.«def».stack_layer.stable_map_slice_pseudofunctor

public section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Stable maps over the slice form the full subpseudofunctor cut out by stability. -/
theorem stableMapSlicePseudofunctor_eq {S Y : Scheme.{u}} (sY : Y ⟶ S) (n : ℕ) :
    letI := stableMapObjectProperty_isClosed sY n
    stableMapSlicePseudofunctor sY n = (stableMapObjectProperty sY n).fullsubcategory := by
  rfl

end HodgeAtoms.Stack
