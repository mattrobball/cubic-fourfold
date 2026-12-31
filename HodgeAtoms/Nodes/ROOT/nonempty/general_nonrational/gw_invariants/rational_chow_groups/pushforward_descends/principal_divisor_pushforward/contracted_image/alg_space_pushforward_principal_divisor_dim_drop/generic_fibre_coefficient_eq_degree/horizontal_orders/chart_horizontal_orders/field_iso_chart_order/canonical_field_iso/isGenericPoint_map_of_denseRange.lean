module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Topology.Sober

public section

namespace HodgeAtoms.Stack

/-- A continuous map with dense range sends a generic point of the source to a generic
point of the target. -/
@[blueprint "canonical_field_iso.isGenericPoint_map_of_denseRange"]
theorem isGenericPoint_map_of_denseRange {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} (hf : Continuous f) (hd : DenseRange f) {x : X}
    (hx : IsGenericPoint x Set.univ) : IsGenericPoint (f x) Set.univ := by
  have him := hx.image hf
  rwa [Set.image_univ, hd.closure_range] at him

end HodgeAtoms.Stack
