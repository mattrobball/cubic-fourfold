module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.mkStandardStablePair
import all HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.mkStandardStablePair

public section

namespace HodgeAtoms.Stack

/-- Each torus coordinate contributes a block of max c 1 affine coordinates. -/
theorem mkStandardStablePair_dimension {k : Type*} [Field k] {r : ℕ}
    (v d : ℤ) (c : ℕ) (hc : d - v < (c : ℤ)) :
    (mkStandardStablePair (k := k) (r := r) v d c hc).pair.dimension = r * max c 1 := by
  have h := edidinGrahamStandardPair_geometry (K := k) r (max c 1) (by omega)
  obtain ⟨_, _, hdim, _⟩ := (Classical.choose_spec (Classical.choose_spec h)).2
  exact hdim

end HodgeAtoms.Stack
