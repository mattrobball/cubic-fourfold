module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

@[expose] public section

open AlgebraicGeometry

namespace HodgeAtoms.Nodes.«def».c.square_zero_thickening

/-- A square-zero thickening is a closed immersion whose defining ideal sheaf
has square zero. The defining ideal is Mathlib's quasi-coherent kernel ideal
sheaf of the structure morphism. -/
@[blueprint "def.c.square_zero_thickening"]
def IsSquareZeroThickening {T T' : Scheme} (i : T ⟶ T') : Prop :=
  IsClosedImmersion i ∧ i.ker ^ 2 = 0

end HodgeAtoms.Nodes.«def».c.square_zero_thickening
