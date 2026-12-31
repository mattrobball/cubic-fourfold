module

public import HodgeAtoms.Nodes.«def».c.square_zero_thickening
import all HodgeAtoms.Nodes.«def».c.square_zero_thickening

public section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms.Nodes.«def».c.square_zero_thickening

/-- A square-zero thickening is a closed immersion with square-zero kernel. -/
theorem isSquareZeroThickening_iff {T T' : Scheme} (i : T ⟶ T') :
    IsSquareZeroThickening i ↔ IsClosedImmersion i ∧ i.ker ^ 2 = 0 := Iff.rfl

end HodgeAtoms.Nodes.«def».c.square_zero_thickening
