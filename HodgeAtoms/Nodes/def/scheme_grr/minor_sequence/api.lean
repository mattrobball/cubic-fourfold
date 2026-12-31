module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».scheme_grr.minor_sequence
import all HodgeAtoms.Nodes.«def».scheme_grr.minor_sequence

/-! # The signed maximal minors as determinants -/

public section

namespace HodgeAtoms.SchemeGRR

/-- The signed minor of the row `i` is the signed determinant of the matrix without that row. -/
theorem signedMinor_eq {R : Type*} [CommRing R] {r : ℕ} (A : Matrix (Fin (r + 1)) (Fin r) R)
    (i : Fin (r + 1)) : signedMinor A i = (-1) ^ (i : ℕ) * (A.submatrix i.succAbove id).det := by
  rfl

end HodgeAtoms.SchemeGRR
