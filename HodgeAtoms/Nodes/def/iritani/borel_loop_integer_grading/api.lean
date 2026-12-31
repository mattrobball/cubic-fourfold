module

public import HodgeAtoms.Nodes.«def».iritani.borel_loop_integer_grading
import all HodgeAtoms.Nodes.«def».iritani.borel_loop_integer_grading

public section

namespace HodgeAtoms

/-- A Borel class lies in the degree-`w` part exactly when all of its components in
degrees other than `w` vanish. -/
theorem mem_borelIntegerDegree_iff {R : Type} [CommRing R] (Y : Type) [TopologicalSpace Y]
    [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y] (w : ℤ) (x : BorelCohomologyRing Y R) :
    x ∈ borelIntegerDegree (R := R) Y w ↔ ∀ k : ℕ, (k : ℤ) ≠ w → x k = 0 :=
  Iff.rfl

end HodgeAtoms
