module

public import HodgeAtoms.Nodes.«def».iritani.borel_loop_integer_grading_public.borelLoopIntegerDegree
import all HodgeAtoms.Nodes.«def».iritani.borel_loop_integer_grading_public.borelLoopIntegerDegree

public section

namespace HodgeAtoms

/-- A polynomial Borel class lies in the total-degree-`w` part exactly when its components of
total degree other than `w` vanish, the variable having degree two. -/
theorem mem_borelLoopIntegerDegree_iff {R : Type} [CommRing R] (Y : Type) [TopologicalSpace Y]
    [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y] (w : ℤ) (p : BorelLoopCohomologyRing Y R) :
    p ∈ borelLoopIntegerDegree (R := R) Y w ↔
      ∀ n k : ℕ, (k : ℤ) + 2 * (n : ℤ) ≠ w → (p.coeff n) k = 0 :=
  Iff.rfl

end HodgeAtoms
