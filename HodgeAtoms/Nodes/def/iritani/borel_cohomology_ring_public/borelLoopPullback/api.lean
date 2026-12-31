module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_public.borelLoopPullback
import all HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_public.borelLoopPullback

public section

namespace HodgeAtoms

variable {Y Y' : Type} [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]
  [TopologicalSpace Y'] [MulAction ℂˣ Y'] [ContinuousSMul ℂˣ Y']

/-- The loop pullback acts coefficientwise by the Borel pullback. -/
@[blueprint "HodgeAtoms.borelLoopPullback_apply"]
theorem borelLoopPullback_apply {R : Type} [CommRing R] (f : C(Y, Y'))
    (hf : ∀ (t : ℂˣ) (y : Y), f (t • y) = t • f y) (p : BorelLoopCohomologyRing Y' R) :
    borelLoopPullback (R := R) f hf p =
      Polynomial.map (borelCohomologyRingPullback (R := R) f hf).toRingHom p :=
  (rfl)

end HodgeAtoms
