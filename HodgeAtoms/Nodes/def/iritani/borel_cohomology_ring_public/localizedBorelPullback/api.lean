module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_public.localizedBorelPullback
import all HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_public.localizedBorelPullback

public section

namespace HodgeAtoms

variable {Y Y' : Type} [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]
  [TopologicalSpace Y'] [MulAction ℂˣ Y'] [ContinuousSMul ℂˣ Y']

/-- The localized pullback is the base change of the loop pullback to the homogeneous
localization. -/
@[blueprint "HodgeAtoms.localizedBorelPullback_eq_lTensor"]
theorem localizedBorelPullback_eq_lTensor {R : Type} [CommRing R] (f : C(Y, Y'))
    (hf : ∀ (t : ℂˣ) (y : Y), f (t • y) = t • f y) :
    ⇑(localizedBorelPullback (R := R) f hf) =
      ⇑(LinearMap.lTensor (HomogeneousParameterLocalization R)
        (borelLoopPullback (R := R) f hf).toLinearMap) :=
  (rfl)

end HodgeAtoms
