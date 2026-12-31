module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_public.localizedBorelPullback

public section

namespace HodgeAtoms

/-- The localized pullback is linear over the coefficient field. The two actions of the units are
ordinary implicit arguments, so that they are read off from the goal in the form in which it uses
them. -/
@[blueprint "localized_borel_pullback_smul"]
theorem localizedBorelPullback_smul {Y Y' : Type} [TopologicalSpace Y] [TopologicalSpace Y']
    {iY : MulAction ℂˣ Y} {cY : ContinuousSMul ℂˣ Y} {iY' : MulAction ℂˣ Y'}
    {cY' : ContinuousSMul ℂˣ Y'} (f : C(Y, Y')) (hf : ∀ (t : ℂˣ) (y : Y), f (t • y) = t • f y)
    (c : ℂ) (x : LocalizedBorelLoopCohomology Y' ℂ) :
    localizedBorelPullback (R := ℂ) f hf (c • x) = c • localizedBorelPullback (R := ℂ) f hf x :=
  AlgHom.map_smul_of_tower _ c x

end HodgeAtoms
