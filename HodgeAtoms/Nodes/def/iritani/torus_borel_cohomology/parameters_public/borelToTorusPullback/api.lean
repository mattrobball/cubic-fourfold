module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.parameters_public.borelToTorusPullback
import all HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.parameters_public.borelToTorusPullback

public noncomputable section

namespace HodgeAtoms

section

variable {ι Y : Type} [Finite ι] [TopologicalSpace Y] [MulAction (ι → ℂˣ) Y]
  [ContinuousSMul (ι → ℂˣ) Y]

/-- The pullback from rank-one Borel cohomology is the unit-torus pullback after the
unit comparison. -/
@[blueprint "HodgeAtoms.borelToTorusPullback_eq"]
theorem borelToTorusPullback_eq {Z' : Type} [TopologicalSpace Z'] [MulAction ℂˣ Z']
    [ContinuousSMul ℂˣ Z'] (χ : (ι → ℂˣ) →* ℂˣ) (hχ : Continuous χ)
    (f : C(Y, Z')) (hf : ∀ (t : ι → ℂˣ) (y : Y), f (t • y) = χ t • f y) :
    borelToTorusPullback χ hχ f hf =
      letI := unitTorusAction Z'
      letI : ContinuousSMul (Unit → ℂˣ) Z' :=
        ⟨((continuous_apply ()).comp continuous_fst).smul continuous_snd⟩
      (torusBorelPullback (MonoidHom.pi fun _ => χ) (continuous_pi fun _ => hχ) f hf).comp
        (unitTorusBorelComparison_existsUnique Z').choose.toAlgHom := by
  simp only [borelToTorusPullback]

end

end HodgeAtoms
