module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.parameters_public.torusBorelCharacterClass
import all HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.parameters_public.torusBorelCharacterClass

public noncomputable section

namespace HodgeAtoms

section

variable {ι Y : Type} [Finite ι] [TopologicalSpace Y] [MulAction (ι → ℂˣ) Y]
  [ContinuousSMul (ι → ℂˣ) Y]

/-- The character class is the pullback of the point class along the constant map. -/
@[blueprint "HodgeAtoms.torusBorelCharacterClass_eq"]
theorem torusBorelCharacterClass_eq (χ : (ι → ℂˣ) →* ℂˣ) (hχ : Continuous χ) :
    torusBorelCharacterClass ι Y χ hχ =
      letI : MulAction ℂˣ PUnit.{1} := Action.instMulAction (Action.trivial (V := Type) ℂˣ PUnit.{1})
      borelToTorusPullback χ hχ (ContinuousMap.const Y PUnit.unit) (fun _ _ => rfl)
        (borelLambda PUnit.{1} ℂ) := by
  simp only [torusBorelCharacterClass]

end

end HodgeAtoms
