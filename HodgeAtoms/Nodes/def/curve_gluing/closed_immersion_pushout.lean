module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import StacksFrontier.AlgebraicGeometry.Pushout.ClosedImmersions

public section

open CategoryTheory Limits AlgebraicGeometry

namespace HodgeAtoms

universe u

/-- **[Stacks, Tag 0B7M]** (More on Morphisms, Lemma 37.67.8): two closed immersions
`f : Z ⟶ X` and `g : Z ⟶ Y` of schemes have a pushout in the category of schemes. Its proof
there specialises Proposition 37.67.3, Tag 0E25 (Ferrand). The Lean proof is the StacksFrontier
instance `AlgebraicGeometry.hasPushout_of_isClosedImmersion`, tagged `0B7M`. -/
@[blueprint "closed_immersion_pushout"]
theorem hasPushout_of_isClosedImmersion {X Y Z : Scheme.{u}} (f : Z ⟶ X) (g : Z ⟶ Y)
    [IsClosedImmersion f] [IsClosedImmersion g] : HasPushout f g :=
  Stacks.AlgebraicGeometry.hasPushout_of_isClosedImmersion f g

end HodgeAtoms
