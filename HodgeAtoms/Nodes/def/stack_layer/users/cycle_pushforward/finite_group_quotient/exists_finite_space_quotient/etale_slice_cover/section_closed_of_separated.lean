module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.Separated

public noncomputable section

open CategoryTheory Limits AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- A section of a separated morphism of schemes is a closed immersion: if `f : X ⟶ Y` is
separated and `s : Y ⟶ X` satisfies `s ≫ f = 𝟙 Y`, then `s` is a closed immersion.  (The section
is the base change of the diagonal of `f`, which is a closed immersion, along the pair
`⟨𝟙 X, s ≫ f⟩`; its image is the corresponding closed subset.) -/
@[blueprint "HodgeAtoms.Stack.isClosedImmersion_of_isSeparated_section"]
theorem isClosedImmersion_of_isSeparated_section {X Y : Scheme.{u}} (f : X ⟶ Y) [IsSeparated f]
    (s : Y ⟶ X) (hs : s ≫ f = 𝟙 Y) : IsClosedImmersion s := by
  have : IsClosedImmersion (s ≫ f) := by rw [hs]; infer_instance
  exact IsClosedImmersion.of_comp s f

end HodgeAtoms.Stack
