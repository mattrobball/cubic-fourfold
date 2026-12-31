module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Basic
public import Mathlib.CategoryTheory.MorphismProperty.Representable
public import Mathlib.AlgebraicGeometry.Morphisms.OpenImmersion

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- An open immersion of presheaves from a representable one cancels scheme morphisms. -/
@[blueprint "openImmersion_presheaf_cancel"]
theorem openImmersion_presheaf_cancel {M : SchemePresheaf.{u}} {V T : Scheme.{u}}
    {j : yoneda.obj V ⟶ M} (hj : (@IsOpenImmersion).presheaf j)
    {f₁ f₂ : T ⟶ V} (h : yoneda.map f₁ ≫ j = yoneda.map f₂ ≫ j) : f₁ = f₂ := by
  have : Mono j := MorphismProperty.presheaf_mono_of_le
    (fun _ _ f (_ : IsOpenImmersion f) => (inferInstance : Mono f)) hj
  exact yoneda.map_injective ((cancel_mono j).1 h)

end HodgeAtoms.Stack
