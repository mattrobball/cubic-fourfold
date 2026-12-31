module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- A pullback of a locally finite type morphism, followed by a smooth morphism, is locally of
finite type. -/
@[blueprint "stack_base_change_lft_atlas_chart_lft"]
theorem stack_base_change_lft_atlas_chart_lft
    {U V Z W T : Scheme.{u}} (f : U ⟶ V)
    (hf : LocallyOfFiniteType f) (g : Z ⟶ V)
    (s : W ⟶ U) (r : W ⟶ Z) (hPull : IsPullback s r f g)
    (q : Z ⟶ T) (hq : Smooth q) :
    LocallyOfFiniteType (r ≫ q) := by
  have hr : LocallyOfFiniteType r :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback hPull hf
  have hqLft : LocallyOfFiniteType q := by
    infer_instance
  exact MorphismProperty.comp_mem _ r q hr hqLft

end HodgeAtoms.Stack
