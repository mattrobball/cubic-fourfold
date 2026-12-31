module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.CategoryTheory.MorphismProperty.Representable

public section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- A presheaf morphism representable by closed immersions of schemes is a monomorphism. -/
@[blueprint "closed_immersion_presheaf_mono"]
theorem closedImmersionPresheaf_mono
    {F G : Scheme.{u}ᵒᵖ ⥤ Type u} (f : F ⟶ G)
    (hf : MorphismProperty.presheaf @AlgebraicGeometry.IsClosedImmersion f) : Mono f := by
  have hClosedMono : @AlgebraicGeometry.IsClosedImmersion ≤
      MorphismProperty.monomorphisms Scheme.{u} := by
    intro X Y f hf
    letI : AlgebraicGeometry.IsClosedImmersion f := hf
    infer_instance
  have hf' : (MorphismProperty.monomorphisms Scheme.{u}).presheaf f :=
    MorphismProperty.relative_monotone (F := yoneda) hClosedMono f hf
  exact MorphismProperty.presheaf_monomorphisms_le_monomorphisms f hf'

end HodgeAtoms.Stack
