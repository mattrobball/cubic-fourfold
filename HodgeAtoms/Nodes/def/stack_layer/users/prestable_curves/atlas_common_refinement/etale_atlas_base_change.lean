module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Basic

public section

open CategoryTheory Limits AlgebraicGeometry MorphismProperty
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

universe u

namespace HodgeAtoms.Stack

/-- An étale atlas remains an étale atlas in a pullback square with representable source. -/
@[blueprint "etale_atlas_base_change"]
theorem etaleAtlas_baseChange {F G : SchemePresheaf.{u}} {V W : Scheme.{u}}
    {a : yoneda.obj W ⟶ F} {c : yoneda.obj V ⟶ G}
    {d : yoneda.obj V ⟶ yoneda.obj W} {g : G ⟶ F}
    (sq : IsPullback d c a g) (ha : EtaleAtlas a) : EtaleAtlas c := by
  have : (MorphismProperty.presheaf @Etale.{u}).IsStableUnderBaseChange :=
    relative_isStableUnderBaseChange _
  have : (MorphismProperty.presheaf @Surjective.{u}).IsStableUnderBaseChange :=
    relative_isStableUnderBaseChange _
  exact ⟨(MorphismProperty.presheaf @Etale.{u}).of_isPullback sq ha.etale,
    (MorphismProperty.presheaf @Surjective.{u}).of_isPullback sq ha.surjective⟩

end HodgeAtoms.Stack
