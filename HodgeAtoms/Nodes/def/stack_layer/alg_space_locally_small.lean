module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».stack_layer.etale_atlas_hom_ext
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Category

/-!
# The category of algebraic spaces is locally small

Library material: offer upstream (TauCeti, `AlgebraicSpace/Category.lean`).

Algebraic spaces over the schemes of universe `u` are presheaves on a large category, so their
morphisms (natural transformations) form a type in universe `u + 1`. Each morphism set is
nevertheless `u`-small: a morphism `X ⟶ Y` is determined by its composite with an etale atlas
`h_U ⟶ X` (`etaleAtlas_hom_ext`), that is by an element of `Y(U)`, a type in universe `u`.
-/

@[expose] public section

open CategoryTheory Opposite AlgebraicGeometry

namespace HodgeAtoms

namespace Stack

universe u

open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

/-- TauCeti's category of algebraic spaces over the schemes of universe `u` is locally `u`-small:
every morphism set `X ⟶ Y` is `u`-small. -/
@[blueprint "def.stack_layer.alg_space_locally_small"]
instance AlgSpace.locallySmall : LocallySmall.{u} AlgSpace.{u} where
  hom_small X Y := by
    obtain ⟨U, a, ha⟩ := X.property.exists_etaleAtlas
    refine small_of_injective (f := fun φ : X ⟶ Y => yonedaEquiv (a ≫ φ.hom)) ?_
    intro φ ψ e
    exact InducedCategory.hom_ext
      (etaleAtlas_hom_ext ha Y.property.isSheaf (yonedaEquiv.injective e))

end Stack

end HodgeAtoms
