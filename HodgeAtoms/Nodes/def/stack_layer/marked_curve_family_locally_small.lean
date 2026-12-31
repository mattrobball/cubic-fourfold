module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».stack_layer.alg_space_locally_small
public import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_family_category
public import Mathlib.CategoryTheory.Comma.LocallySmall

/-!
# Morphisms of marked curve families form small sets

The category of `n`-marked prestable curve families over a scheme `T` of universe `u` is locally
`u`-small: its morphisms are morphisms of algebraic spaces over `T` (a locally `u`-small category,
`AlgSpace.locallySmall`) satisfying a condition on the markings.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms

namespace Stack

universe u

/-- For a scheme `T` of universe `u` and a natural number `n`, the category of `n`-marked
prestable curve families over `T` is locally `u`-small. -/
@[blueprint "def.stack_layer.marked_curve_family_locally_small"]
instance MarkedCurveFamily.locallySmall (T : Scheme.{u}) (n : ℕ) :
    LocallySmall.{u} (MarkedCurveFamily T n) where
  hom_small F G := by
    change Small.{u} { f : F.space ⟶ G.space // ∀ i, F.marking i ≫ f.left = G.marking i }
    infer_instance

end Stack

end HodgeAtoms
