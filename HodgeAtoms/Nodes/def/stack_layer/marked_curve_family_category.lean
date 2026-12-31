module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_family

/-!
# The category of marked prestable curve families over a scheme

A morphism of `n`-marked prestable curve families over a scheme `T` (with algebraic-space total
spaces, `Stack.MarkedCurveFamily`) is a morphism of the total spaces over `T` carrying the `i`th
marking of the source to the `i`th marking of the target. Isomorphisms in this category are the
isomorphisms of families preserving the markings.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms

namespace Stack

universe u

/-- The `n`-marked prestable curve families over a scheme `T` form a category: a morphism
`F ⟶ G` is a morphism `f : F.space ⟶ G.space` of algebraic spaces over `T` (in Mathlib's `Over`)
with `F.marking i ≫ f.left = G.marking i` for every `i`; composition and identities are those of
`Over`. -/
@[blueprint "def.stack_layer.marked_curve_family_category"]
instance MarkedCurveFamily.category (T : Scheme.{u}) (n : ℕ) :
    Category (MarkedCurveFamily T n) where
  Hom F G := { f : F.space ⟶ G.space // ∀ i, F.marking i ≫ f.left = G.marking i }
  id F := ⟨𝟙 F.space, fun i => by simp⟩
  comp f g := ⟨f.1 ≫ g.1, fun i => by
    rw [Over.comp_left, ← Category.assoc, f.2 i, g.2 i]⟩
  id_comp f := Subtype.ext (Category.id_comp f.1)
  comp_id f := Subtype.ext (Category.comp_id f.1)
  assoc f g h := Subtype.ext (Category.assoc f.1 g.1 h.1)

end Stack

end HodgeAtoms
