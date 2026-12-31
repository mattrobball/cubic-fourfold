module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_family_category
public import TauCeti.AlgebraicGeometry.Stack.Basic
public import Mathlib.CategoryTheory.Core
public import Mathlib.CategoryTheory.Bicategory.Functor.Cat.ObjectProperty

/-!
# The pseudofunctor of genus-zero marked prestable curve families

For a natural number `n`, the pseudofunctor on all schemes (over `ℤ`, no base field) sending a
scheme `T` to the groupoid of genus-zero `n`-marked prestable curve families over `T` with
algebraic-space total spaces (`Stack.MarkedCurveFamily`, the owner's middle form) and their
isomorphisms; restriction along `h : T' ⟶ T` is base change (`MarkedCurveFamily.pullback`), with
the canonical comparison isomorphisms of fibre products of presheaves.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Limits Opposite
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms

namespace Stack

universe u



/-- Morphisms of marked curve families are determined by their underlying presheaf maps. -/
theorem MarkedCurveFamily.hom_ext {T : Scheme.{u}} {n : ℕ} {F G : MarkedCurveFamily T n}
    {f g : F ⟶ G} (h : f.1.left.hom = g.1.left.hom) : f = g :=
  Subtype.ext (Over.OverMorphism.ext (InducedCategory.hom_ext h))










end Stack

end HodgeAtoms
