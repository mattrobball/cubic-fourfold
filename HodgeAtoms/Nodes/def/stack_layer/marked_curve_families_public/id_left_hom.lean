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





/-- The presheaf map underlying an identity morphism of marked curve families is the
identity. -/
@[simp]
theorem MarkedCurveFamily.id_left_hom {T : Scheme.{u}} {n : ℕ} (F : MarkedCurveFamily T n) :
    (𝟙 F : F ⟶ F).1.left.hom = 𝟙 _ := rfl








end Stack

end HodgeAtoms
