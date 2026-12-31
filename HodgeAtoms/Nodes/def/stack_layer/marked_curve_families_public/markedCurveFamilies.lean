module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_family.genus_zero.pullback
public import TauCeti.AlgebraicGeometry.Stack.Basic
public import Mathlib.CategoryTheory.Core
public import Mathlib.CategoryTheory.Bicategory.Functor.Cat.ObjectProperty
public import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_families_public.markedCurveFamiliesAnyGenus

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












/-- The pseudofunctor of genus-zero `n`-marked prestable curve families on all schemes: the
full sub-pseudofunctor of `markedCurveFamiliesAnyGenus n` (Mathlib's
`Pseudofunctor.ObjectProperty.fullsubcategory`) cut out by genus zero
(`MarkedCurveFamily.GenusZero`), which is preserved by base change. Over a scheme `T` its fibre is
the groupoid of genus-zero `n`-marked prestable curve families over `T` (with algebraic-space total
spaces) and their isomorphisms preserving the markings; restriction along `h : T' ⟶ T` is base
change `MarkedCurveFamily.pullback h`. Morphisms of algebraic spaces over all schemes of universe
`u` form types in universe `u + 1`, so the values lie in `Cat.{u + 1, u + 1}`. -/
@[blueprint "def.stack_layer.marked_curve_families"]
def markedCurveFamilies (n : ℕ) :
    Pseudofunctor (LocallyDiscrete Scheme.{u}ᵒᵖ) Cat.{u + 1, u + 1} :=
  letI P : (markedCurveFamiliesAnyGenus.{u} n).ObjectProperty :=
    ⟨fun _ X => X.of.GenusZero⟩
  haveI : P.IsClosedUnderMapObj := ⟨fun hM _ => MarkedCurveFamily.GenusZero.pullback _ hM⟩
  P.fullsubcategory

end Stack

end HodgeAtoms
