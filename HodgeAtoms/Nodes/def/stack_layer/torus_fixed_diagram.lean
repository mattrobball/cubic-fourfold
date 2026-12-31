module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_in_groupoids_on_site
public import Mathlib.AlgebraicGeometry.Sites.Fpqc

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Functor Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

namespace HodgeAtoms

variable {S : Scheme.{u}} {T : Grp (Over S)}

/-- The bicategory of groupoid stacks on the big fppf slice site over a scheme.
The fibre categories have objects in universe `u + 1` and morphisms in universe `u`.
The bicategory's objects are in universe `u + 2`, and its 1-morphisms and
2-morphisms are in universe `u + 1`. -/
abbrev FppfSliceStack (S : Scheme.{u}) :=
  StackInGroupoidsOn.{u + 1, u, u, u + 1} (Scheme.fppfTopology.over S)



end HodgeAtoms
