module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.stack_points_topology
public import TauCeti.AlgebraicGeometry.Chow.Basic

/-! # Cycles on a stack

The group `Z_n(X)` of `n`-cycles on a stack in groupoids `X`: locally finite `ℤ`-valued functions
on `|X|` supported on points whose height for the specialization order (the Krull dimension of
their closure) is `n`. This is TauCeti's `Chow.cyclesOfDimension`, written on the topological space
`|X|` in place of a scheme.
-/

@[expose] public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Order

namespace HodgeAtoms.Stack

universe u

/-- The group `Z_n(X)` of `n`-cycles on a stack in groupoids `X`: the subgroup of locally finite
`ℤ`-valued functions on `|X|` (locally finite support on all of `|X|`) supported on the points
`x` whose height for the specialization order of `|X|` (`x ≤ y` iff `x` lies in the closure of
`y`) is the natural number `n`. -/
@[blueprint "def.chow.stack_cycles"]
noncomputable def cyclesOfDimension (X : StackInGroupoids.{u}) (n : ℤ) :
    AddSubgroup (Function.locallyFinsuppWithin (Set.univ : Set (StackPoints X)) ℤ) :=
  Function.locallyFinsuppWithin.supported ℤ Set.univ
    {x | ∃ m : ℕ, @height _ (specializationPreorder (StackPoints X)) x = m ∧ (m : ℤ) = n}

end HodgeAtoms.Stack
