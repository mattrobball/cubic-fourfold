module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_families_locally_small
public import HodgeAtoms.Nodes.«def».stack_layer.pseudofunctor_shrink_homs
public import TauCeti.AlgebraicGeometry.Stack.Basic

/-!
# The stack of genus-zero marked prestable curve families, with fibres of the right size

`markedCurveFamilies n` takes values in `Cat.{u + 1, u + 1}`, because a morphism of families is a
natural transformation of presheaves on all schemes of universe `u`. Its fibres are locally
`u`-small (`markedCurveFamilies.locallySmall`), so shrinking their morphism sets
(`Pseudofunctor.shrinkHoms`) gives a TauCeti `SchPseudofunctor` (values in `Cat.{u, u + 1}`) with
equivalent fibres and the same restriction functors.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms

namespace Stack

universe u

/-- The pseudofunctor of genus-zero `n`-marked prestable curve families as a TauCeti
`SchPseudofunctor`: `markedCurveFamilies n` with the morphism sets of its (locally `u`-small)
fibres shrunk to universe `u` (`Pseudofunctor.shrinkHoms`). Over a scheme `T` its fibre is
`ShrinkHoms` of the groupoid of genus-zero `n`-marked prestable curve families over `T`; restriction
is base change, transported. -/
@[blueprint "def.stack_layer.marked_curve_stack"]
def markedCurveStack (n : ℕ) : TauCeti.AlgebraicGeometry.SchPseudofunctor.{u} :=
  Pseudofunctor.shrinkHoms.{u} (markedCurveFamilies.{u} n)

end Stack

end HodgeAtoms
