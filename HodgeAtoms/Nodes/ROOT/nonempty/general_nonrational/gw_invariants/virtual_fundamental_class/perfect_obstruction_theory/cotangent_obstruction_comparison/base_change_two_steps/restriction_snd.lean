module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.squareZeroLiftComparisonSquare

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry Opposite

namespace HodgeAtoms.Stack

universe u

set_option quotPrecheck false in
local notation "Fibre" X:max T:max => (StackInGroupoids.toSchPseudofunctor X).obj (.mk (op T))

variable {X S : StackInGroupoids.{u}} {T T' U U' : Scheme.{u}} {i : T ⟶ T'} {j : U ⟶ U'}
  {a : U ⟶ T} {b : U' ⟶ T'} (w : a ≫ i = j ≫ b) (p : StackInGroupoids.Hom X S)

/-- The second component of the functor induced by a commutative square of schemes on lifting
diagrams is restriction of the base point along the base arrow of the square. -/
theorem squareZeroLiftingDiagramRestriction_map_snd
    {D E : CategoricalPullback (p.app ⟨op T⟩).toFunctor
      (S.toSchPseudofunctor.map i.op.toLoc).toFunctor} (k : D ⟶ E) :
    ((squareZeroLiftingDiagramRestriction w p).map k).snd =
      (S.toSchPseudofunctor.map b.op.toLoc).toFunctor.map k.snd := by
  rfl

end HodgeAtoms.Stack
