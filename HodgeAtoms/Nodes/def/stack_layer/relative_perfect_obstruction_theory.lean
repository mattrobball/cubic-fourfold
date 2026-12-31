module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.RelativePerfectObstructionTheory

@[expose] public noncomputable section

open CategoryTheory
open TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

namespace HodgeAtoms.Stack


attribute [local instance] smallEtaleHasDerivedCategory

local notation "Ring" X => TauCeti.SheafOfModules.ringCatSheaf
  (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X))


/-- The terms of a relative perfect obstruction theory's resolution are finite locally free
throughout degrees `-1` and `0`. -/
theorem RelativePerfectObstructionTheory.finiteLocallyFreeAt
    {X Y : StackInGroupoids.{u}} {f : StackInGroupoids.Hom X Y}
    {hX : IsDeligneMumford X} {hY : IsAlgebraicStack Y}
    (E : RelativePerfectObstructionTheory f hX hY) (i : ℤ)
    (hLower : -1 ≤ i) (hUpper : i ≤ 0) :
    SheafOfModules.isFiniteLocallyFree (Ring X) (E.resolution.X i) := by
  have hi : i = -1 ∨ i = 0 := by omega
  rcases hi with hi | hi
  · subst i
    exact E.finiteLocallyFreeMinusOne
  · subst i
    exact E.finiteLocallyFreeZero



end HodgeAtoms.Stack
