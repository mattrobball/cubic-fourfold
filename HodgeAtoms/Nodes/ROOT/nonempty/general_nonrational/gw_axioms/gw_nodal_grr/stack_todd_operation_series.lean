module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».dm_stack_chern_character
public import Mathlib.RingTheory.PowerSeries.Basic

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- The Todd operations on the total rational Chow group, indexed by codimension. -/
@[blueprint "stack_todd_operation_series"]
def stackToddOperationSeries
    {K : Type u} [Field K]
    (Y : StackOver (Spec (CommRingCat.of K)))
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (F : StackFiniteLocallyFreeModule Y.X)
    (r : ℕ)
    (hF : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (F.pullback x).rank t = r)
    : PowerSeries (Module.End ℚ (DirectSum ℤ fun m => rationalChowGroup Y.X m)) :=
  PowerSeries.mk fun j => DirectSum.toModule ℚ ℤ _ fun m =>
    (DirectSum.lof ℚ ℤ (fun d => rationalChowGroup Y.X d) (m - (j : ℤ))).comp
      ((dmStackChernCharacter Y hY).2.1 F r hF j m)

end HodgeAtoms.Stack
