module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».dm_stack_chern_character
public import Mathlib.RingTheory.PowerSeries.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.stack_todd_operation_series
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.stack_todd_operation_series

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- The coefficient of each degree uses the Todd component of the original bundle. -/
@[blueprint "stack_todd_operation_series_def"]
theorem stackToddOperationSeries_def
    {K : Type u} [Field K]
    (Y : StackOver (Spec (CommRingCat.of K)))
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (F : StackFiniteLocallyFreeModule Y.X)
    (r : ℕ)
    (hF : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (F.pullback x).rank t = r)
    : stackToddOperationSeries Y hY F r hF =
      PowerSeries.mk fun j => DirectSum.toModule ℚ ℤ _ fun m =>
        (DirectSum.lof ℚ ℤ (fun d => rationalChowGroup Y.X d) (m - (j : ℤ))).comp
          ((dmStackChernCharacter Y hY).2.1 F r hF j m) := by
  rfl

end HodgeAtoms.Stack
