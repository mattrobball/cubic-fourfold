module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».dm_stack_chern_character.chern_operation_total
import all HodgeAtoms.Nodes.«def».dm_stack_chern_character.chern_operation_total
public import HodgeAtoms.Nodes.«def».chern_operations_dm_stacks

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- The total Chern operation acts on the summand `CH_m(Y)_ℚ` by `c_j(F)`. -/
@[blueprint "chern_operation_total_lof"]
theorem chernOperationTotal_lof
    {K : Type u} [Field K]
    (Y : StackOver (Spec (CommRingCat.of K)))
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (F : StackFiniteLocallyFreeModule Y.X)
    (r : ℕ)
    (hF : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (F.pullback x).rank t = r)
    (j : ℕ) (m : ℤ) (γ : rationalChowGroup Y.X m) :
    chernOperationTotal Y hY F r hF j
        (DirectSum.lof ℚ ℤ (fun d => rationalChowGroup Y.X d) m γ) =
      DirectSum.lof ℚ ℤ (fun d => rationalChowGroup Y.X d) (m - (j : ℤ))
        (chernOperationsDMStacks Y hY F r hF j m γ) := by
  simp [chernOperationTotal, DirectSum.toModule_lof]

end HodgeAtoms.Stack
