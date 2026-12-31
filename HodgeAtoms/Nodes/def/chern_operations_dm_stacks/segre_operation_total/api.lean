module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chern_operations_dm_stacks.segre_operation_total
import all HodgeAtoms.Nodes.«def».chern_operations_dm_stacks.segre_operation_total
public import HodgeAtoms.Nodes.«def».segre_operations_dm_stacks
public import TauCeti.AlgebraicGeometry.VectorBundle.Rank

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- The total Segre operation acts on the summand `CH_m(Y)_ℚ` by `s_j(F)`. -/
@[blueprint "segre_operation_total_lof"]
theorem segreOperationTotal_lof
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
    segreOperationTotal Y hY F r hF j
        (DirectSum.lof ℚ ℤ (fun d => rationalChowGroup Y.X d) m γ) =
      DirectSum.lof ℚ ℤ (fun d => rationalChowGroup Y.X d) (m - (j : ℤ))
        ((segreOperationsDMStacks Y hY F r hF).2 j m γ) := by
  simp [segreOperationTotal, DirectSum.toModule_lof]

end HodgeAtoms.Stack
