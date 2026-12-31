module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».segre_operations_dm_stacks
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient
public import HodgeAtoms.Nodes.«def».stack_finite_locally_free_module
public import Mathlib.Algebra.DirectSum.Module
public import TauCeti.AlgebraicGeometry.VectorBundle.Rank

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- The Segre operation `s_j(F)` as an endomorphism of the total rational Chow group
`CH_*(Y)_ℚ = ⨁_m CH_m(Y)_ℚ`: on the summand `CH_m(Y)_ℚ` it is `s_j(F)` followed by the inclusion
of the summand `CH_{m - j}(Y)_ℚ`. -/
@[blueprint "segre_operation_total"]
def segreOperationTotal
    {K : Type u} [Field K]
    (Y : StackOver (Spec (CommRingCat.of K)))
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (F : StackFiniteLocallyFreeModule Y.X)
    (r : ℕ)
    (hF : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (F.pullback x).rank t = r)
    (j : ℕ) :
    Module.End ℚ (DirectSum ℤ fun m => rationalChowGroup Y.X m) :=
  DirectSum.toModule ℚ ℤ _ fun m =>
    (DirectSum.lof ℚ ℤ (fun d => rationalChowGroup Y.X d) (m - (j : ℤ))).comp
      ((segreOperationsDMStacks Y hY F r hF).2 j m)

end HodgeAtoms.Stack
