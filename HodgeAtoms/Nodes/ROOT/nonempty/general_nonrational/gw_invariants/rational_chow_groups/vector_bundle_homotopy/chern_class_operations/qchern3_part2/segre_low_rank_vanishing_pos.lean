module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».segre_operations_dm_stacks
import HodgeAtoms.Nodes.«def».segre_operations_dm_stacks.rational_chow_finsupp_ext
import HodgeAtoms.Nodes.«def».segre_operations_dm_stacks.segre_low_rank_vanishing_generator
public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- The Segre operations vanish below the relative dimension: for `1 ≤ e < r - 1`
(equivalently `e + 2 ≤ r`), `S_e(F)` is the negative-index Segre operation, zero by
Fulton Proposition 3.1(a)(i). -/
@[blueprint "HodgeAtoms.Stack.segreLowRankVanishing_pos"]
theorem segreLowRankVanishing_pos {K : Type u} [Field K]
    (Y : StackOver (Spec (CommRingCat.of K)))
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (F : StackFiniteLocallyFreeModule Y.X)
    (r' : ℕ)
    (hF : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (F.pullback x).rank t = r' + 1)
    (m : ℤ) (e : ℕ) (γ : rationalChowGroup Y.X m) :
    1 ≤ e → e + 2 ≤ r' + 1 →
      ((segreOperationsDMStacks Y hY F (r' + 1) hF).1 e m) γ = 0 := by
  intro _ he
  have hmap : ((segreOperationsDMStacks Y hY F (r' + 1) hF).1 e m) = 0 := by
    apply rationalChowFinsupp_ext (rationalEquivalenceSubspace K Y hY m)
      (rationalChowQuotientComparison Y hY m).exists.choose
    intro W
    exact (segreLowRankVanishing_generator Y hY F (r' + 1) (Nat.succ_pos r') hF m e he W).trans
      (LinearMap.zero_apply _).symm
  rw [hmap]
  simp

end HodgeAtoms.Stack
