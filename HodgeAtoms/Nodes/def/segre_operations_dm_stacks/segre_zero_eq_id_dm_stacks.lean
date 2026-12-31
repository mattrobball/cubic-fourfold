module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».segre_operations_dm_stacks
import HodgeAtoms.Nodes.«def».segre_operations_dm_stacks.rational_chow_finsupp_ext
import HodgeAtoms.Nodes.«def».segre_operations_dm_stacks.segre_zero_cycle_generator

@[expose] public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- For a separated finite-type Deligne–Mumford stack `Y` over a field `K` and a Cartesian
finite locally free module `F` of constant positive rank `r ≥ 1`, the zeroth Segre operation
`s_0(F) : CH_m(Y)_ℚ →ₗ[ℚ] CH_{m - 0}(Y)_ℚ` equals the identity map (transported along
`m = m - 0`). -/
@[blueprint "segre_zero_eq_id_dm_stacks"]
theorem segreZero_eq_id_dm_stacks
    {K : Type u} [Field K]
    (Y : StackOver (Spec (CommRingCat.of K)))
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (F : StackFiniteLocallyFreeModule Y.X)
    (r : ℕ) (hr : 1 ≤ r)
    (hF : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (F.pullback x).rank t = r)
    (m : ℤ) :
    (segreOperationsDMStacks Y hY F r hF).2 0 m =
      (by simp : m = m - ((0 : ℕ) : ℤ)) ▸
        (LinearMap.id : rationalChowGroup Y.X m →ₗ[ℚ] rationalChowGroup Y.X m) := by
  classical
  cases r with
  | zero => omega
  | succ r' =>
      let e := (rationalChowQuotientComparison Y hY m).exists.choose
      apply rationalChowFinsupp_ext
        (rationalEquivalenceSubspace K Y hY m) e
      intro W
      simpa [e, LinearMap.id_apply] using
        segreZero_cycleGenerator Y hY F (r' + 1) hr hF m W

end HodgeAtoms.Stack
