module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chern_operations_dm_stacks
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_vanishing_section_quotient
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_operation_rank_bound
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.dm_stack_nowhere_vanishing_section.dm_stack_nowhere_vanishing_section

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- The top Chern operation of a finite locally free module `F` of constant rank `r` on a
separated finite-type Deligne–Mumford stack `Y` over a field vanishes on every rational Chow
group whenever `F` has a section that is nowhere vanishing: `c_r(F) ∩ γ = 0` for every `m` and
every `γ ∈ CH_m(Y)_ℚ`. The section and its nowhere-vanishing condition are read on the small
étale restriction of `F` via `stackFiniteLocallyFree_toEtale` and `IsNowhereVanishing`. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_vanishing"]
theorem chernVanishing :
    (∀ {K : Type u} [Field K],
    let B := Spec (CommRingCat.of K)
    let Good (X : StackOver B) := IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack X
    ∀ (Y : StackOver B) (hY : Good Y)
      (F : StackFiniteLocallyFreeModule Y.X)
      (r : ℕ)
      (hF : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
        (F.pullback x).rank t = r)
      (hlf : (stackFiniteLocallyFree_toEtale F).IsLocallyFree)
      (ξ : (stackFiniteLocallyFree_toEtale F).sections),
      IsNowhereVanishing ⟨Y, hY⟩ ⟨stackFiniteLocallyFree_toEtale F, hlf⟩ ξ →
      ∀ (m : ℤ) (γ : rationalChowGroup Y.X m),
        chernOperationsDMStacks Y hY F r hF r m γ = 0) := by
  intro K hK
  dsimp only
  intro Y hY F r hF hlf ξ hξ m γ
  obtain ⟨hzero, hreduce⟩ :=
    chernVanishingSectionQuotient Y hY F r hF hlf ξ hξ
  by_cases hr0 : r = 0
  · exact hzero hr0 m γ
  · have hr : 1 ≤ r := Nat.one_le_iff_ne_zero.mpr hr0
    obtain ⟨Q, hQ, hEq⟩ := hreduce hr
    rw [hEq m γ]
    have hlt : r - 1 < r := by omega
    exact chernOperationRankBound Y hY Q (r - 1) hQ r hlt m γ

end HodgeAtoms.Stack
