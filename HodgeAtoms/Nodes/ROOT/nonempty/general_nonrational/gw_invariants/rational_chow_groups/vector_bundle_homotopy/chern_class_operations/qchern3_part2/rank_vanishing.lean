module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».segre_operations_dm_stacks
import HodgeAtoms.Nodes.«ROOT».nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.segre_low_rank_vanishing_succ
import HodgeAtoms.Nodes.«ROOT».nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.segre_top_identity_succ
import HodgeAtoms.Nodes.«ROOT».nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.segre_zero_transport
public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Segre operations vanish below the rank and the top Segre operation is the identity. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.rank_vanishing"]
theorem segreOperations_rankVanishing
    {K : Type u} [Field K]
    (Y : StackOver (Spec (CommRingCat.of K)))
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (F : StackFiniteLocallyFreeModule Y.X)
    (r : ℕ)
    (hF : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (F.pullback x).rank t = r)
    (m : ℤ) (e : ℕ) :
    let S := (segreOperationsDMStacks Y hY F r hF).1
    let s := (segreOperationsDMStacks Y hY F r hF).2
    ∀ (hr : 1 ≤ r) (γ : rationalChowGroup Y.X m),
      (e + 2 ≤ r → S e m γ = 0) ∧
      cast (congrArg (rationalChowGroup Y.X)
          (by omega : m + (r : ℤ) - 1 - ((r - 1 : ℕ) : ℤ) = m))
        (S (r - 1) m γ) = γ ∧
      cast (congrArg (rationalChowGroup Y.X)
          (by omega : m - ((0 : ℕ) : ℤ) = m))
        (s 0 m γ) = γ := by
  classical
  simp only
  intro hr γ
  cases r with
  | zero => omega
  | succ r' =>
    refine ⟨?_, ?_, ?_⟩
    · exact segreLowRankVanishing_succ Y hY F r' hF m e γ
    · exact segreTopIdentity_succ Y hY F r' hF m γ
    · exact segreZero_transport Y hY F (r' + 1) hr hF m γ

end HodgeAtoms.Stack
