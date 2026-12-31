module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.preserves_rat_equiv
public import Mathlib.LinearAlgebra.Quotient.Basic

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Flat pullback in the presentation of rational Chow groups by cycles modulo rational
equivalence. It is induced by the linear extension of the full inverse-image basis cycle. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback"]
def FlatPullback
    (K : Type u) [Field K] {X Y : StackOver (Spec (CommRingCat.of K))}
    (hX : IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (f : StackOver.Hom X Y) (hf : IsFlatMorphismDMStacks f.left)
    (n : ℕ) (hn : IsPureRelativeDimensionDMStacks f.left n)
    (k : ℤ) :
    (rationalCycleGroupDMStack Y hY.1 hY.2.1 hY.2.2 k ⧸
      rationalEquivalenceSubspace K Y hY k) →ₗ[ℚ]
    (rationalCycleGroupDMStack X hX.1 hX.2.1 hX.2.2 (k + (n : ℤ)) ⧸
      rationalEquivalenceSubspace K X hX (k + (n : ℤ))) :=
  (rationalEquivalenceSubspace K Y hY k).mapQ
    (rationalEquivalenceSubspace K X hX (k + (n : ℤ)))
    (flatPullbackCycleMap hX hY f hf n hn (private_decl% (flat_pullback_dimension_over_field K hX hY f hf n hn)) k)
    (private_decl% (flat_pullback_preserves_rat_equiv K hX hY f hf n hn k))

end HodgeAtoms.Stack
