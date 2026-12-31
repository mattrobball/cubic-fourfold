module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.basis_cycle
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The ℚ-linear extension of the graded flat pullback on basis cycles. -/
@[blueprint "HodgeAtoms.Stack.flatPullbackCycleMap"]
def flatPullbackCycleMap
    {B : Scheme.{u}} [IsLocallyNoetherian B] {X Y : StackOver B}
    (hX : IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (f : StackOver.Hom X Y) (hf : IsFlatMorphismDMStacks f.left)
    (n : ℕ) (hn : IsPureRelativeDimensionDMStacks f.left n)
    (hDim : ∀ (k : ℤ) (V : IntegralClosedSubstack Y),
      V.dimension = WithBot.some (Int.toNat k : ℕ∞) → 0 ≤ k →
      ∀ Z : IntegralClosedSubstack X, IsInverseImageComponent f V Z →
        Z.dimension = WithBot.some (Int.toNat (k + (n : ℤ)) : ℕ∞))
    (k : ℤ) :
    rationalCycleGroupDMStack Y hY.1 hY.2.1 hY.2.2 k →ₗ[ℚ]
      rationalCycleGroupDMStack X hX.1 hX.2.1 hX.2.2 (k + (n : ℤ)) :=
  Finsupp.linearCombination ℚ fun V =>
    flatPullbackBasisCycle hX hY f hf n hn k V.1 V.2.1 V.2.2
      (hDim k V.1 V.2.1 V.2.2)

end HodgeAtoms.Stack
