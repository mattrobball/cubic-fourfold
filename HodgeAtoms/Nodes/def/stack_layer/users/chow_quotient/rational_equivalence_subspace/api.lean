module

public import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.rational_equivalence_subspace
import all HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.rational_equivalence_subspace

public section

open CategoryTheory AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- Unfolding equation for `rationalEquivalenceSubspace`. -/
theorem rationalEquivalenceSubspace_eq (K : Type u) [Field K]
    (X : StackOver (Spec (CommRingCat.of K)))
    (hX : IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (k : ℤ) :
    rationalEquivalenceSubspace K X hX k =
      Submodule.span ℚ
        { z : rationalCycleGroupDMStack X hX.1 hX.2.1 hX.2.2 k |
          ∃ (W : IntegralClosedSubstack X)
            (hW : W.dimension = if 0 ≤ k + 1 then ((k + 1).toNat : WithBot ℕ∞) else ⊥)
            (ν : normalizationDatum X W)
            (f : (substackFunctionField X W)ˣ),
            z = cyclePushforward
              ⟨ν.sourceWhole.isDeligneMumford, ν.sourceWhole.isSeparated,
                ν.sourceWhole.isFiniteType⟩
              hX
              (show ν.source.toOver ⟶ X.toOver from ν.nu ≫ ClosedSubstack.inclusionOver X W.W)
              (normalization_pushforward_proper X W ν)
              k
              (principalDivisor K X k W hW ν f) } := by
  rfl

end HodgeAtoms.Stack
