module
public import HodgeAtoms.Nodes.«def».chow.stack_rational_pushforward
public import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.rational_equivalence_subspace.api
import all HodgeAtoms.Nodes.«def».chow.stack_rational_pushforward
public section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- The defining formula for proper pushforward on rational Chow groups. -/
@[blueprint "chowProperPushforward_def"]
theorem chowProperPushforward_def
    (K : Type u) [Field K] (k : ℤ)
    {X Y : StackOver (Spec (CommRingCat.of K))}
    (hX : IsDeligneMumford X.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack X ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (hY : IsDeligneMumford Y.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (p : StackOver.Hom X Y) (hp : IsProperMorphismDMStacks hX hY p) :
    chowProperPushforward K k hX hY p hp =
      let R := rationalEquivalenceSubspace K X hX k
      let S := rationalEquivalenceSubspace K Y hY k
      let pCyc := cyclePushforward hX hY p hp k
      have descends : R ≤ S.comap pCyc := by
        dsimp only [R]
        rw [rationalEquivalenceSubspace_eq]
        apply Submodule.span_le.mpr
        rintro _ ⟨W, hW, ν, f, rfl⟩
        exact principal_divisor_pushforward hX hY p hp k W hW ν f
      let eX := (rationalChowQuotientComparison X hX k).exists.choose
      let eY := (rationalChowQuotientComparison Y hY k).exists.choose
      eY.toLinearMap.comp ((R.mapQ S pCyc descends).comp eX.symm.toLinearMap) := by
  rfl

end HodgeAtoms.Stack
