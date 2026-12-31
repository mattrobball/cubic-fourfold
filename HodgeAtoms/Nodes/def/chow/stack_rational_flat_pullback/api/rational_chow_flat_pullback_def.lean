module

public import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback
import all HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback

public section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- The defining transport formula for the rational Chow flat pullback. -/
@[blueprint "rational_chow_flat_pullback_def"]
theorem rationalChowFlatPullback_def
    {K : Type u} [Field K] {X Y : StackOver (Spec (CommRingCat.of K))}
    (hX : IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (g : StackOver.Hom X Y) (hg : IsFlatMorphismDMStacks g.left)
    (n : ℕ) (hn : IsPureRelativeDimensionDMStacks g.left n) (k : ℤ) :
    rationalChowFlatPullback hX hY g hg n hn k =
      let eY := (rationalChowQuotientComparison Y hY k).exists.choose
      let eX := (rationalChowQuotientComparison X hX (k + (n : ℤ))).exists.choose
      eX.toLinearMap ∘ₗ FlatPullback K hX hY g hg n hn k ∘ₗ eY.symm.toLinearMap := by
  rfl

end HodgeAtoms.Stack
