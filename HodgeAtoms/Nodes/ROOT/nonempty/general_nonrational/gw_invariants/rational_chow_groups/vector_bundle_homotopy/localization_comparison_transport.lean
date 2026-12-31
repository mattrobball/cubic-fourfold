module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback.api.rational_chow_flat_pullback_def
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.closed_substack_open_complement
public import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- For the open complement in the localization sequence, the degree-zero Chow flat
pullback is the transport of the rational-cycle restriction through the quotient
comparisons, as in the definition of `rationalChowFlatPullback`. -/
@[blueprint "localization_comparison_transport"]
theorem chowLocalizationComparisonTransport
    {K : Type u} [Field K] (X : StackOver (Spec (CommRingCat.of K))) (Z₀ : ClosedSubstack X.X)
    (hX : IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (hU : IsDeligneMumford (Z₀.openComplement X).1.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack (Z₀.openComplement X).1 ∧
        dmFiniteTypeProperStacks.IsFiniteTypeStack (Z₀.openComplement X).1)
    (hj : IsFlatMorphismDMStacks (Z₀.openComplement X).2.left)
    (hjdim : IsPureRelativeDimensionDMStacks (Z₀.openComplement X).2.left 0)
    (k : ℤ) :
    let U := (Z₀.openComplement X).1
    let j := (Z₀.openComplement X).2
    let eX := (rationalChowQuotientComparison X hX k).exists.choose
    let eU := (rationalChowQuotientComparison U hU k).exists.choose
    let restrict : (rationalCycleGroupDMStack X hX.1 hX.2.1 hX.2.2 k ⧸
        rationalEquivalenceSubspace K X hX k) →ₗ[ℚ]
      (rationalCycleGroupDMStack U hU.1 hU.2.1 hU.2.2 k ⧸
        rationalEquivalenceSubspace K U hU k) :=
      cast (congrArg (fun d => (rationalCycleGroupDMStack X hX.1 hX.2.1 hX.2.2 k ⧸
          rationalEquivalenceSubspace K X hX k) →ₗ[ℚ]
        (rationalCycleGroupDMStack U hU.1 hU.2.1 hU.2.2 d ⧸
          rationalEquivalenceSubspace K U hU d)) (Int.add_zero k))
        (FlatPullback K hU hX j hj 0 hjdim k)
    let chowRestrict :=
      cast (congrArg (fun d => rationalChowGroup X.X k →ₗ[ℚ] rationalChowGroup U.X d)
        (Int.add_zero k))
        (rationalChowFlatPullback hU hX j hj 0 hjdim k)
    chowRestrict = eU.toLinearMap.comp (restrict.comp eX.symm.toLinearMap) := by
  cases k <;> simp only [rationalChowFlatPullback_def] <;> ext x <;> simp

end HodgeAtoms.Stack
