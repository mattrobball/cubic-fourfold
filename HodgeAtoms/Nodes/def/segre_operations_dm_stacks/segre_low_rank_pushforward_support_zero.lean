module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.cycle_pushforward
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reducedImageFactorization
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.cycle_pushforward.api
public section

open CategoryTheory AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- Proper pushforward of a rational cycle whose support components all have reduced image
of dimension at most `m`, in a degree `d > m`, is zero. -/
@[blueprint "segre_low_rank_pushforward_support_zero"]
theorem segreLowRankPushforwardSupportZero {K : Type u} [Field K]
    {X Y : StackOver (Spec (CommRingCat.of K))}
    (hX : IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (f : StackOver.Hom X Y) (hp : IsProperMorphismDMStacks hX hY f)
    (d m : ℤ) (hm0 : 0 ≤ m) (hmd : m < d)
    (γ : rationalCycleGroupDMStack X hX.1 hX.2.1 hX.2.2 d)
    (hsupp : ∀ V ∈ γ.support,
      (Classical.choose (reducedImageFactorization hX hY f hp V.1)).dimension ≤
        WithBot.some (Int.toNat m : ℕ∞)) :
    cyclePushforward hX hY f hp d γ = 0 := by
  classical
  have hγ : γ = ∑ V ∈ γ.support, Finsupp.single V (γ V) := (Finsupp.sum_single γ).symm
  rw [hγ, map_sum]
  refine Finset.sum_eq_zero fun V hV => ?_
  have hnot : ¬ ((Classical.choose
      (reducedImageFactorization hX hY f hp V.1)).dimension =
      WithBot.some (Int.toNat d : ℕ∞) ∧ 0 ≤ d) := by
    rintro ⟨hdim, -⟩
    have hle := hsupp V hV
    rw [hdim] at hle
    have hle' : Int.toNat d ≤ Int.toNat m := by exact_mod_cast hle
    omega
  rw [cyclePushforward_eq, Finsupp.linearCombination_single]
  refine smul_eq_zero_of_right _ ?_
  exact dite_eq_right fun hd => absurd hd hnot

end HodgeAtoms.Stack
