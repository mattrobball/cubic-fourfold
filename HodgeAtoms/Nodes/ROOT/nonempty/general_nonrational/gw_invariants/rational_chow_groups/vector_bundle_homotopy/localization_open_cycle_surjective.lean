module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.closed_substack_open_complement
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback

public noncomputable section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Step of localization surjectivity: if every basis cycle of the open complement is a
cycle-level flat pullback of a basis cycle of the ambient stack, then the cycle-level flat
pullback is surjective. -/
@[blueprint "localization_open_cycle_surjective"]
theorem chowLocalizationOpenCycleSurjective
    {K : Type u} [Field K] (X : StackOver (Spec (CommRingCat.of K))) (Z₀ : ClosedSubstack X.X)
    (hX : IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (hU : IsDeligneMumford (Z₀.openComplement X).1.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack (Z₀.openComplement X).1 ∧
        dmFiniteTypeProperStacks.IsFiniteTypeStack (Z₀.openComplement X).1)
    (hj : IsFlatMorphismDMStacks (Z₀.openComplement X).2.left)
    (hjdim : IsPureRelativeDimensionDMStacks (Z₀.openComplement X).2.left 0)
    (k : ℤ)
    (h : ∀ (W : {W : IntegralSubstack.IntegralClosedSubstack (Z₀.openComplement X).1 //
        W.dimension = WithBot.some (Int.toNat (k + (0 : ℤ)) : ℕ∞) ∧ 0 ≤ k + (0 : ℤ)}),
      ∃ (V : {V : IntegralSubstack.IntegralClosedSubstack X //
          V.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k}),
        flatPullbackCycleMap hU hX (Z₀.openComplement X).2 hj 0 hjdim
            (flat_pullback_dimension_over_field K hU hX (Z₀.openComplement X).2 hj 0 hjdim)
            k (Finsupp.single V 1) =
          Finsupp.single W 1) :
    Function.Surjective (flatPullbackCycleMap hU hX (Z₀.openComplement X).2 hj 0 hjdim
      (flat_pullback_dimension_over_field K hU hX (Z₀.openComplement X).2 hj 0 hjdim) k) := by
  choose V hV using h
  intro δ
  induction δ using Finsupp.induction_linear with
  | zero =>
    exact ⟨0, by simp⟩
  | add p q hp hq =>
    obtain ⟨εₚ, hεₚ⟩ := hp
    obtain ⟨εq, hεq⟩ := hq
    exact ⟨εₚ + εq, by rw [map_add, hεₚ, hεq]⟩
  | single W c =>
    use c • Finsupp.single (V W) 1
    rw [map_smul, hV W, Finsupp.smul_single_one]

end HodgeAtoms.Stack
