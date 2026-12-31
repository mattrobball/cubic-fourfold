module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.chart_push_coefficient
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.cycle_pushforward
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.cycle_pushforward.api

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- The proper pushforward of the generator `[W']` evaluates at the index of `V'` to exactly
the chart pushforward coefficient of `(W', V')`: the pushforward of a generator is a single
generator at the reduced image, so the coefficient is the explicit degree times the ratio of
generic stabilizer orders when the dimensions match, and `0` otherwise. -/
@[blueprint "stack_flat_proper_chart_push_coefficient_eq"]
theorem chartPushCoefficient_eq {K : Type u} [Field K]
    {X Y : StackOver (Spec (CommRingCat.of K))}
    (hX : IsDeligneMumford X.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack X ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (hY : IsDeligneMumford Y.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (p : StackOver.Hom X Y) (hp : IsProperMorphismDMStacks hX hY p) (k : ℤ)
    (w : {W' : IntegralClosedSubstack X //
      W'.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k})
    (v : {V' : IntegralClosedSubstack Y //
      V'.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k}) :
    cyclePushforward hX hY p hp k (Finsupp.single w 1) v =
      chartPushCoefficient hX hY p hp k w.1 v.1 := by
  rcases w with ⟨W', hW'⟩
  rcases v with ⟨V'', hV''⟩
  rw [cyclePushforward_eq]
  unfold chartPushCoefficient
  simp only [Finsupp.linearCombination_single, one_smul]
  by_cases hVe : (Classical.choose (reducedImageFactorization hX hY p hp W')) = V''
  · subst hVe
    by_cases hdim : (Classical.choose (reducedImageFactorization hX hY p hp W')).dimension =
      WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k
    · have hIdx : (⟨Classical.choose (reducedImageFactorization hX hY p hp W'), hdim⟩ :
          {W'' : IntegralClosedSubstack Y //
            W''.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k}) =
          ⟨Classical.choose (reducedImageFactorization hX hY p hp W'), hV''⟩ :=
        Subtype.ext rfl
      rw [dite_eq_left hdim, dite_eq_left ⟨rfl, hdim.1, hW'.1, hdim.2⟩, hIdx,
        Finsupp.single_eq_same]
    · rw [dite_eq_right hdim]
      split
      · next hc => exact absurd ⟨hc.2.1, hc.2.2.2⟩ hdim
      · rfl
  · by_cases hdim : (Classical.choose (reducedImageFactorization hX hY p hp W')).dimension =
      WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k
    · rw [dite_eq_left hdim,
        Finsupp.single_eq_of_ne' (fun hc => hVe (Subtype.ext_iff.mp hc))]
      split
      · next hc => exact absurd hc.1 hVe
      · rfl
    · rw [dite_eq_right hdim]
      split
      · next hc => exact absurd ⟨hc.2.1, hc.2.2.2⟩ hdim
      · rfl

end HodgeAtoms.Stack
