module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.stack_div
import HodgeAtoms.Nodes.«def».chow.stack_div.api

@[expose] public section

open AlgebraicGeometry TauCeti.AlgebraicGeometry Order

namespace HodgeAtoms.Stack

universe u

/-- The principal divisor vanishes outside the expected dimension. -/
@[blueprint "stack_div_height_support"]
theorem div_height_support {K : Type u} [Field K]
    (X : StackOver (Spec (CommRingCat.of K)))
    (hX : IsDeligneMumford X.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack X ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (k : ℤ) (ξ : StackPoints X.X)
    (hξ : ∃ m : ℕ, @height _ (specializationPreorder (StackPoints X.X)) ξ = m ∧
      (m : ℤ) = k + 1)
    (f : (functionField X.X ξ)ˣ) :
    ∀ η : StackPoints X.X, div X.X ξ f η ≠ 0 →
      ∃ m : ℕ, @height _ (specializationPreorder (StackPoints X.X)) η = m ∧
        (m : ℤ) = k := by
  intro η hne
  obtain ⟨m, hm, hmk⟩ := hξ
  obtain ⟨n, hn, hξn⟩ := div_nonzero_height_succ X hX ξ η ⟨m, hm⟩ f hne
  have hmn : m = n + 1 := by
    have h' : ((m : ℕ) : ℕ∞) = ((n + 1 : ℕ) : ℕ∞) := hm.symm.trans hξn
    exact_mod_cast h'
  exact ⟨n, hn, by omega⟩

end HodgeAtoms.Stack
