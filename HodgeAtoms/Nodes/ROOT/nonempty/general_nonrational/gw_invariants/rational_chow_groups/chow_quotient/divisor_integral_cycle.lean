module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.div_support_finite
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.div_height_support
public import HodgeAtoms.Nodes.«def».chow.stack_div
public import HodgeAtoms.Nodes.def.chow.stack_cycles

@[expose] public section

open AlgebraicGeometry TauCeti.AlgebraicGeometry Order

namespace HodgeAtoms.Stack

universe u

/-- The principal divisor has finite support in the expected dimension. -/
@[blueprint "stack_divisor_integral_cycle"]
theorem div_exists_integralCycle {K : Type u} [Field K]
    (X : StackOver (Spec (CommRingCat.of K)))
    (hX : IsDeligneMumford X.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack X ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (k : ℤ) (ξ : StackPoints X.X)
    (hξ : ∃ m : ℕ, @height _ (specializationPreorder (StackPoints X.X)) ξ = m ∧
      (m : ℤ) = k + 1)
    (f : (functionField X.X ξ)ˣ) :
    ∃ α : cyclesOfDimension X.X k, ∀ η, α.1 η = div X.X ξ f η := by
  have hsupp : Set.Finite (Function.support (div X.X ξ f)) :=
    div_support_finite X hX k ξ hξ f
  have hdim : ∀ η, div X.X ξ f η ≠ 0 →
      ∃ m : ℕ, @height _ (specializationPreorder (StackPoints X.X)) η = m ∧ (m : ℤ) = k :=
    div_height_support X hX k ξ hξ f
  refine ⟨⟨⟨div X.X ξ f, fun _ _ => trivial, fun z _ => ⟨Set.univ, Filter.univ_mem, by
    simpa using hsupp⟩⟩, ?_⟩, fun _ => rfl⟩
  intro η hη
  exact hdim η hη

end HodgeAtoms.Stack
