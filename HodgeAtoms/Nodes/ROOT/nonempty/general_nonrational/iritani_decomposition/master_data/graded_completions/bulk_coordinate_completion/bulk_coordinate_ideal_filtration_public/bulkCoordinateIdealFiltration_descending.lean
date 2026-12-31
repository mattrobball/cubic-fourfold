module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Ideal

@[expose] public section

namespace HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.bulk_coordinate_ideal_filtration

universe u v


@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.bulk_coordinate_ideal_filtration.descending"]
theorem bulkCoordinateIdealFiltration_descending
    {P : Type*} [Ring P]
    (b : ℕ+ → P)
    (n : ℕ+) :
    Ideal.span
        {x | (∃ i : {a : ℕ+ // a ≤ n + 1},
                b i.1 ^ ((n + 1 : ℕ+) : ℕ) = x) ∨
          ∃ a : {a : ℕ+ // n + 1 < a}, b a.1 = x} ≤
      Ideal.span
        {x | (∃ i : {a : ℕ+ // a ≤ n}, b i.1 ^ (n : ℕ) = x) ∨
          ∃ a : {a : ℕ+ // n < a}, b a.1 = x} := by
  apply Ideal.span_le.mpr
  intro x hx
  change (∃ i : {a : ℕ+ // a ≤ n + 1},
      b i.1 ^ ((n + 1 : ℕ+) : ℕ) = x) ∨
    ∃ a : {a : ℕ+ // n + 1 < a}, b a.1 = x at hx
  rcases hx with hpow | htail
  · rcases hpow with ⟨i, rfl⟩
    by_cases hi : i.1 ≤ n
    · have old_power : b i.1 ^ (n : ℕ) ∈
          Ideal.span
            {x | (∃ j : {a : ℕ+ // a ≤ n}, b j.1 ^ (n : ℕ) = x) ∨
              ∃ a : {a : ℕ+ // n < a}, b a.1 = x} := by
        apply Ideal.subset_span
        change (∃ j : {a : ℕ+ // a ≤ n},
            b j.1 ^ (n : ℕ) = b i.1 ^ (n : ℕ)) ∨ _
        exact Or.inl ⟨⟨i.1, hi⟩, rfl⟩
      have exponent_succ : ((n + 1 : ℕ+) : ℕ) = (n : ℕ) + 1 := by
        simp
      rw [exponent_succ, pow_succ']
      exact Ideal.mul_mem_left _ (b i.1) old_power
    · have hi_tail : n < i.1 := lt_of_not_ge hi
      have old_generator : b i.1 ∈
          Ideal.span
            {x | (∃ j : {a : ℕ+ // a ≤ n}, b j.1 ^ (n : ℕ) = x) ∨
              ∃ a : {a : ℕ+ // n < a}, b a.1 = x} := by
        apply Ideal.subset_span
        change (∃ j : {a : ℕ+ // a ≤ n}, _) ∨
          ∃ a : {a : ℕ+ // n < a}, b a.1 = b i.1
        exact Or.inr ⟨⟨i.1, hi_tail⟩, rfl⟩
      have exponent_succ : ((n + 1 : ℕ+) : ℕ) = (n : ℕ) + 1 := by
        simp
      rw [exponent_succ, pow_succ]
      exact Ideal.mul_mem_left _ (b i.1 ^ (n : ℕ)) old_generator
  · rcases htail with ⟨a, rfl⟩
    have n_lt_succ : n < n + 1 := by
      change (n : ℕ) < ((n + 1 : ℕ+) : ℕ)
      simp
    have old_tail : n < a.1 := lt_trans n_lt_succ a.2
    apply Ideal.subset_span
    change (∃ j : {a : ℕ+ // a ≤ n}, _) ∨
      ∃ j : {a : ℕ+ // n < a}, b j.1 = b a.1
    exact Or.inr ⟨⟨a.1, old_tail⟩, rfl⟩


end HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.bulk_coordinate_ideal_filtration
