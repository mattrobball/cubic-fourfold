module

public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Basic.Real.Basic

public section

namespace HodgeAtoms

/-- Merge of two monotone real tuples: the appended tuple can be sorted by a permutation
that preserves the internal order of each block, and this permutation is unique when the
two blocks have disjoint ranges. -/
theorem exists_monotone_shuffle {p q : ℕ} {a : Fin p → ℝ} {b : Fin q → ℝ}
    (ha : Monotone a) (hb : Monotone b) :
    ∃ σ : Equiv.Perm (Fin (p + q)),
      Monotone (Fin.append a b ∘ σ) ∧
      StrictMono (σ.symm ∘ Fin.castAdd q) ∧
      StrictMono (σ.symm ∘ Fin.natAdd p) ∧
      (Disjoint (Set.range a) (Set.range b) →
        ∀ τ : Equiv.Perm (Fin (p + q)),
          Monotone (Fin.append a b ∘ τ) →
          StrictMono (τ.symm ∘ Fin.castAdd q) →
          StrictMono (τ.symm ∘ Fin.natAdd p) →
          τ = σ) := by
  -- The sorting permutation orders equal values by increasing original index
  -- (stability), which is exactly what preserves the order inside each block.
  have key : ∀ x y : Fin (p + q), x < y → Fin.append a b x ≤ Fin.append a b y →
      (Tuple.sort (Fin.append a b)).symm x < (Tuple.sort (Fin.append a b)).symm y := by
    intro x y hxy hval
    by_contra hnot
    have hpos : (Tuple.sort (Fin.append a b)).symm y ≤
        (Tuple.sort (Fin.append a b)).symm x := le_of_not_gt hnot
    have hmono := Tuple.monotone_sort (Fin.append a b) hpos
    simp only [Function.comp_apply, Equiv.apply_symm_apply] at hmono
    have heq : Fin.append a b y = Fin.append a b x := le_antisymm hmono hval
    have hstable := Tuple.isStable_sort (Fin.append a b) hpos (by
      simp only [Equiv.apply_symm_apply]
      exact heq)
    simp only [Equiv.apply_symm_apply] at hstable
    exact absurd hstable (not_le.mpr hxy)
  have hcases : ∀ x : Fin (p + q),
      (∃ u : Fin p, x = Fin.castAdd q u) ∨ ∃ v : Fin q, x = Fin.natAdd p v := by
    intro x
    by_cases hx : x.val < p
    · exact Or.inl ⟨⟨x.val, hx⟩, Fin.ext rfl⟩
    · refine Or.inr ⟨⟨x.val - p, ?_⟩, ?_⟩
      · have hxlt := x.isLt
        omega
      · apply Fin.ext
        simp only [Fin.val_natAdd]
        omega
  refine ⟨Tuple.sort (Fin.append a b), Tuple.monotone_sort _, ?_, ?_, ?_⟩
  · intro i j hij
    simp only [Function.comp_apply]
    apply key
    · exact hij
    · simp only [Fin.append_left]
      exact ha hij.le
  · intro i j hij
    simp only [Function.comp_apply]
    apply key
    · exact (Fin.natAdd_lt_natAdd_iff p).mpr hij
    · simp only [Fin.append_right]
      exact hb hij.le
  · intro hdisj τ hτmono hτa hτb
    apply Tuple.eq_sort_iff.mpr
    refine ⟨hτmono, ?_⟩
    intro i j hij heq
    rcases hcases (τ i) with ⟨u, hu⟩ | ⟨u, hu⟩ <;>
      rcases hcases (τ j) with ⟨v, hv⟩ | ⟨v, hv⟩
    · -- both in the `a` block: the inverse strict monotonicity gives `u ≤ v`
      have huv : u ≤ v := by
        by_contra hnot
        have hvlt : v < u := lt_of_not_ge hnot
        have h1 : τ.symm (Fin.castAdd q v) = j := by
          rw [← hv]
          exact Equiv.symm_apply_apply τ j
        have h2 : τ.symm (Fin.castAdd q u) = i := by
          rw [← hu]
          exact Equiv.symm_apply_apply τ i
        have hlt := hτa hvlt
        simp only [Function.comp_apply, h1, h2] at hlt
        exact absurd hlt (not_lt.mpr hij)
      rw [hu, hv]
      exact huv
    · -- `a` value equals a `b` value, contradicting disjoint ranges
      rw [hu, hv, Fin.append_left, Fin.append_right] at heq
      have hau : b v ∈ Set.range a := heq ▸ ⟨u, rfl⟩
      exact ((Set.disjoint_left.mp hdisj hau) ⟨v, rfl⟩).elim
    · rw [hu, hv, Fin.append_right, Fin.append_left] at heq
      have hbv : a v ∈ Set.range b := heq ▸ ⟨u, rfl⟩
      have hav : a v ∈ Set.range a := ⟨v, rfl⟩
      exact ((Set.disjoint_left.mp hdisj hav) hbv).elim
    · -- both in the `b` block
      have huv : u ≤ v := by
        by_contra hnot
        have hvlt : v < u := lt_of_not_ge hnot
        have h1 : τ.symm (Fin.natAdd p v) = j := by
          rw [← hv]
          exact Equiv.symm_apply_apply τ j
        have h2 : τ.symm (Fin.natAdd p u) = i := by
          rw [← hu]
          exact Equiv.symm_apply_apply τ i
        have hlt := hτb hvlt
        simp only [Function.comp_apply, h1, h2] at hlt
        exact absurd hlt (not_lt.mpr hij)
      rw [hu, hv]
      show (Fin.natAdd p u).val ≤ (Fin.natAdd p v).val
      simp only [Fin.val_natAdd]
      exact Nat.add_le_add_left huv p

end HodgeAtoms
