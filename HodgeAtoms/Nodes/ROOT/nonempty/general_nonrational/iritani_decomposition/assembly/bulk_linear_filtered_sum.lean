module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.RingTheory.Ideal.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Module.Submodule.Basic


public section

namespace HodgeAtoms

/-- An additive map continuous for two ideal filtrations transports sums defined
by finite support modulo each filtration ideal. At every target level the mapped
terms have finite support modulo that ideal, and every finite sum containing this
support agrees with the mapped sum modulo the ideal. -/
theorem map_filteredSum_of_control
    {A B ι : Type*} [Ring A] [Ring B] (F : ℕ → Ideal A) (G : ℕ → Ideal B)
    (σ : A →+ B) (hσ : ∀ n, ∃ m, ∀ x ∈ F m, σ x ∈ G n)
    (t : ι → A) (x : A)
    (hfin : ∀ m, {i | t i ∉ F m}.Finite)
    (hsum : ∀ m (s : Finset ι), (∀ i, t i ∉ F m → i ∈ s) →
      x - ∑ i ∈ s, t i ∈ F m) :
    (∀ n, {i | σ (t i) ∉ G n}.Finite) ∧
    ∀ n (s : Finset ι), (∀ i, σ (t i) ∉ G n → i ∈ s) →
      σ x - ∑ i ∈ s, σ (t i) ∈ G n := by
  classical
  constructor
  · intro n
    obtain ⟨m, hm⟩ := hσ n
    exact (hfin m).subset fun i hi h => hi (hm (t i) h)
  · intro n s hs
    obtain ⟨m, hm⟩ := hσ n
    let u := s ∪ (hfin m).toFinset
    have hsu : s ⊆ u := Finset.subset_union_left
    have hx := hm _ (hsum m u fun i hi =>
      Finset.mem_union_right s ((hfin m).mem_toFinset.mpr hi))
    rw [map_sub, map_sum] at hx
    have htail : (∑ i ∈ u \ s, σ (t i)) ∈ G n := by
      apply (G n).sum_mem
      intro i hi
      exact of_not_not fun h => (Finset.mem_sdiff.mp hi).2 (hs i h)
    rw [Finset.sum_sdiff_eq_sub hsu] at htail
    have h := (G n).add_mem hx htail
    rw [sub_add_sub_cancel] at h
    exact h

end HodgeAtoms
