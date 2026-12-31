module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

public section

open scoped BigOperators

@[blueprint "ROOT.nonempty.general_nonrational.base_map_injective.recentered_pullback_complex_pairings.least_energy_injectivity.least_energy_coefficient_formula.constant_term_formal_exponential.energy_factor_length_bound"]
theorem energy_factor_length_bound
    {M : Type*} [AddCommMonoid M] (ω : M → ℝ)
    (hω_add : ∀ a b, ω (a + b) = ω a + ω b)
    (hω_zero : ω 0 = 0)
    (hω_pos : ∀ a, a ≠ 0 → 0 < ω a)
    (hω_finite : ∀ E, {a : M | ω a ≤ E}.Finite) :
    ∀ δ, ∃ N : ℕ, ∀ n (f : Fin n → M),
      (∀ i, f i ≠ 0) → (∑ i, f i = δ) → n ≤ N := by
  intro δ
  classical
  let S : Finset M := (hω_finite (ω δ)).toFinset.filter fun a => a ≠ 0
  let W : Finset ℝ := insert 1 (S.image ω)
  have hWne : W.Nonempty := by simp [W]
  let ε : ℝ := W.min' hWne
  have hWpos : ∀ x ∈ W, 0 < x := by
    intro x hx
    change x ∈ insert 1 (S.image ω) at hx
    simp only [Finset.mem_insert] at hx
    rcases hx with hx | hx
    · simp [hx]
    · rcases Finset.mem_image.mp hx with ⟨a, ha, rfl⟩
      exact hω_pos a (Finset.mem_filter.mp ha).2
  have hεmem : ε ∈ W := by
    dsimp [ε]
    exact Finset.min'_mem W hWne
  have hεpos : 0 < ε := hWpos ε hεmem
  obtain ⟨N, hN⟩ := exists_nat_gt (ω δ / ε)
  refine ⟨N, ?_⟩
  intro n f hfnz hsum
  let e : M →+ ℝ :=
    { toFun := ω
      map_zero' := hω_zero
      map_add' := hω_add }
  have hmap : ω (∑ i : Fin n, f i) = ∑ i : Fin n, ω (f i) := by
    exact map_sum e f Finset.univ
  have htotal : (∑ i : Fin n, ω (f i)) = ω δ := by
    rw [← hsum]
    exact hmap.symm
  have hterm_le (i : Fin n) : ω (f i) ≤ ω δ := by
    rw [← htotal]
    exact Finset.single_le_sum (fun j _ => (hω_pos (f j) (hfnz j)).le)
      (Finset.mem_univ i)
  have hterm_mem (i : Fin n) : f i ∈ S := by
    apply Finset.mem_filter.mpr
    constructor
    · exact (hω_finite (ω δ)).mem_toFinset.mpr (hterm_le i)
    · exact hfnz i
  have hWmem (i : Fin n) : ω (f i) ∈ W := by
    change ω (f i) ∈ insert 1 (S.image ω)
    exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨f i, hterm_mem i, rfl⟩)
  have hε_le (i : Fin n) : ε ≤ ω (f i) := by
    calc
      ε = W.min' hWne := rfl
      _ ≤ ω (f i) := Finset.min'_le W _ (hWmem i)
  have hlower : (n : ℝ) * ε ≤ ω δ := by
    calc
      (n : ℝ) * ε = ∑ i : Fin n, ε := by simp
      _ ≤ ∑ i : Fin n, ω (f i) := by
        apply Finset.sum_le_sum
        intro i hi
        exact hε_le i
      _ = ω δ := htotal
  have hratio : (n : ℝ) ≤ ω δ / ε := (le_div_iff₀ hεpos).2 hlower
  have hNreal : (ω δ / ε) < (N : ℝ) := by exact_mod_cast hN
  have hlt : (n : ℝ) < (N : ℝ) := hratio.trans_lt hNreal
  exact Nat.le_of_lt (by exact_mod_cast hlt)
