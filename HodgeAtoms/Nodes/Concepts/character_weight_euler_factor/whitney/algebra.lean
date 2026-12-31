module

public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.BigOperators.NatAntidiagonal
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Ring.Commute
public meta import HodgeAtoms.Blueprint.Attr

public section

namespace HodgeAtoms

/-- Multiplicativity of twisted top Chern polynomials, as pure algebra. Let `c = c' * c''` as
sequences (Cauchy product), with `c'` zero above `a` and `c''` zero above `b`, and let `t` commute
with `c''`. Then the homogenized polynomial of `c` in degree `a + b` is the product of those of
`c'` in degree `a` and of `c''` in degree `b`. -/
theorem twistedTopPolynomial_mul {A : Type*} [Ring A] (c c' c'' : ℕ → A) (t : A) (a b : ℕ)
    (h : ∀ j, c j = ∑ p ∈ Finset.antidiagonal j, c' p.1 * c'' p.2)
    (h' : ∀ i, a < i → c' i = 0) (h'' : ∀ i, b < i → c'' i = 0)
    (ht : ∀ i, Commute t (c'' i)) :
    ∑ j ∈ Finset.range (a + b + 1), c j * t ^ (a + b - j) =
      (∑ i ∈ Finset.range (a + 1), c' i * t ^ (a - i)) *
        ∑ i ∈ Finset.range (b + 1), c'' i * t ^ (b - i) := by
  rw [Finset.sum_mul_sum, ← Finset.sum_product',
    ← Finset.sum_fiberwise_of_maps_to (s := Finset.range (a + 1) ×ˢ Finset.range (b + 1))
      (t := Finset.range (a + b + 1)) (g := fun p => p.1 + p.2)]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [h, Finset.sum_mul]
    symm
    refine Finset.sum_subset_zero_on_sdiff (fun p hp => ?_) (fun p hp => ?_) (fun p hp => ?_)
    · simp only [Finset.mem_filter] at hp
      exact Finset.mem_antidiagonal.mpr hp.2
    · simp only [Finset.mem_sdiff, Finset.mem_antidiagonal, Finset.mem_filter,
        Finset.mem_product, Finset.mem_range, not_and] at hp
      by_cases h1 : a < p.1
      · rw [h' _ h1, zero_mul, zero_mul]
      · by_cases h2 : b < p.2
        · rw [h'' _ h2, mul_zero, zero_mul]
        · exact absurd hp.1 (hp.2 ⟨by omega, by omega⟩)
    · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
      have e : a + b - j = (a - p.1) + (b - p.2) := by omega
      rw [e, pow_add, mul_assoc, mul_assoc, ← mul_assoc (t ^ (a - p.1)),
        ((ht p.2).pow_left (a - p.1)).eq, mul_assoc]
  · intro p hp
    simp only [Finset.mem_product, Finset.mem_range] at hp ⊢
    omega

end HodgeAtoms
