module

public import HodgeAtoms.Nodes.«def».inverse_equivariant_euler_index.big_j_coefficient
public import HodgeAtoms.Nodes.change.descendant_bulk_coefficient
public import Mathlib.Data.Finsupp.Multiset
import all HodgeAtoms.Nodes.«def».inverse_equivariant_euler_index.big_j_coefficient

public section

open scoped LaurentPolynomial

namespace HodgeAtoms

/-- At a nonnegative power of `z` the twisted big J-function is `z` plus its input. -/
theorem twistedBigJCoefficient_of_nonneg {H D I : Type} [Ring H] [Algebra ℂ H] [Zero D]
    [Fintype I] [LinearOrder I]
    (φ : I → H) (deg : I → ℕ) (φdual : I → H) (e : H[T;T⁻¹])
    (corr : ∀ n : ℕ, D → (Fin n → H) → (Fin n → ℕ) → ℂ[T;T⁻¹])
    (d : D) (m : (I ×ₗ (ℕ ×ₗ ℤ)) →₀ ℕ) (p : ℤ) (hp : 0 ≤ p) :
    twistedBigJCoefficient φ deg φdual e corr d m p = by
      classical
      exact (if d = 0 ∧ m = 0 ∧ p = 1 then 1 else 0) +
        ∑ b ∈ m.support, if d = 0 ∧ m = Finsupp.single b 1 ∧
            p = ((ofLex (ofLex b).2).1 : ℤ) then
          LaurentPolynomial.C (φ (ofLex b).1) * LaurentPolynomial.T (ofLex (ofLex b).2).2
        else 0 := by
  classical
  unfold twistedBigJCoefficient
  dsimp only
  rw [ite_eq_left (Or.inr hp), add_zero]

/-- At a negative power of `z` the twisted big J-function is the sum of its correlator terms. -/
theorem twistedBigJCoefficient_of_neg {H D I : Type} [Ring H] [Algebra ℂ H] [Zero D]
    [Fintype I] [LinearOrder I]
    (φ : I → H) (deg : I → ℕ) (φdual : I → H) (e : H[T;T⁻¹])
    (corr : ∀ n : ℕ, D → (Fin n → H) → (Fin n → ℕ) → ℂ[T;T⁻¹])
    (d : D) (m : (I ×ₗ (ℕ ×ₗ ℤ)) →₀ ℕ) (p : ℤ) (hp : p < 0) :
    twistedBigJCoefficient φ deg φdual e corr d m p = by
      classical
      exact if d = 0 ∧ m.degree ≤ 1 then 0 else
        ∑ i, (-1 : H[T;T⁻¹]) ^ ((m.toMultiset.countP
              fun b : I ×ₗ (ℕ ×ₗ ℤ) => decide (Odd (deg (ofLex b).1)) = true) * deg i) *
            (LaurentPolynomial.C (φdual i) * e *
              AddMonoidAlgebra.map (algebraMap ℂ H).toAddMonoidHom
              (descendantBulkCoefficient
                (fun b : I ×ₗ (ℕ ×ₗ ℤ) => decide (Odd (deg (ofLex b).1))) m
                fun word => LaurentPolynomial.C
                    ((-1 : ℂ) ^ (word.map fun b : I ×ₗ (ℕ ×ₗ ℤ) => (ofLex (ofLex b).2).1).sum) *
                  LaurentPolynomial.T
                    (word.map fun b : I ×ₗ (ℕ ×ₗ ℤ) => (ofLex (ofLex b).2).2).sum *
                  corr (word.length + 1) d
                    (Fin.snoc (fun j => φ (ofLex (word.get j)).1) (φ i))
                    (Fin.snoc (fun j => (ofLex (ofLex (word.get j)).2).1)
                      (-p - 1).toNat))) := by
  classical
  unfold twistedBigJCoefficient
  dsimp only
  have h1 : ¬ (d = 0 ∧ m = 0 ∧ p = 1) := by
    rintro ⟨-, -, rfl⟩
    omega
  rw [ite_eq_right h1, Finset.sum_eq_zero, zero_add, zero_add]
  · by_cases h : d = 0 ∧ m.degree ≤ 1
    · rw [ite_eq_left (Or.inl h), ite_eq_left h]
    · rw [ite_eq_right (not_or.mpr ⟨h, not_le.mpr hp⟩), ite_eq_right h]
  · intro b _
    refine ite_eq_right ?_
    rintro ⟨-, -, rfl⟩
    omega

end HodgeAtoms
