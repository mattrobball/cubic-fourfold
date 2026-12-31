module

public import HodgeAtoms.Nodes.«def».inverse_equivariant_euler_index.big_j_coefficient
import HodgeAtoms.Nodes.«def».inverse_equivariant_euler_index.big_j_coefficient.terms.api
import HodgeAtoms.Nodes.change.descendant_bulk_coefficient.words.api

public section

open scoped LaurentPolynomial

namespace HodgeAtoms

/-- The twisted big J-function has no monomial with a repeated odd coordinate. -/
theorem twistedBigJCoefficient_of_repeated {H D I : Type} [Ring H] [Algebra ℂ H] [Zero D]
    [Fintype I] [LinearOrder I]
    (φ : I → H) (deg : I → ℕ) (φdual : I → H) (e : H[T;T⁻¹])
    (corr : ∀ n : ℕ, D → (Fin n → H) → (Fin n → ℕ) → ℂ[T;T⁻¹])
    (d : D) (m : (I ×ₗ (ℕ ×ₗ ℤ)) →₀ ℕ)
    (h : ∃ b, Odd (deg (ofLex b).1 : ℤ) ∧ 1 < m b) (p : ℤ) :
    twistedBigJCoefficient φ deg φdual e corr d m p = 0 := by
  classical
  obtain ⟨b, hb, hm⟩ := h
  rcases le_or_gt 0 p with hp | hp
  · rw [twistedBigJCoefficient_of_nonneg _ _ _ _ _ _ _ _ hp, ite_eq_right, zero_add]
    · refine Finset.sum_eq_zero fun a _ => ite_eq_right ?_
      rintro ⟨-, rfl, -⟩
      rw [Finsupp.single_apply] at hm
      split_ifs at hm <;> omega
    · rintro ⟨-, rfl, -⟩
      exact absurd hm (by simp)
  · rw [twistedBigJCoefficient_of_neg _ _ _ _ _ _ _ _ hp]
    refine ite_eq_left_iff.mpr fun _ => Finset.sum_eq_zero fun i _ => ?_
    rw [descendantBulkCoefficient_of_repeated _ _ _ ⟨b, Finsupp.mem_support_iff.mpr (by omega),
      decide_eq_true (Int.odd_natCast _ |>.mp hb), hm⟩]
    simp

end HodgeAtoms
