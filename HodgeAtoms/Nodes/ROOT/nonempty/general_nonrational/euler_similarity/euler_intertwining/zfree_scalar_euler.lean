module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.Basic.Complex.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_similarity.euler_intertwining.zfree_scalar_span

public section

namespace HodgeAtoms.BlowupCoefficientRings

/-- A `ℂ`-linear Leibniz operator on a possibly noncommutative `ℂ`-algebra
that kills the image of `polynomialMap (LaurentPolynomial.T 1)` under an
algebra homomorphism from the blowup Laurent completion kills the image of
every `z`-free element. -/
@[blueprint "zfree_scalar_euler_zero"]
theorem leibniz_apply_algHom_eq_zero_of_mem_blowupLaurentZFree
    (r : ℤ) {A : Type} [Ring A] [Algebra ℂ A]
    (Φ : (blowupLaurent ℂ r).1 →ₐ[ℂ] A)
    (D : A →ₗ[ℂ] A)
    (hD : ∀ x y : A, D (x * y) = x * D y + D x * y)
    (h1 : D (Φ ((blowupLaurent ℂ r).presentation.polynomialMap
      (LaurentPolynomial.T 1))) = 0)
    (x : (blowupLaurent ℂ r).1) (hx : x ∈ blowupLaurentZFree ℂ r) :
    D (Φ x) = 0 := by
  have hmul : ∀ m n : ℤ,
      Φ ((blowupLaurent ℂ r).presentation.polynomialMap (LaurentPolynomial.T m)) *
        Φ ((blowupLaurent ℂ r).presentation.polynomialMap (LaurentPolynomial.T n)) =
          Φ ((blowupLaurent ℂ r).presentation.polynomialMap
            (LaurentPolynomial.T (m + n))) := by
    intro m n
    rw [← map_mul, ← map_mul, ← LaurentPolynomial.T_add]
  have hD1 : D 1 = 0 := by
    have h11 := hD (1 : A) 1
    simp only [mul_one, one_mul] at h11
    have h2 : D 1 + D 1 = D 1 + 0 := by
      rw [add_zero]
      exact h11.symm
    exact add_left_cancel h2
  have hneg1 : D (Φ ((blowupLaurent ℂ r).presentation.polynomialMap
      (LaurentPolynomial.T (-1)))) = 0 := by
    have hprod : Φ ((blowupLaurent ℂ r).presentation.polynomialMap
        (LaurentPolynomial.T 1)) *
        Φ ((blowupLaurent ℂ r).presentation.polynomialMap
          (LaurentPolynomial.T (-1))) = 1 := by
      have h := hmul 1 (-1)
      rw [show (1 : ℤ) + (-1) = 0 from by norm_num] at h
      rw [h]
      simp only [LaurentPolynomial.T_zero, map_one]
    have hprodm : Φ ((blowupLaurent ℂ r).presentation.polynomialMap
        (LaurentPolynomial.T (-1))) *
        Φ ((blowupLaurent ℂ r).presentation.polynomialMap
          (LaurentPolynomial.T 1)) = 1 := by
      have h := hmul (-1) 1
      rw [show (-1 : ℤ) + 1 = 0 from by norm_num] at h
      rw [h]
      simp only [LaurentPolynomial.T_zero, map_one]
    have hdiff : Φ ((blowupLaurent ℂ r).presentation.polynomialMap
        (LaurentPolynomial.T 1)) *
        D (Φ ((blowupLaurent ℂ r).presentation.polynomialMap
          (LaurentPolynomial.T (-1)))) = 0 := by
      have h := hD (Φ ((blowupLaurent ℂ r).presentation.polynomialMap
        (LaurentPolynomial.T 1)))
        (Φ ((blowupLaurent ℂ r).presentation.polynomialMap
          (LaurentPolynomial.T (-1))))
      rw [hprod, h1] at h
      simp only [zero_mul, add_zero] at h
      rw [hD1] at h
      exact h.symm
    have hcan : Φ ((blowupLaurent ℂ r).presentation.polynomialMap
        (LaurentPolynomial.T (-1))) *
        (Φ ((blowupLaurent ℂ r).presentation.polynomialMap
          (LaurentPolynomial.T 1)) *
          D (Φ ((blowupLaurent ℂ r).presentation.polynomialMap
            (LaurentPolynomial.T (-1))))) =
        Φ ((blowupLaurent ℂ r).presentation.polynomialMap
          (LaurentPolynomial.T (-1))) * 0 :=
      congrArg (fun y : A => Φ ((blowupLaurent ℂ r).presentation.polynomialMap
        (LaurentPolynomial.T (-1))) * y) hdiff
    rw [← mul_assoc, hprodm, one_mul, mul_zero] at hcan
    exact hcan
  have hnat : ∀ n : ℕ, D (Φ ((blowupLaurent ℂ r).presentation.polynomialMap
      (LaurentPolynomial.T (n : ℤ)))) = 0 := by
    intro n
    induction n with
    | zero =>
      simp only [Nat.cast_zero, LaurentPolynomial.T_zero, map_one]
      exact hD1
    | succ n ih =>
      rw [show ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 from by push_cast; ring,
        ← hmul (n : ℤ) 1, hD, ih, h1]
      simp
  have hneg : ∀ n : ℕ, D (Φ ((blowupLaurent ℂ r).presentation.polynomialMap
      (LaurentPolynomial.T (-(n : ℤ))))) = 0 := by
    intro n
    induction n with
    | zero =>
      simp only [Nat.cast_zero, neg_zero, LaurentPolynomial.T_zero, map_one]
      exact hD1
    | succ n ih =>
      rw [show (-(((n + 1 : ℕ) : ℤ))) = (-(n : ℤ)) + (-1) from by push_cast; ring,
        ← hmul (-(n : ℤ)) (-1), hD, ih, hneg1]
      simp
  have hT : ∀ k : ℤ, D (Φ ((blowupLaurent ℂ r).presentation.polynomialMap
      (LaurentPolynomial.T k))) = 0 := by
    intro k
    obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg k
    · exact hnat n
    · exact hneg n
  have hxspan : x ∈ Submodule.span ℂ (Set.range fun k : ℤ =>
      (blowupLaurent ℂ r).presentation.polynomialMap (LaurentPolynomial.T k)) :=
    blowupLaurentZFree_mem_span_range_polynomialMap_T ℂ r x hx
  have hle : Submodule.span ℂ (Set.range fun k : ℤ =>
      (blowupLaurent ℂ r).presentation.polynomialMap (LaurentPolynomial.T k)) ≤
      LinearMap.ker (D.comp Φ.toLinearMap) := by
    rw [Submodule.span_le]
    rintro y ⟨k, rfl⟩
    exact hT k
  have hxker := hle hxspan
  rw [LinearMap.mem_ker] at hxker
  exact hxker

end HodgeAtoms.BlowupCoefficientRings
