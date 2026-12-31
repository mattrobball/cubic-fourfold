module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».inverse_equivariant_euler_index.big_j_coefficient
import HodgeAtoms.Nodes.«def».inverse_equivariant_euler_index.big_j_coefficient.order.api
import HodgeAtoms.Nodes.change.descendant_bulk_coefficient_smul

public section
open scoped LaurentPolynomial
namespace HodgeAtoms

/-- A sign on the correlators scales the big J coefficient in the same degree,
provided that the sign fixes the degree-zero input terms. -/
theorem twistedBigJCoefficient_smul {H D I : Type} [Ring H] [Algebra ℂ H] [Zero D]
    [Fintype I] [LinearOrder I]
    (φ : I → H) (deg : I → ℕ) (φdual : I → H) (e : H[T;T⁻¹])
    (corr : ∀ n : ℕ, D → (Fin n → H) → (Fin n → ℕ) → ℂ[T;T⁻¹])
    (d : D) (m : (I ×ₗ (ℕ ×ₗ ℤ)) →₀ ℕ) (p : ℤ)
    (c : ℂ) (hc : c = 1 ∨ c = -1) (h0 : d = 0 → c = 1) :
    twistedBigJCoefficient φ deg φdual e (fun n β x k => c • corr n β x k) d m p =
      c • twistedBigJCoefficient φ deg φdual e corr d m p := by
  classical
  rcases hc with rfl | rfl
  · simp
  have hd : d ≠ 0 := fun h => by have := h0 h; norm_num at this
  have hn {J : Type} [LinearOrder J] (odd : J → Bool) (w : J →₀ ℕ)
      (f : List J → ℂ[T;T⁻¹]) :
      descendantBulkCoefficient odd w (fun l => -f l) = -descendantBulkCoefficient odd w f := by
    simpa using descendantBulkCoefficient_smul_of_commute
      (A := ℚ) (fun q x => by simp) odd w (-1) f
  rw [twistedBigJCoefficient_eq, twistedBigJCoefficient_eq]
  dsimp only
  simp only [hd, false_and, false_or, ite_false, Finset.sum_const_zero, zero_add,
    neg_smul, one_smul, mul_neg, hn, AddMonoidAlgebra.map_neg, Finset.sum_neg_distrib]
  split <;> simp [AddMonoidAlgebra.map_neg, hn, Finset.sum_neg_distrib]

end HodgeAtoms
