module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.jacobian.ramified_entry
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.jacobian.graded_matrix

public section

namespace HodgeAtoms
open BlowupCoefficientRings

/-- The graded native leading matrix supplies an invertible matrix in the
Laurent completion with the prescribed reindexed coefficients. -/
theorem iritaniRamifiedMatrixUnit {d : ℤ} (hd : d < 0)
    {S : Type} [CommRing S] [Algebra ℂ S] {G : ℤ → Submodule ℂ S}
    (p : LaurentCompletionPresentation ℂ 2 d S G)
    (t : ℤ) (ht : t ≠ 0) {K : Type} [Fintype K] [DecidableEq K]
    (dr dc kc : K → ℤ) (hkc : ∀ β, dc β + 2 * kc β = dr β)
    (c : K → K → ℤ → ℂ)
    (hdeg : ∀ a β k, c a β k ≠ 0 → 2 * k = dr a - dc β)
    (hlow : ∀ a β k, k < kc β → c a β k = 0)
    (hlead : IsUnit (Matrix.of fun a β => c a β (kc β))) :
    ∃ M : Matrix K K S, IsUnit M ∧ ∀ a β m n,
      p.coefficient m n (M a β) = if m = 0 ∧ t ∣ n then c a β (n / t) else 0 := by
  let v : Sˣ :=
    ⟨p.polynomialMap (LaurentPolynomial.T t), p.polynomialMap (LaurentPolynomial.T (-t)),
      by rw [← map_mul, ← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero, map_one],
      by rw [← map_mul, ← LaurentPolynomial.T_add, neg_add_cancel, LaurentPolynomial.T_zero, map_one]⟩
  have hp (k : ℤ) : ((v ^ k : Sˣ) : S) = p.polynomialMap (LaurentPolynomial.T (t * k)) := by
    induction k using Int.induction_on with
    | zero => rw [zpow_zero, Units.val_one, mul_zero, LaurentPolynomial.T_zero, map_one]
    | succ i ih =>
      rw [zpow_add, zpow_one, Units.val_mul, ih, mul_add, mul_one, LaurentPolynomial.T_add, map_mul] <;> rfl
    | pred i ih =>
      rw [zpow_sub, zpow_one, Units.val_mul, ih, mul_sub, mul_one, sub_eq_add_neg,
        LaurentPolynomial.T_add, map_mul] <;> rfl
  let k (a β : K) := dr a / 2 - dc β / 2
  let M : Matrix K K S := Matrix.of fun a β =>
    c a β (k a β) • p.polynomialMap (LaurentPolynomial.T (t * k a β))
  refine ⟨M, isUnit_graded_laurent_matrix v dr dc kc hkc c hdeg hlow hlead M ?_, ?_⟩
  · intro a β
    rw [hp]
    rfl
  · intro a β m n
    exact iritaniRamifiedMatrixEntry hd p t ht (dr a) (dc β) (c a β) (hdeg a β) m n

end HodgeAtoms
