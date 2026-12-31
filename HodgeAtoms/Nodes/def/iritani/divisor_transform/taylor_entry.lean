module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.divisor_transform.exponential_operator_basic
import Mathlib.Tactic

public noncomputable section
namespace HodgeAtoms
variable {H : Type*} [CommRing H] [Algebra ℚ H]
local notation "R0" => LaurentPolynomial H
local notation "LSer" => LaurentSeries (LaurentPolynomial H)

/-- The coefficient in inverse degree r, translation degree i and
exponential parameter degree m, before setting the parameter to L. -/
def divisorTaylorEntry (e : R0) (f : LSer) (r : ℤ) (i m : ℕ) : R0 :=
  ratInvFact i * ratInvFact m * LaurentPolynomial.T (-(i : ℤ) - m) *
    fallingCoeff e r i * ((pPow e m) f).coeff (r - i)

/-- Translation costs one inverse degree and each exponential step costs at least two. -/
theorem divisorTaylorEntry_zero_of_lt (e : R0) (f : LSer) (lo : ℤ)
    (hf : ∀ j < lo, f.coeff j = 0) (r : ℤ) (i m : ℕ) (hr : r < lo + i + 2 * (m : ℤ)) :
    divisorTaylorEntry e f r i m = 0 := by
  rw [divisorTaylorEntry,pPow_coeff_eq_zero_of_lt e m f lo hf _ (by omega),mul_zero]

/-- At zero translation the diagonal sum with the parameter set to L
recovers the exponential operator. -/
theorem divisorTaylorEntry_sum (e : R0) (f : LSer) (lo : ℤ)
    (hf : ∀ j < lo, f.coeff j = 0) (p : ℤ) (B : ℕ) (hB : p ≤ lo + B) :
    (divisorR e f).coeff p =
      ∑ m ∈ Finset.range (B+1), divisorTaylorEntry e f (p + m) 0 m := by
  rw [divisorR_coeff,divisorRCoeff_eq_sum_of_bound e f p B]
  · apply Finset.sum_congr rfl
    intro m _
    simp [divisorTaylorEntry]
  · intro m hm
    exact pPow_coeff_eq_zero_of_lt e m f lo hf _ (by omega)
end HodgeAtoms
