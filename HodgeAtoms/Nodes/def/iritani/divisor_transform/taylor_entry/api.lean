module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.divisor_transform.taylor_entry
import all HodgeAtoms.Nodes.«def».iritani.divisor_transform.taylor_entry
import all HodgeAtoms.Nodes.«def».iritani.divisor_transform.exponential_operator_basic
import Mathlib.Tactic

public noncomputable section
namespace HodgeAtoms
variable {H : Type*} [CommRing H] [Algebra ℚ H]
local notation "R0" => LaurentPolynomial H
local notation "LSer" => LaurentSeries (LaurentPolynomial H)

/-- Concatenation of the two falling products. -/
theorem fallingCoeff_add (e : R0) (r : ℤ) (i j : ℕ) :
    fallingCoeff e r (i+j) = fallingCoeff e r i * fallingCoeff e (r-i) j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [← Nat.add_assoc,fallingCoeff_succ,fallingCoeff_succ e (r-i),ih,mul_assoc,
      show r - 1 - ((i+j : ℕ) : ℤ) = r-i-1-j by omega]

/-- Any upper bound for the nonzero backward shifts suffices. -/
theorem pLinear_coeff_eq_sum_of_bound (e : R0) (f : LSer) (r : ℤ) (B : ℕ)
    (hb : ∀ k : ℕ, B < k → f.coeff (r-k) = 0) :
    (pLinear e f).coeff r =
      ∑ k ∈ Finset.range (B+1), if 2 ≤ k then
        ratInvFact k * fallingCoeff e r k * f.coeff (r-k) else 0 := by
  rw [pLinear_coeff_eq_sum]
  rcases le_total (coeffBound f r) B with h|h
  · apply Finset.sum_subset (Finset.range_mono (Nat.add_le_add_right h 1))
    intro k _ hk
    rw [Finset.mem_range] at hk
    simp [coeff_eq_zero_of_gt_coeffBound f r (K := k) (by omega)]
  · symm
    apply Finset.sum_subset (Finset.range_mono (Nat.add_le_add_right h 1))
    intro k _ hk
    rw [Finset.mem_range] at hk
    simp [hb k (by omega)]

/-- The binomial coefficient separates the two inverse factorials. -/
theorem ratInvFact_choose (i k : ℕ) :
    (((i+k).choose k : ℕ) : R0) * ratInvFact (i+k) = ratInvFact i * ratInvFact k := by
  have h : (((i+k).choose k : ℕ) : ℚ) * ((i+k).factorial : ℚ)⁻¹ =
      (i.factorial : ℚ)⁻¹ * (k.factorial : ℚ)⁻¹ := by
    have hi : (i.factorial : ℚ) ≠ 0 := by positivity
    have hk : (k.factorial : ℚ) ≠ 0 := by positivity
    have hik : ((i+k).factorial : ℚ) ≠ 0 := by positivity
    field_simp
    exact_mod_cast Nat.add_choose_mul_factorial_mul_factorial i k
  unfold ratInvFact
  rw [← map_mul,← h,map_mul,map_natCast]

/-- At exponential degree zero only the binomial translation remains. -/
theorem divisorTaylorEntry_base (e : R0) (f : LSer) (r : ℤ) (i : ℕ) :
    divisorTaylorEntry e f r i 0 =
      ratInvFact i * LaurentPolynomial.T (-(i : ℤ)) * fallingCoeff e r i * f.coeff (r-i) := by
  simp [divisorTaylorEntry]

/-- The exponential derivative is the sum of all translation derivatives
of order at least two, with the indicated loop shifts. -/
theorem divisorTaylorEntry_succ (e : R0) (f : LSer) (lo : ℤ)
    (hf : ∀ j < lo, f.coeff j = 0) (r : ℤ) (i m B : ℕ) (hB : r ≤ lo + B) :
    ((m+1 : ℕ) : R0) * LaurentPolynomial.T 1 * divisorTaylorEntry e f r i (m+1) =
      ∑ k ∈ Finset.range (B+1), if 2 ≤ k then
        (((i+k).choose k : ℕ) : R0) * LaurentPolynomial.T k *
          divisorTaylorEntry e f r (i+k) m else 0 := by
  rw [divisorTaylorEntry,pPow_apply_succ,pLinear_coeff_eq_sum_of_bound e _ _ B
    (fun k hk => pPow_coeff_eq_zero_of_lt e m f lo hf _ (by omega)),Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  split
  · rw [divisorTaylorEntry,fallingCoeff_add,
      show r - ((i+k : ℕ) : ℤ) = r-i-k by omega]
    have hT : (LaurentPolynomial.T 1 : R0) * LaurentPolynomial.T (-(i : ℤ) - ((m+1 : ℕ) : ℤ)) =
        LaurentPolynomial.T k * LaurentPolynomial.T (-((i+k : ℕ) : ℤ) - m) := by
      rw [← LaurentPolynomial.T_add,← LaurentPolynomial.T_add]
      congr 1
      omega
    calc
      _ = (ratInvFact (m+1) * ((m+1 : ℕ) : R0)) *
          (LaurentPolynomial.T 1 * LaurentPolynomial.T (-(i : ℤ) - ((m+1 : ℕ) : ℤ))) *
          (ratInvFact i * ratInvFact k) * fallingCoeff e r i * fallingCoeff e (r-i) k *
          ((pPow e m) f).coeff (r-i-k) := by ring
      _ = _ := by rw [ratInvFact_succ_mul,hT,← ratInvFact_choose]; ring
  · simp
end HodgeAtoms
