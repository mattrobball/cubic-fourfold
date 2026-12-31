module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.divisor_transform.log_binomial
import TauCeti.RingTheory.PowerSeries.Order
import Mathlib.Tactic
public section
namespace HodgeAtoms
open PowerSeries
/-- A finite logarithmic convolution for the normalized falling product. -/
theorem divisorFalling_log {H : Type*} [CommRing H] [Algebra ℚ H] [Algebra ℂ H]
    (e : LaurentPolynomial H) (r : ℤ) (i M : ℕ) (hi : i < M) :
    ratInvFact i * LaurentPolynomial.T (-(i : ℤ)) * fallingCoeff e r i =
    ∑ j ∈ Finset.range M, ∑ k ∈ Finset.range (i+1),
      algebraMap ℂ (LaurentPolynomial H)
        (((j.factorial : ℂ)⁻¹ * (Ring.choose ((i : ℤ)-r) (i-k) : ℤ)) *
          coeff k ((log ℂ)^j)) * (e * LaurentPolynomial.T (-1))^j := by
  let R := LaurentPolynomial H
  let a : R := e * LaurentPolynomial.T (-1)
  let f := algebraMap ℂ R
  rw [divisorFalling_exp,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun k l => coeff k ((exp R).subst (C a * log R)) *
      coeff l (binomialSeries R ((i : ℤ) - r))),
    Finset.sum_comm (s := Finset.range M)]
  apply Finset.sum_congr rfl
  intro k hk
  rw [binomialSeries_coeff,zsmul_eq_mul,mul_one,coeff_subst'
    (HasSubst.of_constantCoeff_zero' (by simp)),
    finsum_eq_sum_of_support_subset _ (s := Finset.range M),Finset.sum_mul]
  · apply Finset.sum_congr rfl
    intro j _
    have hlog : f (coeff k ((log ℂ)^j)) = coeff k ((log R)^j) := by
      rw [← coeff_map,map_pow,map_log]
    have hfact : algebraMap ℚ R (1 / (j.factorial : ℚ)) = f ((j.factorial : ℂ)⁻¹) := by
      rw [IsScalarTower.algebraMap_apply ℚ ℂ R,one_div,map_inv₀,map_natCast]
    rw [coeff_exp,mul_pow,← map_pow,coeff_C_mul,smul_eq_mul,map_mul,map_mul,hlog,
      map_intCast,hfact]
    ring
  · intro j hj
    by_contra h
    simp only [Finset.mem_coe,Finset.mem_range] at hk h
    apply hj
    change coeff j (exp R) • coeff k ((C a * log R)^j) = 0
    rw [PowerSeries.coeff_pow_eq_zero_of_lt (g := C a * log R) (n := k) (k := j)
      (by simp) (by omega),smul_zero]
end HodgeAtoms
