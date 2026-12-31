module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.divisor_transform.log_sum
import TauCeti.Algebra.Polynomial.Laurent.Coeff
import Mathlib.Tactic
public section
namespace HodgeAtoms
open LaurentPolynomial
/-- In a possibly noncommutative loop ring, the translated coefficient
acts by powers of the divisor and the corresponding loop shifts. -/
theorem divisorFalling_action {H : Type*} [Ring H] [Algebra ℂ H]
    {R : Type*} [CommRing R] [Algebra ℚ R] [Algebra ℂ R]
    (ι : LaurentPolynomial R →+* LaurentPolynomial H)
    (hc : ∀ a : ℂ, ι (algebraMap ℂ (LaurentPolynomial R) a) = C (algebraMap ℂ H a))
    (ht : ι (T (-1)) = T (-1))
    (e : LaurentPolynomial R) (E : H) (he : ι e = C E)
    (r : ℤ) (i M : ℕ) (hi : i < M) (v : LaurentPolynomial H) (p : ℤ) :
    (ι (ratInvFact i * T (-(i : ℤ)) * fallingCoeff e r i) * v).coeff p =
      ∑ j ∈ Finset.range M, (j.factorial : ℂ)⁻¹ •
        (E ^ j * ∑ k ∈ Finset.range (i+1),
          (((Ring.choose ((i : ℤ)-r) (i-k) : ℤ) : ℂ) *
            PowerSeries.coeff k ((PowerSeries.log ℂ)^j)) • v.coeff (p+j)) := by
  rw [divisorFalling_log e r i M hi,map_sum,Finset.sum_mul,
    AddMonoidAlgebra.coeff_sum,Finsupp.finsetSum_apply]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_sum,Finset.sum_mul,AddMonoidAlgebra.coeff_sum,Finsupp.finsetSum_apply,
    Finset.mul_sum,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [map_mul,hc,mul_pow,map_mul ι,map_pow ι,map_pow ι,he,ht,← map_pow (C : H →+* LaurentPolynomial H),
    T_pow,mul_neg_one,mul_assoc _ _ v,mul_assoc _ _ v,(commute_T _ v).eq,
    coeff_C_mul,coeff_C_mul,coeff_mul_T,sub_neg_eq_add,Algebra.algebraMap_eq_smul_one,
    smul_mul_assoc,one_mul,mul_smul_comm,smul_smul,mul_assoc (↑j.factorial : ℂ)⁻¹]
end HodgeAtoms
