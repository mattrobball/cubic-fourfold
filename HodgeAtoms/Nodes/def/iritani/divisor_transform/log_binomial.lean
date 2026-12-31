module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.divisor_transform.exponential_operator_scale
public import Mathlib.RingTheory.PowerSeries.Binomial
public import Mathlib.RingTheory.PowerSeries.Log
public import Mathlib.Analysis.Complex.Basic
import HodgeAtoms.Nodes.«def».iritani.divisor_transform.scalar_shift_pow
import TauCeti.RingTheory.PowerSeries.Exp.Subst
import TauCeti.RingTheory.PowerSeries.Rescale
import TauCeti.RingTheory.PowerSeries.Substitution
import Mathlib.Tactic

public noncomputable section
namespace HodgeAtoms
open PowerSeries
open scoped Classical

/-- The exponential of an integral multiple of the formal logarithm
is the corresponding binomial series, including at negative integers. -/
theorem divisorLog_exp_map {R : Type*} [CommRing R] [Algebra ℚ R] (d : ℤ) :
    (exp R).subst (C (d : R) * log R) = binomialSeries R d := by
  let f (n : ℤ) := (exp R).subst (C (n : R) * log R)
  have h (n : ℤ) : HasSubst (C (n : R) * log R) :=
    HasSubst.of_constantCoeff_zero' (by simp)
  have hadd (m n : ℤ) : f (m+n) = f m * f n := by
    unfold f
    rw [Int.cast_add,map_add,add_mul,subst_exp_add (h m) (h n)]
  have h0 : f 0 = 1 := by
    unfold f
    rw [Int.cast_zero,map_zero,zero_mul,subst_zero_eq_C_constantCoeff,constantCoeff_exp,map_one]
    exact map_one _
  have h1 : f 1 = binomialSeries R (1 : ℤ) := by
    unfold f
    rw [Int.cast_one,map_one,one_mul,subst_exp_log]
    simpa using (binomialSeries_nat (R := ℤ) (A := R) 1).symm
  have hn (n : ℕ) : f n = binomialSeries R (n : ℤ) := by
    induction n with
    | zero => simpa using h0
    | succ n ih =>
      rw [Nat.cast_succ,hadd,ih,h1,binomialSeries_add]
  change f d = _
  rcases Int.eq_nat_or_neg d with ⟨n,rfl|rfl⟩
  · exact hn n
  · calc
      f _ = f (-(n : ℤ)) * (binomialSeries R (n : ℤ) * binomialSeries R (-(n : ℤ))) := by
        rw [← binomialSeries_add,add_neg_cancel,binomialSeries_zero,mul_one]
      _ = _ := by rw [← mul_assoc,← hn,← hadd,neg_add_cancel,h0,one_mul]

/-- The logarithmic exponential gives each integral binomial coefficient. -/
theorem divisorLog_binomial (d : ℤ) (k : ℕ) :
    ((Ring.choose d k : ℤ) : ℂ) = ∑ᶠ i : ℕ, ((i.factorial : ℂ)⁻¹ * (d : ℂ)^i) *
      coeff k ((log ℂ)^i) := by
  have h := congrArg (coeff k) (divisorLog_exp_map (R := ℂ) d)
  rw [binomialSeries_coeff,zsmul_eq_mul,mul_one,coeff_subst'
    (HasSubst.of_constantCoeff_zero' (by simp))] at h
  rw [← h]
  apply finsum_congr
  intro i
  rw [coeff_exp,mul_pow,← map_pow,coeff_C_mul,smul_eq_mul,one_div,map_inv₀,map_natCast,mul_assoc]

/-- The normalized falling product is the translation coefficient obtained
by composing integral binomial substitution with the divisor flow. -/
theorem divisorFalling_exp {H : Type*} [CommRing H] [Algebra ℚ H]
    (e : LaurentPolynomial H) (r : ℤ) (i : ℕ) :
    ratInvFact i * LaurentPolynomial.T (-(i : ℤ)) * fallingCoeff e r i =
      coeff i (((exp (LaurentPolynomial H)).subst
        (C (e * LaurentPolynomial.T (-1)) * log (LaurentPolynomial H))) *
        binomialSeries (LaurentPolynomial H) ((i : ℤ) - r)) := by
  let R := LaurentPolynomial H
  let z : R := LaurentPolynomial.T 1
  let t : R := LaurentPolynomial.T (-1)
  let a := e - ((r - (i : ℤ) : ℤ) : R) * z
  have ht : z * t = 1 := by
    unfold z t
    rw [← LaurentPolynomial.T_add]
    simp
  have ha : a * t = e * t + (((i : ℤ) - r : ℤ) : R) := by
    unfold a
    rw [sub_mul,mul_assoc,ht,mul_one,Int.cast_sub,Int.cast_sub]
    ring
  have hi (x : R) : HasSubst (C x * log R) := HasSubst.of_constantCoeff_zero' (by simp)
  have hlog : logOneAdd z = rescale z (log R) := by
    ext k : 1
    rw [logOneAdd_coeff,coeff_rescale,coeff_log]
    split <;> first | rfl | exact (mul_zero _).symm
  have h := powFactor_eq_exp a
  rw [show (LaurentPolynomial.T 1 : R) = z from rfl,hlog,← rescale_C z (a*t),
    ← map_mul,← rescale_subst (hi (a*t))] at h
  have hh := congrArg (coeff i) h
  rw [powFactor_coeff,coeff_rescale] at hh
  rw [fallingCoeff_eq_self_sub,mul_right_comm,hh,← divisorLog_exp_map,
    ← subst_exp_add (hi (e*t)) (hi _),← add_mul,← map_add,← ha]
  rw [mul_right_comm]
  have hzi : z^i * LaurentPolynomial.T (-(i : ℤ)) = 1 := by
    unfold z
    rw [LaurentPolynomial.T_pow,mul_one,← LaurentPolynomial.T_add]
    simp
  rw [hzi,one_mul]
end HodgeAtoms
