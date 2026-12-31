module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.extended_rees_algebra
public import Mathlib.RingTheory.Localization.Away.Basic

public section

namespace HodgeAtoms

open LaurentPolynomial

/-- The deformation parameter is a nonzerodivisor, and inverting it in the extended
Rees algebra recovers the Laurent polynomial ring. -/
@[blueprint "extended_rees_invert_parameter"]
theorem extendedReesAlgebra.invert_parameter {R : Type*} [CommRing R] (J : Ideal R)
    (t : extendedReesAlgebra J) (ht : (t : LaurentPolynomial R) = T 1) :
    let := (extendedReesAlgebra J).val.toRingHom.toAlgebra
    t ∈ nonZeroDivisors (extendedReesAlgebra J) ∧ IsLocalization.Away t (LaurentPolynomial R) := by
  let := (extendedReesAlgebra J).val.toRingHom.toAlgebra
  have hunit : IsUnit (algebraMap (extendedReesAlgebra J) (LaurentPolynomial R) t) := by
    change IsUnit (t : LaurentPolynomial R)
    rw [ht]
    exact isUnit_T 1
  refine ⟨?_, IsLocalization.Away.mk t hunit ?_ ?_⟩
  · exact mem_nonZeroDivisors_of_injective (f := (extendedReesAlgebra J).val)
      Subtype.val_injective hunit.mem_nonZeroDivisors
  · intro f
    have hclear : ∃ n : ℕ, f * T (n : ℤ) ∈ extendedReesAlgebra J := by
      induction f using LaurentPolynomial.induction_on' with
      | add f g hf hg =>
          obtain ⟨m, hm⟩ := hf
          obtain ⟨n, hn⟩ := hg
          refine ⟨m + n, ?_⟩
          have hnonneg (a : ℕ) : (T (a : ℤ) : LaurentPolynomial R) ∈ extendedReesAlgebra J := by
            intro k
            rw [T_apply]
            split_ifs with h
            · subst k
              simp
            · exact Ideal.zero_mem _
          rw [Nat.cast_add, add_mul, ← mul_T_assoc, add_comm (m : ℤ) (n : ℤ), ← mul_T_assoc]
          exact add_mem (mul_mem hm (hnonneg n)) (mul_mem hn (hnonneg m))
      | C_mul_T m a =>
          refine ⟨(-m).toNat, ?_⟩
          rw [mul_T_assoc, ← single_eq_C_mul_T]
          intro k
          rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
          split_ifs with h
          · subst k
            have hn : (-(m + ((-m).toNat : ℤ))).toNat = 0 := by omega
            rw [hn, pow_zero]
            simp
          · exact Ideal.zero_mem _
    obtain ⟨n, hn⟩ := hclear
    refine ⟨n, ⟨f * T (n : ℤ), hn⟩, ?_⟩
    change f * (t : LaurentPolynomial R) ^ n = f * T (n : ℤ)
    rw [ht, T_pow, mul_one]
  · intro a b hab
    exact ⟨0, by simpa using (Subtype.ext hab : a = b)⟩

end HodgeAtoms
