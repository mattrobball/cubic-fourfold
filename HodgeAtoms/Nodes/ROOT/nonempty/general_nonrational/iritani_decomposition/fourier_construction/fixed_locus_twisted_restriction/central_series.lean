module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.chern_euler_identity
public section
open PowerSeries
namespace HodgeAtoms

/-- Clearing the total Chern polynomial of the first term of a two-term
resolution gives that of the second term at the same inverse weight. -/
theorem bigJFixed_central_series {R : Type*} [CommRing R] [Algebra ℚ R]
    {r s : ℕ} (a : Fin r → R) (b : Fin s → R) (q : ℚ) (p : PowerSeries R)
    (hp : ∀ k, coeff k p = if k = 0 then 0 else
      ((-1 : ℚ) ^ k * ((k - 1).factorial : ℚ) * q ^ k) •
      (MvPolynomial.aeval a (TauCeti.chernCharacterPolynomial r k) -
       MvPolynomial.aeval b (TauCeti.chernCharacterPolynomial s k))) :
    (exp ℚ).subst p * rescale (algebraMap ℚ R q) (TauCeti.chernSeries a) =
      rescale (algebraMap ℚ R q) (TauCeti.chernSeries b) := by
  let u := algebraMap ℚ R q
  let L {n : ℕ} (c : Fin n → R) := rescale (-u) (-(PowerSeries.mk fun k =>
    if k = 0 then 0 else algebraMap ℚ R ((k - 1).factorial : ℚ) *
      MvPolynomial.aeval c ((TauCeti.chernCharacterPolynomial n k).map (algebraMap ℚ R))))
  have hl {n : ℕ} (c : Fin n → R) :
      (exp R).subst (L c) = rescale u (TauCeti.chernSeries c) := by
    unfold L
    rw [← rescale_subst (HasSubst.of_constantCoeff_zero' (by simp)),
      subst_exp_neg_twistExponent_eq_chernSeries]
    apply PowerSeries.ext
    intro k
    simp only [coeff_rescale, TauCeti.coeff_chernSeries]
    cases k with
    | zero => simp
    | succ k =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.succ_sub_one]
      split
      · rw [← mul_assoc, ← mul_pow]
        simp
      · simp
  have he : p + L a = L b := by
    apply PowerSeries.ext
    intro k
    simp only [map_add, hp, L, coeff_rescale, map_neg, coeff_mk, MvPolynomial.aeval_map_algebraMap]
    split
    · simp
    · rw [Algebra.smul_def, map_mul, map_mul, map_pow, map_neg, map_one, map_pow, neg_pow]
      unfold u
      ring
  have h₁ : HasSubst p := HasSubst.of_constantCoeff_zero' (by rw [← coeff_zero_eq_constantCoeff_apply, hp]; simp)
  have h₂ : HasSubst (L a) := HasSubst.of_constantCoeff_zero' (by rw [← coeff_zero_eq_constantCoeff_apply]; simp [L])
  have hq : (exp ℚ).subst p = (exp R).subst p := by
    apply PowerSeries.ext
    intro k
    rw [coeff_subst' h₁, coeff_subst' h₁]
    apply finsum_congr
    intro d
    rw [coeff_exp, coeff_exp, Algebra.smul_def, Algebra.smul_def]
    congr 1
  rw [hq, ← hl a, ← hl b, ← subst_exp_add h₁ h₂, he]
end HodgeAtoms
