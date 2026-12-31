module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.RingTheory.PowerSeries.Substitution
public import Mathlib.RingTheory.PowerSeries.Exp
public import Mathlib.RingTheory.PowerSeries.Derivative
public import TauCeti.RingTheory.PowerSeries.ChernCharacter
public import TauCeti.RingTheory.PowerSeries.Derivative
public import TauCeti.RingTheory.PowerSeries.Exp.Subst
public import TauCeti.RingTheory.MvPolynomial.Symmetric.PowerSum.NewtonPolynomial
public import Mathlib.RingTheory.MvPolynomial.Tower
public import TauCeti.RingTheory.PowerSeries.Substitution

public section

open PowerSeries MvPolynomial

namespace HodgeAtoms

/-- Over any commutative `ℚ`-algebra `R`, with Chern classes `c : Fin r → R`, the exponential of
the negative `(-1)`-weight twist exponent is the total Chern class evaluated at `-λ`: 
`exp(-∑_{k ≥ 1} (k-1)! ch_k t^k) = ∑_{j=0}^{r} (-1)^j c_j t^j`. -/
theorem subst_exp_neg_twistExponent_eq_chernSeries (r : ℕ) (R : Type*) [CommRing R]
    [Algebra ℚ R] (c : Fin r → R) :
    PowerSeries.subst
        (-(PowerSeries.mk fun k : ℕ =>
          if k = 0 then 0 else
            algebraMap ℚ R ((k - 1).factorial : ℚ) *
              MvPolynomial.aeval c
                ((TauCeti.chernCharacterPolynomial r k).map (algebraMap ℚ R))))
        (PowerSeries.exp R) =
      TauCeti.chernSeries (fun j : Fin r => (-1) ^ (j.1 + 1) * c j) := by
  let E : PowerSeries R := PowerSeries.mk fun k : ℕ =>
    if k = 0 then 0 else
      algebraMap ℚ R ((k - 1).factorial : ℚ) *
        MvPolynomial.aeval c
          ((TauCeti.chernCharacterPolynomial r k).map (algebraMap ℚ R))
  let P : PowerSeries R := PowerSeries.mk fun k : ℕ =>
    if k = 0 then 0 else
      - MvPolynomial.aeval c (TauCeti.newtonMvPolynomial ℚ r k)
  let ctilde : Fin r → R := fun j => (-1) ^ (j.1 + 1) * c j
  let G : PowerSeries R := TauCeti.chernSeries ctilde
  let F : PowerSeries R := PowerSeries.subst (-E) (PowerSeries.exp R)
  have hE0 : PowerSeries.constantCoeff E = 0 := by
    dsimp [E]
  have hnegE0 : PowerSeries.constantCoeff (-E) = 0 := by
    rw [map_neg, hE0, neg_zero]
  have hh : PowerSeries.HasSubst (-E) :=
    PowerSeries.HasSubst.of_constantCoeff_zero hnegE0
  have hP0 : PowerSeries.constantCoeff P = 0 := by
    dsimp [P]
  have hch_eval : ∀ n : ℕ,
      MvPolynomial.aeval c
          ((TauCeti.chernCharacterPolynomial r n).map (algebraMap ℚ R)) =
        algebraMap ℚ R ((n.factorial : ℚ)⁻¹) *
          MvPolynomial.aeval c (TauCeti.newtonMvPolynomial ℚ r n) := by
    intro n
    rw [TauCeti.chernCharacterPolynomial_eq_C_mul_newtonMvPolynomial]
    rw [map_mul, MvPolynomial.map_C]
    change MvPolynomial.aeval c
      (MvPolynomial.C (algebraMap ℚ R ((n.factorial : ℚ)⁻¹)) *
        MvPolynomial.map (algebraMap ℚ R) (TauCeti.newtonMvPolynomial ℚ r n)) = _
    rw [map_mul, MvPolynomial.aeval_C]
    rw [MvPolynomial.aeval_map_algebraMap (A := R) (B := R) c
      (TauCeti.newtonMvPolynomial ℚ r n)]
    simp
  have hfac : ∀ n : ℕ, 1 ≤ n →
      (n : R) * (algebraMap ℚ R (((n - 1).factorial : ℕ) : ℚ) *
        MvPolynomial.aeval c
          ((TauCeti.chernCharacterPolynomial r n).map (algebraMap ℚ R))) =
        MvPolynomial.aeval c (TauCeti.newtonMvPolynomial ℚ r n) := by
    intro n hn
    set s : R := MvPolynomial.aeval c (TauCeti.newtonMvPolynomial ℚ r n) with hs
    rw [hch_eval n]
    have hn0 : (n : ℚ) ≠ 0 := by
      exact_mod_cast (Nat.ne_of_gt hn)
    have hrat :
        ((n : ℚ) * (((n - 1).factorial : ℕ) : ℚ)) * ((n.factorial : ℕ) : ℚ)⁻¹ = 1 := by
      have hfacn : ((n.factorial : ℕ) : ℚ) =
          (n : ℚ) * (((n - 1).factorial : ℕ) : ℚ) := by
        rw [show n = (n - 1) + 1 by omega, Nat.factorial_succ]
        push_cast
        ring
      rw [hfacn]
      field_simp [hn0]
    have hratR : algebraMap ℚ R (((n : ℚ) * (((n - 1).factorial : ℕ) : ℚ)) *
        ((n.factorial : ℕ) : ℚ)⁻¹) = 1 := by rw [hrat, map_one]
    calc (n : R) * (algebraMap ℚ R ((((n - 1).factorial : ℕ) : ℚ)) *
          (algebraMap ℚ R (((n.factorial : ℕ) : ℚ)⁻¹) * s))
        = ((algebraMap ℚ R (n : ℚ) * algebraMap ℚ R ((((n - 1).factorial : ℕ) : ℚ))) *
            algebraMap ℚ R (((n.factorial : ℕ) : ℚ)⁻¹)) * s := by
          rw [(map_natCast (algebraMap ℚ R) n).symm]
          ring
      _ = algebraMap ℚ R (((n : ℚ) * (((n - 1).factorial : ℕ) : ℚ)) *
            ((n.factorial : ℕ) : ℚ)⁻¹) * s := by
          rw [← map_mul, ← map_mul]
      _ = s := by rw [hratR, one_mul]
  have hX_dE : PowerSeries.X * d⁄dX (-E) = P := by
    apply PowerSeries.ext
    intro n
    rw [PowerSeries.coeff_X_mul_derivative]
    simp only [map_neg]
    by_cases hn : n = 0
    · subst n
      dsimp [E, P]
      rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk]
      simp
    · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
      have hcoeffE : PowerSeries.coeff n E =
          algebraMap ℚ R ((((n - 1).factorial : ℕ) : ℚ)) *
            MvPolynomial.aeval c
              ((TauCeti.chernCharacterPolynomial r n).map (algebraMap ℚ R)) := by
        dsimp [E]
        rw [PowerSeries.coeff_mk]
        simp [hn]
      have hcoeffP : PowerSeries.coeff n P =
          - MvPolynomial.aeval c (TauCeti.newtonMvPolynomial ℚ r n) := by
        dsimp [P]
        rw [PowerSeries.coeff_mk]
        simp [hn]
      rw [hcoeffE, hcoeffP]
      rw [show (n : R) * -(algebraMap ℚ R ((((n - 1).factorial : ℕ) : ℚ)) *
            MvPolynomial.aeval c
              ((TauCeti.chernCharacterPolynomial r n).map (algebraMap ℚ R))) =
          -((n : R) * (algebraMap ℚ R ((((n - 1).factorial : ℕ) : ℚ)) *
            MvPolynomial.aeval c
              ((TauCeti.chernCharacterPolynomial r n).map (algebraMap ℚ R)))) by ring]
      rw [hfac n hn1]
  have hFderiv : PowerSeries.X * d⁄dX F = F * P := by
    dsimp [F]
    rw [PowerSeries.derivative_subst hh, PowerSeries.derivative_exp]
    calc PowerSeries.X * ((PowerSeries.subst (R := R) (S := R) (-E)
            (PowerSeries.exp R)) * d⁄dX (-E))
        = PowerSeries.subst (-E) (PowerSeries.exp R) * (PowerSeries.X * d⁄dX (-E)) := by
          ring
      _ = PowerSeries.subst (-E) (PowerSeries.exp R) * P := by rw [hX_dE]
  have hGderiv : PowerSeries.X * d⁄dX G = G * P := by
    dsimp [G]
    rw [TauCeti.X_mul_derivative_chernSeries ℚ ctilde]
    congr 1
    apply PowerSeries.ext
    intro k
    rw [PowerSeries.coeff_mk]
    dsimp [P]
    rw [PowerSeries.coeff_mk]
    by_cases hk : k = 0
    · subst k
      simp
    · simp only [hk, ite_false]
      rw [TauCeti.aeval_neg_one_pow_mul_newtonMvPolynomial (R := ℚ) (n := r) (k := k) (c := c)]
      have hsign : (-1 : R) ^ (k + 1) * (-1 : R) ^ k = -1 := by
        rw [← pow_add, show k + 1 + k = 2 * k + 1 by omega, pow_succ, pow_mul]
        norm_num
      rw [← mul_assoc, hsign, neg_one_mul]
  have hF0 : PowerSeries.constantCoeff F = 1 := by
    dsimp [F]
    change PowerSeries.constantCoeff ((PowerSeries.exp R).subst (-E)) = 1
    rw [PowerSeries.constantCoeff_subst_of_constantCoeff_zero' hnegE0]
    rw [PowerSeries.constantCoeff_exp]
    simp
  have hG0 : PowerSeries.constantCoeff G = 1 := by
    dsimp [G]
    exact TauCeti.constantCoeff_chernSeries ctilde
  haveI : HasUniqueDiv R := HasUniqueDiv.of_module_rat (M := R)
  have heq : F = G :=
    PowerSeries.eq_of_X_mul_derivative_eq_mul hP0 hFderiv hGderiv (by rw [hF0, hG0])
  exact heq

end HodgeAtoms
