module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.RingTheory.GradedAlgebra.HomogeneousLocalization
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Tactic.LinearCombination

public section

open MvPolynomial

namespace HodgeAtoms

attribute [local instance] MvPolynomial.gradedAlgebra

set_option hygiene false in
local notation "𝒜" => homogeneousSubmodule (Fin 2) (ULift.{0} ℤ)

/-- In the localization away from a variable, a denominator power fraction
is the numerator times the inverse power. -/
theorem localizationMkEqAlgebraMapMulInvSelfPow (a : MvPolynomial (Fin 2) (ULift.{0} ℤ))
    (n : ℕ) :
    (Localization.mk a ⟨X (0 : Fin 2) ^ n, by exact ⟨n, rfl⟩⟩ :
        Localization.Away (X (0 : Fin 2) : MvPolynomial (Fin 2) (ULift.{0} ℤ))) =
      algebraMap (MvPolynomial (Fin 2) (ULift.{0} ℤ)) (Localization.Away (X (0 : Fin 2) : MvPolynomial (Fin 2) (ULift.{0} ℤ))) a *
        ((IsLocalization.Away.invSelf (X (0 : Fin 2) : MvPolynomial (Fin 2) (ULift.{0} ℤ)) :
          Localization.Away (X (0 : Fin 2) : MvPolynomial (Fin 2) (ULift.{0} ℤ)))) ^ n := by
  rw [Localization.mk_eq_mk', IsLocalization.mk'_eq_mul_mk'_one]
  have hpow := IsLocalization.mk'_pow (S := Localization.Away (X (0 : Fin 2) : MvPolynomial (Fin 2) (ULift.{0} ℤ)))
    (M := Submonoid.powers (X (0 : Fin 2) : MvPolynomial (Fin 2) (ULift.{0} ℤ))) (1 : MvPolynomial (Fin 2) (ULift.{0} ℤ))
    ⟨(X (0 : Fin 2) : MvPolynomial (Fin 2) (ULift.{0} ℤ)), Submonoid.mem_powers _⟩ n
  simp only [one_pow] at hpow
  exact congrArg _ hpow

/-- Every element of the degree-zero localization of `ℤ[X₀, X₁]` at `X₀`
is a polynomial over `ℤ` in `X₁ / X₀`. -/
@[blueprint "degeneration_fixed_components_fixed_characterization.d0_away_gen"]
theorem awayGen (y : HomogeneousLocalization.Away 𝒜 (X (0 : Fin 2))) :
    ∃ p : Polynomial ℤ, y = Polynomial.aeval
      (HomogeneousLocalization.Away.mk 𝒜 ((MvPolynomial.mem_homogeneousSubmodule 1 _).2 (isHomogeneous_X _ (0 : Fin 2))) 1
        (X (1 : Fin 2)) ((MvPolynomial.mem_homogeneousSubmodule 1 _).2 (isHomogeneous_X _ (1 : Fin 2)))) p := by
  classical
  obtain ⟨n, a, ha, rfl⟩ := HomogeneousLocalization.Away.mk_surjective 𝒜
    ((MvPolynomial.mem_homogeneousSubmodule 1 _).2 (isHomogeneous_X _ (0 : Fin 2))) y
  have ha0 : a ∈ 𝒜 (n • 1) := ha
  have hna : n • (1 : ℕ) = n := by simp
  rw [hna] at ha
  have hahom : a.IsHomogeneous n := (MvPolynomial.mem_homogeneousSubmodule n a).mp ha
  refine ⟨∑ v ∈ a.support, Polynomial.monomial (v 1) (a.coeff v).down, ?_⟩
  apply HomogeneousLocalization.val_injective
    (Submonoid.powers (X (0 : Fin 2) : MvPolynomial (Fin 2) (ULift.{0} ℤ)))
  have hLHS : HomogeneousLocalization.val
        (HomogeneousLocalization.Away.mk 𝒜 ((MvPolynomial.mem_homogeneousSubmodule 1 _).2 (isHomogeneous_X _ (0 : Fin 2))) n a ha0) =
      algebraMap (MvPolynomial (Fin 2) (ULift.{0} ℤ))
          (Localization.Away (X (0 : Fin 2) : MvPolynomial (Fin 2) (ULift.{0} ℤ))) a *
        (IsLocalization.Away.invSelf
          (X (0 : Fin 2) : MvPolynomial (Fin 2) (ULift.{0} ℤ))) ^ n :=
    (HomogeneousLocalization.Away.val_mk 𝒜 n ((MvPolynomial.mem_homogeneousSubmodule 1 _).2 (isHomogeneous_X _ (0 : Fin 2))) a
      ha0).trans (localizationMkEqAlgebraMapMulInvSelfPow a n)
  rw [hLHS]
  conv_lhs => rw [MvPolynomial.as_sum a]
  rw [map_sum, Finset.sum_mul, ← HomogeneousLocalization.algebraMap_apply, map_sum,
    map_sum]
  apply Finset.sum_congr rfl
  intro v hv
  have hcoeff : a.coeff v ≠ 0 := MvPolynomial.mem_support_iff.mp hv
  have hdeg : v 0 + v 1 = n := by
    have h := hahom hcoeff
    simpa [MvPolynomial.IsHomogeneous, MvPolynomial.IsWeightedHomogeneous,
      Finsupp.weight, Finsupp.linearCombination_apply, Finsupp.sum_fintype,
      Fin.sum_univ_two] using h
  have hmono : monomial v (a.coeff v) =
      C (a.coeff v) * X (0 : Fin 2) ^ (v 0) * X (1 : Fin 2) ^ (v 1) := by
    rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun i => pow_zero _),
      Fin.prod_univ_two, mul_assoc]
  have ht : HomogeneousLocalization.val
        (HomogeneousLocalization.Away.mk 𝒜 ((MvPolynomial.mem_homogeneousSubmodule 1 _).2 (isHomogeneous_X _ (0 : Fin 2))) 1
          (X (1 : Fin 2)) ((MvPolynomial.mem_homogeneousSubmodule 1 _).2 (isHomogeneous_X _ (1 : Fin 2)))) =
      algebraMap (MvPolynomial (Fin 2) (ULift.{0} ℤ))
          (Localization.Away (X (0 : Fin 2) : MvPolynomial (Fin 2) (ULift.{0} ℤ))) (X (1 : Fin 2)) *
        IsLocalization.Away.invSelf (X (0 : Fin 2) : MvPolynomial (Fin 2) (ULift.{0} ℤ)) := by
    rw [HomogeneousLocalization.Away.val_mk,
      localizationMkEqAlgebraMapMulInvSelfPow, pow_one]
  have hCc : algebraMap (MvPolynomial (Fin 2) (ULift.{0} ℤ))
        (Localization.Away (X (0 : Fin 2) : MvPolynomial (Fin 2) (ULift.{0} ℤ))) (C (a.coeff v)) =
      algebraMap ℤ (Localization.Away (X (0 : Fin 2) : MvPolynomial (Fin 2) (ULift.{0} ℤ))) (a.coeff v).down := by
    conv_lhs => rw [← ULift.up_down (a.coeff v)]
    have hC : C (ULift.up (a.coeff v).down) =
        ((a.coeff v).down : MvPolynomial (Fin 2) (ULift.{0} ℤ)) :=
      eq_intCast ((C.comp ULift.ringEquiv.symm.toRingHom) :
        ℤ →+* MvPolynomial (Fin 2) (ULift.{0} ℤ)) (a.coeff v).down
    rw [hC, map_intCast]
    exact (eq_intCast (algebraMap ℤ
      (Localization.Away (X (0 : Fin 2) : MvPolynomial (Fin 2) (ULift.{0} ℤ))))
      (a.coeff v).down).symm
  have hcast : HomogeneousLocalization.val
        ((Int.castRingHom (HomogeneousLocalization.Away 𝒜 (X (0 : Fin 2))))
          (a.coeff v).down) =
      algebraMap ℤ (Localization.Away (X (0 : Fin 2) : MvPolynomial (Fin 2) (ULift.{0} ℤ)))
        (a.coeff v).down := by
    calc HomogeneousLocalization.val
          ((Int.castRingHom (HomogeneousLocalization.Away 𝒜 (X (0 : Fin 2))))
            (a.coeff v).down)
        = ((a.coeff v).down :
            Localization.Away (X (0 : Fin 2) : MvPolynomial (Fin 2) (ULift.{0} ℤ))) :=
          HomogeneousLocalization.val_intCast _
      _ = algebraMap ℤ
            (Localization.Away (X (0 : Fin 2) : MvPolynomial (Fin 2) (ULift.{0} ℤ)))
            (a.coeff v).down :=
          (eq_intCast (algebraMap ℤ
            (Localization.Away (X (0 : Fin 2) : MvPolynomial (Fin 2) (ULift.{0} ℤ))))
            (a.coeff v).down).symm
  rw [HomogeneousLocalization.algebraMap_apply]
  simp only [Polynomial.aeval_monomial, HomogeneousLocalization.val_mul,
    HomogeneousLocalization.val_pow, algebraMap_int_eq]
  rw [hcast]
  rw [hmono, map_mul, map_mul, hCc, map_pow, map_pow, ht, mul_pow, ← hdeg, pow_add]
  have h1 : algebraMap (MvPolynomial (Fin 2) (ULift.{0} ℤ))
        (Localization.Away (X (0 : Fin 2) : MvPolynomial (Fin 2) (ULift.{0} ℤ))) (X (0 : Fin 2)) *
      IsLocalization.Away.invSelf (X (0 : Fin 2) : MvPolynomial (Fin 2) (ULift.{0} ℤ)) = 1 :=
    IsLocalization.Away.mul_invSelf
      (S := Localization.Away (X (0 : Fin 2) : MvPolynomial (Fin 2) (ULift.{0} ℤ)))
      (X (0 : Fin 2) : MvPolynomial (Fin 2) (ULift.{0} ℤ))
  have hpow1 : (algebraMap (MvPolynomial (Fin 2) (ULift.{0} ℤ))
        (Localization.Away (X (0 : Fin 2) : MvPolynomial (Fin 2) (ULift.{0} ℤ))) (X (0 : Fin 2))) ^ (v 0) *
      (IsLocalization.Away.invSelf (X (0 : Fin 2) : MvPolynomial (Fin 2) (ULift.{0} ℤ))) ^ (v 0) = 1 := by
    rw [← mul_pow, h1, one_pow]
  linear_combination (algebraMap ℤ (Localization.Away (X (0 : Fin 2) : MvPolynomial (Fin 2) (ULift.{0} ℤ))) (a.coeff v).down *
    (algebraMap (MvPolynomial (Fin 2) (ULift.{0} ℤ))
      (Localization.Away (X (0 : Fin 2) : MvPolynomial (Fin 2) (ULift.{0} ℤ))) (X (1 : Fin 2))) ^ (v 1) *
    (IsLocalization.Away.invSelf (X (0 : Fin 2) : MvPolynomial (Fin 2) (ULift.{0} ℤ))) ^ (v 1)) * hpow1

end HodgeAtoms
