module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.divisor_shifted_fourier_solution_value
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value
public import HodgeAtoms.Nodes.«def».iritani.divisor_shifted_fourier_solution_value.api
public import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.divisor_shifted_of_ordinary
public import Mathlib.Algebra.Polynomial.Laurent
public import TauCeti.Algebra.Polynomial.Laurent.Coeff
public import Mathlib.RingTheory.Nilpotent.Exp
public import Mathlib.Analysis.Complex.Basic
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid_public.effectiveNumericalCurveClasses
public import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_localized_equiv

public noncomputable section

open AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped Classical LaurentPolynomial

namespace HodgeAtoms

/-- Coefficients of the convolution of a Laurent polynomial with the exponential of a
nilpotent Laurent polynomial `C h * T (-1)`, at a fixed exponent, expanded as a
locally finite sum over the powers of `h`. -/
theorem coeff_scalar_smul_exp_laurent {H : Type*} [Ring H] [Algebra ℂ H]
    (h : H) (hh : IsNilpotent h) (c : ℂ) (B : H[T;T⁻¹]) (p : ℤ) :
    letI : Module ℚ (H[T;T⁻¹]) := Module.compHom _ (algebraMap ℚ ℂ)
    (c • ((IsNilpotent.exp
      (LaurentPolynomial.C h * LaurentPolynomial.T (-1))) * B)).coeff p =
      ∑ᶠ k : ℕ, ((k.factorial : ℂ)⁻¹ • h ^ k) * (c • B).coeff (p + (k : ℤ)) := by
  letI : Module ℚ (H[T;T⁻¹]) := Module.compHom _ (algebraMap ℚ ℂ)
  have hNil : IsNilpotent h := hh
  obtain ⟨N, hN⟩ := hh
  have hrat : ∀ (k : ℕ) (x : H[T;T⁻¹]),
      letI : Module ℚ (H[T;T⁻¹]) := Module.compHom _ (algebraMap ℚ ℂ)
      ((k.factorial : ℚ)⁻¹) • x = ((k.factorial : ℂ)⁻¹) • x := by
    intro k x
    letI : Module ℚ (H[T;T⁻¹]) := Module.compHom _ (algebraMap ℚ ℂ)
    change (algebraMap ℚ ℂ ((k.factorial : ℚ)⁻¹)) • x = _
    rw [map_inv₀, map_natCast]
  have hcoeff_smul : ∀ (d : ℂ) (X : H[T;T⁻¹]) (q : ℤ),
      (d • X).coeff q = d • X.coeff q := by
    intro d X q
    rw [Algebra.smul_def, LaurentPolynomial.algebraMap_apply, LaurentPolynomial.coeff_C_mul]
    exact (Algebra.smul_def d (X.coeff q)).symm
  have hswap : ∀ (d : ℂ) (x y : H), d • (x * y) = x * (d • y) := by
    intro d x y
    rw [Algebra.smul_def, Algebra.smul_def]
    have hd : algebraMap ℂ H d * x = x * algebraMap ℂ H d :=
      (Algebra.commute_algebraMap_left d x).eq
    calc
      algebraMap ℂ H d * (x * y) = (algebraMap ℂ H d * x) * y := by rw [mul_assoc]
      _ = (x * algebraMap ℂ H d) * y := by rw [hd]
      _ = x * (algebraMap ℂ H d * y) := by rw [mul_assoc]
  let a : H[T;T⁻¹] := LaurentPolynomial.C h * LaurentPolynomial.T (-1)
  have hapow : ∀ i : ℕ, a ^ i =
      LaurentPolynomial.C (h ^ i) * LaurentPolynomial.T (-(i : ℤ)) := by
    intro i
    induction i with
    | zero => simp [a]
    | succ i ih =>
        show a ^ (i + 1) = _
        rw [pow_succ, ih]
        change (LaurentPolynomial.C (h ^ i) * LaurentPolynomial.T (-(i : ℤ))) *
          (LaurentPolynomial.C h * LaurentPolynomial.T (-1)) =
            LaurentPolynomial.C (h ^ (i + 1)) * LaurentPolynomial.T (-((i + 1 : ℕ) : ℤ))
        calc
          (LaurentPolynomial.C (h ^ i) * LaurentPolynomial.T (-(i : ℤ))) *
              (LaurentPolynomial.C h * LaurentPolynomial.T (-1))
              = LaurentPolynomial.C (h ^ i) *
                  ((LaurentPolynomial.T (-(i : ℤ)) * LaurentPolynomial.C h) *
                    LaurentPolynomial.T (-1)) := by
                rw [mul_assoc, ← mul_assoc (LaurentPolynomial.T (-(i : ℤ))) (LaurentPolynomial.C h)]
          _ = LaurentPolynomial.C (h ^ i) *
                  ((LaurentPolynomial.C h * LaurentPolynomial.T (-(i : ℤ))) *
                    LaurentPolynomial.T (-1)) := by
                rw [LaurentPolynomial.T_mul]
          _ = LaurentPolynomial.C (h ^ i) *
                  (LaurentPolynomial.C h *
                    (LaurentPolynomial.T (-(i : ℤ)) * LaurentPolynomial.T (-1))) := by
                rw [mul_assoc]
          _ = (LaurentPolynomial.C (h ^ i) * LaurentPolynomial.C h) *
                  (LaurentPolynomial.T (-(i : ℤ)) * LaurentPolynomial.T (-1)) := by
                rw [← mul_assoc]
          _ = LaurentPolynomial.C (h ^ (i + 1)) *
                  LaurentPolynomial.T (-((i + 1 : ℕ) : ℤ)) := by
                rw [← map_mul, ← pow_succ, ← LaurentPolynomial.T_add]
                congr 1
                push_cast
                ring_nf
  have haN : a ^ N = 0 := by
    rw [hapow N, hN, map_zero, zero_mul]
  have hterm : ∀ i : ℕ, ((((i.factorial : ℚ)⁻¹) • a ^ i) * B).coeff p =
      ((i.factorial : ℂ)⁻¹ • h ^ i) * B.coeff (p + (i : ℤ)) := by
    intro i
    rw [hrat i (a ^ i), Algebra.smul_def,
      LaurentPolynomial.algebraMap_apply, hapow i]
    have hmul :
        (LaurentPolynomial.C (algebraMap ℂ H ((i.factorial : ℂ)⁻¹)) *
          (LaurentPolynomial.C (h ^ i) * LaurentPolynomial.T (-(i : ℤ)))) * B =
        LaurentPolynomial.C (algebraMap ℂ H ((i.factorial : ℂ)⁻¹) * h ^ i) *
          (B * LaurentPolynomial.T (-(i : ℤ))) := by
      calc
        (LaurentPolynomial.C (algebraMap ℂ H ((i.factorial : ℂ)⁻¹)) *
            (LaurentPolynomial.C (h ^ i) * LaurentPolynomial.T (-(i : ℤ)))) * B
            = ((LaurentPolynomial.C (algebraMap ℂ H ((i.factorial : ℂ)⁻¹)) *
                LaurentPolynomial.C (h ^ i)) * LaurentPolynomial.T (-(i : ℤ))) * B := by
              rw [← mul_assoc]
        _ = (LaurentPolynomial.C
                (algebraMap ℂ H ((i.factorial : ℂ)⁻¹) * h ^ i) *
              LaurentPolynomial.T (-(i : ℤ))) * B := by
              rw [← map_mul]
        _ = LaurentPolynomial.C
                (algebraMap ℂ H ((i.factorial : ℂ)⁻¹) * h ^ i) *
              (LaurentPolynomial.T (-(i : ℤ)) * B) := by
              rw [mul_assoc]
        _ = LaurentPolynomial.C
                (algebraMap ℂ H ((i.factorial : ℂ)⁻¹) * h ^ i) *
              (B * LaurentPolynomial.T (-(i : ℤ))) := by
              rw [LaurentPolynomial.T_mul]
    rw [hmul, ← mul_assoc, LaurentPolynomial.coeff_mul_T, LaurentPolynomial.coeff_C_mul]
    have hp : p - (-(i : ℤ)) = p + (i : ℤ) := by ring
    rw [hp]
    congr 1
    rw [Algebra.smul_def]
  have hexp :
      ((IsNilpotent.exp (LaurentPolynomial.C h * LaurentPolynomial.T (-1))) * B).coeff p =
        ∑ᶠ k : ℕ, ((k.factorial : ℂ)⁻¹ • h ^ k) * B.coeff (p + (k : ℤ)) := by
    rw [IsNilpotent.exp_eq_sum haN, Finset.sum_mul, AddMonoidAlgebra.coeff_sum,
      Finsupp.coe_finsetSum, Finset.sum_apply]
    have hsum : ∑ i ∈ Finset.range N, ((((i.factorial : ℚ)⁻¹) • a ^ i) * B).coeff p =
        ∑ i ∈ Finset.range N, ((i.factorial : ℂ)⁻¹ • h ^ i) * B.coeff (p + (i : ℤ)) :=
      Finset.sum_congr rfl fun i _ => hterm i
    rw [hsum, finsum_eq_sum_of_support_subset]
    intro k hk
    simp only [Function.mem_support, Finset.mem_coe, Finset.mem_range] at hk ⊢
    by_contra hkN
    rw [not_lt] at hkN
    have hk0 : h ^ k = 0 := pow_eq_zero_of_le hkN hN
    exact hk (by simp [hk0])
  have hsupportB : Function.support (fun k : ℕ =>
      ((k.factorial : ℂ)⁻¹ • h ^ k) * B.coeff (p + (k : ℤ))) ⊆
      ↑(Finset.range N) := by
    intro k hk
    simp only [Function.mem_support, Finset.mem_coe, Finset.mem_range] at hk ⊢
    by_contra hkN
    rw [not_lt] at hkN
    have hk0 : h ^ k = 0 := pow_eq_zero_of_le hkN hN
    exact hk (by simp [hk0])
  have hsupportC : Function.support (fun k : ℕ =>
      ((k.factorial : ℂ)⁻¹ • h ^ k) * (c • B).coeff (p + (k : ℤ))) ⊆
      ↑(Finset.range N) := by
    intro k hk
    simp only [Function.mem_support, Finset.mem_coe, Finset.mem_range] at hk ⊢
    by_contra hkN
    rw [not_lt] at hkN
    have hk0 : h ^ k = 0 := pow_eq_zero_of_le hkN hN
    exact hk (by simp [hk0])
  rw [hcoeff_smul, hexp, finsum_eq_sum_of_support_subset _ hsupportB, Finset.smul_sum,
    finsum_eq_sum_of_support_subset _ hsupportC]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hswap, hcoeff_smul]

/-- The divisor-shifted evaluation of an ordinary Fourier solution value after
multiplying by an exponential in the loop variable, written coefficientwise with a
Laurent-polynomial asymptotic family. -/
theorem divisorShiftedFourierSolutionValue_of_ordinary_laurent
    (Z : SmoothProjectiveComplexVariety) {J : Type} [LinearOrder J]
    (bulkDegree : J → ℤ) (h : OrdinaryCohomologyRing (ComplexPoint Z.over) ℂ)
    (hh : IsNilpotent h)
    (pairing : effectiveNumericalCurveClasses Z.structureMap → ℂ) (scalarJ : ℂ)
    (τ₀ : effectiveNumericalCurveClasses Z.structureMap × ℤ → (J →₀ ℕ) →
      OrdinaryCohomologyRing (ComplexPoint Z.over) ℂ)
    (v : effectiveNumericalCurveClasses Z.structureMap × ℤ → (J →₀ ℕ) →
      Polynomial (OrdinaryCohomologyRing (ComplexPoint Z.over) ℂ))
    (A : effectiveNumericalCurveClasses Z.structureMap × ℤ → (J →₀ ℕ) →
      (OrdinaryCohomologyRing (ComplexPoint Z.over) ℂ)[T;T⁻¹])
    (h0 : τ₀ 0 0 = 0)
    (hord : OrdinaryFourierSolutionValue Z bulkDegree (fun d => (d, 0))
      (fun d => Complex.exp (pairing d)) τ₀ v
      (fun l m p => (scalarJ • A l m).coeff p)) :
    DivisorShiftedFourierSolutionValue Z bulkDegree (fun d => (d, 0)) h pairing
      (Function.update τ₀ 0 (Function.update (τ₀ 0) 0 h)) v
      (fun l m p =>
        letI : Module ℚ ((OrdinaryCohomologyRing (ComplexPoint Z.over) ℂ)[T;T⁻¹]) :=
          Module.compHom _ (algebraMap ℚ ℂ)
        (scalarJ • ((IsNilpotent.exp
          (LaurentPolynomial.C h * LaurentPolynomial.T (-1))) * A l m)).coeff p) := by
  letI : Module ℚ ((OrdinaryCohomologyRing (ComplexPoint Z.over) ℂ)[T;T⁻¹]) :=
    Module.compHom _ (algebraMap ℚ ℂ)
  refine divisorShiftedFourierSolutionValue_of_ordinary Z bulkDegree h pairing τ₀ v
    (fun l m p => (scalarJ • A l m).coeff p)
    (fun l m p => (scalarJ • ((IsNilpotent.exp
      (LaurentPolynomial.C h * LaurentPolynomial.T (-1))) * A l m)).coeff p)
    h0 hord ?_
  intro l m p
  have hNil : IsNilpotent h := hh
  obtain ⟨N, hN⟩ := hh
  have hsupport : Function.support (fun k : ℕ =>
      ((k.factorial : ℂ)⁻¹ • h ^ k) * (scalarJ • A l m).coeff (p + (k : ℤ))) ⊆
      ↑(Finset.range N) := by
    intro k hk
    simp only [Function.mem_support, Finset.mem_coe, Finset.mem_range] at hk ⊢
    by_contra hkN
    rw [not_lt] at hkN
    have hk0 : h ^ k = 0 := pow_eq_zero_of_le hkN hN
    exact hk (by simp [hk0])
  refine ⟨(Finset.finite_toSet (Finset.range N)).subset hsupport, ?_⟩
  rw [coeff_scalar_smul_exp_laurent h hNil scalarJ (A l m) p]

end HodgeAtoms

