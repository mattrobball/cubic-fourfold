module

public import HodgeAtoms.Nodes.«def».iritani.divisor_shifted_fourier_solution_value
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.RingTheory.Nilpotent.Exp
import HodgeAtoms.Nodes.«def».iritani.divisor_shifted_fourier_solution_value.api
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value.linear
public import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.divisor_shifted_of_ordinary_laurent

public section

open AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped Classical LaurentPolynomial

namespace HodgeAtoms

/-- A family killed by the exponential of a nilpotent element divided by `z` is zero. -/
theorem eq_zero_of_nilpotent_exp_convolution {R : Type*} [Ring R] [Algebra ℂ R]
    (h : R) (hh : IsNilpotent h) (e : ℤ → R)
    (he : ∀ p, ∑ᶠ k : ℕ, ((k.factorial : ℂ)⁻¹ • h ^ k) * e (p + (k : ℤ)) = 0) (p : ℤ) :
    e p = 0 := by
  obtain ⟨K, hK⟩ := hh
  have hz (k : ℕ) (hk : K ≤ k) : h ^ k = 0 := pow_eq_zero_of_le hk hK
  have key (d : ℕ) : ∀ q, h ^ (K - d) * e q = 0 := by
    induction d with
    | zero => intro q; rw [Nat.sub_zero, hK, zero_mul]
    | succ d ih =>
      intro q
      have h1 := congrArg (fun x => h ^ (K - (d + 1)) * x) (he q)
      rw [mul_zero, finsum_eq_sum_of_support_subset (s := Finset.range (K + 1)) _ (by
        intro k hk
        rw [Finset.coe_range, Set.mem_Iio]
        by_contra hge
        exact hk (by simp only [hz k (by omega), smul_zero, zero_mul])),
        Finset.mul_sum, Finset.sum_range_succ', Finset.sum_eq_zero (fun k _ => by
          rw [smul_mul_assoc, mul_smul_comm, ← mul_assoc, ← pow_add,
            show K - (d + 1) + (k + 1) = (K - (d + 1) + (k + 1) - (K - d)) + (K - d) by omega,
            pow_add, mul_assoc, ih, mul_zero, smul_zero]), zero_add] at h1
      simpa using h1
  simpa using key K p

/-- If the divisor-shifted value of `(τ, v)` is the exponential of the divisor applied to a
Laurent polynomial family, then that family is the ordinary value at `τ` without its constant
term, with the Novikov character of the divisor. -/
theorem DivisorShiftedFourierSolutionValue.ordinary_of_laurent
    (Y : SmoothProjectiveComplexVariety) {L J : Type} [AddCommMonoid L] [LinearOrder J]
    (bulkDegree : J → ℤ) (exponent : effectiveNumericalCurveClasses Y.structureMap → L)
    (h : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) (hh : IsNilpotent h)
    (pairing : effectiveNumericalCurveClasses Y.structureMap → ℂ) (c : ℂ)
    {τ : L → (J →₀ ℕ) → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ}
    {v : L → (J →₀ ℕ) → Polynomial (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)}
    (A : L → (J →₀ ℕ) → (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)[T;T⁻¹])
    (hA : DivisorShiftedFourierSolutionValue Y bulkDegree exponent h pairing τ v
      (fun l m p =>
        letI : Module ℚ ((OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)[T;T⁻¹]) :=
          Module.compHom _ (algebraMap ℚ ℂ)
        (c • ((IsNilpotent.exp (LaurentPolynomial.C h * LaurentPolynomial.T (-1))) *
          A l m)).coeff p)) :
    OrdinaryFourierSolutionValue Y bulkDegree exponent (fun d => Complex.exp (pairing d))
      (fun l m => if l = 0 ∧ m = 0 then τ l m - h else τ l m) v
      (fun l m p => (c • A l m).coeff p) := by
  obtain ⟨-, mid, hmid, hout⟩ :=
    (divisorShiftedFourierSolutionValue_def Y bulkDegree exponent h pairing τ v _).mp hA
  have hNil := hh
  obtain ⟨K, hK⟩ := hh
  have heq : mid = fun l m p => (c • A l m).coeff p := by
    funext l m p
    refine sub_eq_zero.mp (eq_zero_of_nilpotent_exp_convolution h hNil
      (fun q => mid l m q - (c • A l m).coeff q) (fun q => ?_) p)
    have h1 := (hout l m q).2.symm.trans (coeff_scalar_smul_exp_laurent h hNil c (A l m) q)
    have hfin (f : ℕ → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) :
        (Function.support fun k : ℕ => ((k.factorial : ℂ)⁻¹ • h ^ k) * f k).Finite :=
      (Finset.range K).finite_toSet.subset fun k hk => by
        rw [Finset.coe_range, Set.mem_Iio]
        by_contra hge
        exact hk (by simp only [pow_eq_zero_of_le (not_lt.mp hge) hK, smul_zero, zero_mul])
    simp only [mul_sub]
    rw [finsum_sub_distrib (hfin fun k => mid l m (q + (k : ℤ)))
      (hfin fun k => (c • A l m).coeff (q + (k : ℤ))), h1, sub_self]
  rwa [heq] at hmid

/-- The same with a nonzero scalar on the positive input and with the pairing of the shift
written as a multiple of an integer-valued degree. -/
theorem DivisorShiftedFourierSolutionValue.ordinary_of_scaled_laurent
    (Y : SmoothProjectiveComplexVariety) {L J : Type} [AddCommMonoid L] [LinearOrder J]
    (bulkDegree : J → ℤ) (exponent : effectiveNumericalCurveClasses Y.structureMap → L)
    (h : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) (hh : IsNilpotent h)
    (degree : effectiveNumericalCurveClasses Y.structureMap → ℤ) (a c : ℂ) (hc : c ≠ 0)
    {τ τ₀ : L → (J →₀ ℕ) → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ}
    (hτ₀ : ∀ l m, (l = 0 → m = 0 → τ₀ l m = τ l m - h) ∧ (¬ (l = 0 ∧ m = 0) → τ₀ l m = τ l m))
    {v : L → (J →₀ ℕ) → Polynomial (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)}
    {out : L → (J →₀ ℕ) → ℤ → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ}
    (A : L → (J →₀ ℕ) → (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)[T;T⁻¹])
    (hout : ∀ l m p, out l m p = (A l m).coeff p)
    (hA : DivisorShiftedFourierSolutionValue Y bulkDegree exponent h
      (fun d => a * (((degree d : ℤ) : ℚ) : ℂ)) τ (fun l m => c • v l m)
      (fun l m p =>
        letI : Module ℚ ((OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)[T;T⁻¹]) :=
          Module.compHom _ (algebraMap ℚ ℂ)
        (c • ((IsNilpotent.exp (LaurentPolynomial.C h * LaurentPolynomial.T (-1))) *
          A l m)).coeff p)) :
    OrdinaryFourierSolutionValue Y bulkDegree exponent
      (fun d => Complex.exp (a * (degree d : ℂ)))
      τ₀ v out := by
  have h3 := ordinaryFourierSolutionValue_smul Y bulkDegree _ _ _ c⁻¹
    (hA.ordinary_of_laurent Y bulkDegree exponent h hh _ c A)
  have e1 : c⁻¹ • (fun l m => c • v l m) = v := by
    funext l m
    exact inv_smul_smul₀ hc _
  have e2 : c⁻¹ • (fun l m p => (c • A l m).coeff p) = out := by
    funext l m p
    refine Eq.trans ?_ (hout l m p).symm
    show c⁻¹ • ((c • A l m).coeff p) = _
    rw [AddMonoidAlgebra.coeff_smul_apply, inv_smul_smul₀ hc]
  have e3 : (fun d => Complex.exp (a * (((degree d : ℤ) : ℚ) : ℂ))) =
      fun d => Complex.exp (a * (degree d : ℂ)) := by
    funext d
    rw [Rat.cast_intCast]
  have e4 : (fun l m => if l = 0 ∧ m = 0 then τ l m - h else τ l m) =
      τ₀ := by
    funext l m
    split_ifs with hlm
    · exact ((hτ₀ l m).1 hlm.1 hlm.2).symm
    · exact ((hτ₀ l m).2 hlm).symm
  rw [e1, e2, e3, e4] at h3
  exact h3

/-- The weight of an exponent `(l, k)` with a bulk monomial is additive. -/
theorem exists_exponentWeight {P J : Type*} [AddCommGroup P] (deg : P →+ ℤ) (bw : J → ℤ) :
    ∃ wt : (P × ℤ) × (J →₀ ℕ) →+ ℤ, ∀ l k m,
      wt ((l, k), m) = deg l - 2 * k + m.sum fun a e => (e : ℤ) * bw a :=
  ⟨{ toFun := fun x => deg x.1.1 - 2 * x.1.2 + x.2.sum fun a e => (e : ℤ) * bw a
     map_zero' := by simp
     map_add' := fun x y => by
      have hsum : (x.2 + y.2).sum (fun a e => (e : ℤ) * bw a) =
          x.2.sum (fun a e => (e : ℤ) * bw a) + y.2.sum (fun a e => (e : ℤ) * bw a) :=
        Finsupp.sum_add_index' (fun a => by simp) fun a m n => by push_cast; ring
      show deg (x.1.1 + y.1.1) - 2 * (x.1.2 + y.1.2) +
        (x.2 + y.2).sum (fun a e => (e : ℤ) * bw a) = _
      rw [map_add, hsum]
      ring }, fun _ _ _ => rfl⟩

end HodgeAtoms
