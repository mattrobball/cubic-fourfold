module

public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_divisor_derivative.divisor_prime
public import HodgeAtoms.Nodes.change.ordinary_fundamental_solution_inputs
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.value_series
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.star_family_coeff
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.quantum
import Mathlib.Algebra.BigOperators.Finprod

public section

open AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped Classical

namespace HodgeAtoms

set_option quotPrecheck false

variable (Y : SmoothProjectiveComplexVariety) {L J : Type} [AddCommGroup L] [LinearOrder J]
    (theta : J → ℤ)
    (exponent : effectiveNumericalCurveClasses Y.structureMap → L)
    (character : effectiveNumericalCurveClasses Y.structureMap → ℂ)
    (A : AddSubmonoid (L × (J →₀ ℕ)))
    (hAfinite : ∀ x ∈ A, {fs : List (L × (J →₀ ℕ)) |
      (∀ y ∈ fs, y ∈ A ∧ y ≠ 0) ∧ fs.sum = x}.Finite)
    (hexpFibFinite : ∀ x : L, {d | exponent d = x}.Finite)
    (hexpMem : ∀ d, (exponent d, 0) ∈ A)
    (τ : L → (J →₀ ℕ) → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    (v : L → (J →₀ ℕ) → Polynomial (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (hτsupp : ∀ l m, (l, m) ∉ A → τ l m = 0)
    (hvsupp : ∀ l m, (l, m) ∉ A → v l m = 0)
    (hτ00 : τ 0 0 = 0)
    {N : ℕ} (b : Module.Basis (Fin N) ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (deg : Fin N → ℕ) (hb : ∀ i, ∃ x, b i = DirectSum.of _ (deg i) x)
    (B : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ ≃ₗ[ℂ]
      Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (cor : effectiveNumericalCurveClasses Y.structureMap → ℕ →
      List (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) →
        Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (hIn : OrdinaryFundamentalSolutionInputs Y B cor)

/-- The coordinates of the bulk point. -/
local notation "xc" => fun (i : Fin N) (s : L × (J →₀ ℕ)) => b.repr (τ s.1 s.2) i
/-- The coordinates of the section. -/
local notation "wc" => fun (k : ℕ) (t : Fin N) (s : L × (J →₀ ℕ)) =>
  b.repr ((v s.1 s.2).coeff k) t
/-- The structure constants of the quantum product. -/
local notation "Qc" => fun (i t : Fin N)
    (p : effectiveNumericalCurveClasses Y.structureMap × (Fin N →₀ ℕ)) (o : Fin N) =>
  b.repr (bulkProdOrd Y b (fun k => decide (deg k % 2 = 1)) B cor
    (b i) (decide (deg i % 2 = 1)) (b t) p.1 p.2) o

variable (η : L →+ ℂ) (D : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)

include hexpFibFinite hexpMem hτsupp hvsupp hτ00 hIn in
/-- The coordinates of the star product with the divisor derivative of the bulk point are the
coefficients of the products of the lifted section, the lifted letter family `η τ + D` and the class
monomials, summed against the structure constants. -/
theorem repr_divisorStar (k : ℕ) (o : Fin N) (l : L) (m : J →₀ ℕ)
    (hm : ∀ j, Odd (theta j) → m j ≤ 1) :
    b.repr ((bulkStarFamily Y theta exponent character b deg B cor τ 0
        (divisorLetterFamily η D τ) v l m).coeff k) o =
      ∑ᶠ q : Fin N × Fin N × (effectiveNumericalCurveClasses Y.structureMap × (Fin N →₀ ℕ)),
        Qc q.2.1 q.1 q.2.2 o *
          (bulkLift theta A hAfinite 0 0 (fun s => b.repr ((v s.1 s.2).coeff k) q.1) *
            bulkLift theta A hAfinite 0 0 (fun s => η s.1 * b.repr (τ s.1 s.2) q.2.1 +
              if s = 0 then b.repr D q.2.1 else 0) *
            bulkClassMonomial theta A hAfinite 0 exponent character xc q.2.2).coeff ((l, 0), m) := by
  rw [repr_bulkStarFamily Y theta exponent character A hAfinite hexpFibFinite hexpMem τ v hτsupp
    hvsupp hτ00 b deg B cor hIn 0 0 0 _ (fun l m h => ?_) (fun _ => 1) (fun ψ φ Λ P _ _ => ?_) k o l m
    hm]
  · refine finsum_congr fun q => ?_
    have h1 : (fun s : L × (J →₀ ℕ) => b.repr (divisorLetterFamily η D τ s.1 s.2) q.2.1) =
        fun s => η s.1 * b.repr (τ s.1 s.2) q.2.1 + if s = 0 then b.repr D q.2.1 else 0 := by
      funext s
      rw [divisorLetterFamily_def, map_add, Finsupp.add_apply, map_smul, Finsupp.smul_apply,
        smul_eq_mul]
      refine congrArg (fun z => η s.1 * b.repr (τ s.1 s.2) q.2.1 + z) ?_
      by_cases hs : s = 0
      · rw [if_pos hs, if_pos (show (s.1, s.2) = 0 from hs)]
      · rw [if_neg hs, if_neg (show ¬ (s.1, s.2) = 0 from hs), map_zero, Finsupp.zero_apply]
    have h2 : (fun s : L × (J →₀ ℕ) => (1 : ℂ) * b.repr ((v s.1 s.2).coeff k) q.1) =
        fun s => b.repr ((v s.1 s.2).coeff k) q.1 := funext fun s => one_mul _
    rw [h1, h2]
  · rw [smul_zero, add_zero] at h
    have h0 : ¬ (l, m) = (0 : L × (J →₀ ℕ)) := fun h0 => h (h0 ▸ A.zero_mem)
    rw [divisorLetterFamily_def, hτsupp l m h, smul_zero, if_neg h0, add_zero]
  · rw [bulkStarFamilySign_of_even theta 0 (by decide), mul_one]

include hAfinite hexpFibFinite hexpMem hτsupp hvsupp hτ00 hIn in
/-- The divisor derivative of a section supported in `A` is supported in `A`. -/
theorem divisorVPrime_support (l : L) (m : J →₀ ℕ) (h : (l, m) ∉ A) :
    divisorVPrime Y theta exponent character b deg B cor η D τ v l m = 0 := by
  by_cases hrep : ∃ j, Odd (theta j) ∧ 1 < m j
  · exact divisorVPrime_of_repeated Y theta exponent character b deg B cor η D τ v l m hrep
  have hm : ∀ j, Odd (theta j) → m j ≤ 1 := fun j hj => not_lt.mp fun h => hrep ⟨j, hj, h⟩
  rw [divisorVPrime_of_not_repeated Y theta exponent character b deg B cor η D τ v l m hrep,
    hvsupp l m h, smul_zero, mul_zero, zero_add]
  refine Polynomial.ext fun k => b.repr.injective (Finsupp.ext fun o => ?_)
  rw [repr_divisorStar Y theta exponent character A hAfinite hexpFibFinite hexpMem τ v hτsupp hvsupp
    hτ00 b deg B cor hIn η D k o l m hm, Polynomial.coeff_zero, map_zero, Finsupp.zero_apply]
  refine finsum_eq_zero_of_forall_eq_zero fun q => mul_eq_zero_of_right _ ?_
  refine TwistSeries.coeff_eq_zero _ _ fun hK => h ?_
  have h1 := (bulkTwist_mem_K theta A hAfinite 0 _).mp hK.1
  rwa [smul_zero, add_zero] at h1

/-- The coordinates of the divisor derivative at a monomial without repeated odd variables. -/
theorem repr_divisorVPrime (k : ℕ) (o : Fin N) (l : L) (m : J →₀ ℕ)
    (hm : ∀ j, Odd (theta j) → m j ≤ 1) :
    b.repr ((divisorVPrime Y theta exponent character b deg B cor η D τ v l m).coeff k) o =
      (if k = 0 then 0 else η l * b.repr ((v l m).coeff (k - 1)) o) +
        b.repr ((bulkStarFamily Y theta exponent character b deg B cor τ 0
          (divisorLetterFamily η D τ) v l m).coeff k) o := by
  have hrep : ¬ ∃ j, Odd (theta j) ∧ 1 < m j := fun ⟨j, hj, h⟩ => absurd (hm j hj) (not_le.mpr h)
  rw [divisorVPrime_of_not_repeated Y theta exponent character b deg B cor η D τ v l m hrep,
    Polynomial.coeff_add, map_add, Finsupp.add_apply]
  refine congrArg (· + _) ?_
  cases k with
  | zero => rw [Polynomial.coeff_X_mul_zero, map_zero, Finsupp.zero_apply, if_pos rfl]
  | succ k =>
    rw [Polynomial.coeff_X_mul, Polynomial.coeff_smul, map_smul, Finsupp.smul_apply,
      if_neg (Nat.succ_ne_zero k), smul_eq_mul, Nat.add_sub_cancel]

end HodgeAtoms
