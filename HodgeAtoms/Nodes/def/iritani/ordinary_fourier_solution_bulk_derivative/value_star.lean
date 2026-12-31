module

public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.star
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.value_series
public import HodgeAtoms.Nodes.change.ordinary_fundamental_solution_inputs
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.star.api
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.star.sign_in.api
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.star_blocks
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.star_family
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.star_family.sign.api
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.star_family_coeff
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.quantum.right_linear
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.product.api
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.star_sum
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.support
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.value_reduction
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Tactic.Ring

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
    (hparity : ∀ (l : L) (m : J →₀ ℕ) (n : ℕ), (τ l m) n ≠ 0 →
      (Odd n ↔ Odd (m.sum fun j k => (k : ℤ) * theta j)))
    {N : ℕ} (b : Module.Basis (Fin N) ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (deg : Fin N → ℕ) (hb : ∀ i, ∃ x, b i = DirectSum.of _ (deg i) x)
    (B : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ ≃ₗ[ℂ]
      Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (cor : effectiveNumericalCurveClasses Y.structureMap → ℕ →
      List (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) →
        Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (hIn : OrdinaryFundamentalSolutionInputs Y B cor) (a : J)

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

include hexpFibFinite hexpMem hτsupp hvsupp hτ00 hparity hb hIn in
/-- The coordinates of the star product `(∂_a τ) ⋆_τ v` are the coefficients of the product series. -/
theorem repr_bulkStarTauV (k : ℕ) (o : Fin N) (l : L) (m : J →₀ ℕ)
    (hm : ∀ j, Odd (theta j) → m j ≤ 1) :
    b.repr ((bulkStarTauV Y theta exponent character b deg B cor τ v a l m).coeff k) o =
      (bulkProductSeries theta A hAfinite a exponent character xc wc Qc k o).coeff ((l, 1), m) := by
  let ϑ : Fin N → ℤ := fun k => if decide (deg k % 2 = 1) then (1 : ℤ) else 0
  have hpar : ∀ (i : Fin N) (s : L × (J →₀ ℕ)), b.repr (τ s.1 s.2) i ≠ 0 →
      (Odd (bulkOddExp theta s.2) ↔ Odd (ϑ i)) :=
    fun i s h => repr_parity Y theta τ hparity b deg hb i s h
  rw [bulkStarTauV_eq_bulkStarFamily, bulkProductSeries_coeff,
    repr_bulkStarFamily Y theta exponent character A hAfinite hexpFibFinite hexpMem τ v hτsupp hvsupp
      hτ00 b deg B cor hIn (Finsupp.single a 1) 1 (theta a) _ (fun l m h => ?_)
      (fun m => (bulkDerivSign theta a m : ℂ)) (fun ψ φ Λ P hlen hz => ?_) k o l m hm]
  · refine finsum_congr fun q => ?_
    have h1 : (fun s : L × (J →₀ ℕ) => b.repr (((fourierLeftBulkCoefficient theta a s.2 : ℤ) : ℂ) •
        τ s.1 (s.2 + Finsupp.single a 1)) q.2.1) =
        bulkFamilyDeriv theta a fun s => b.repr (τ s.1 s.2) q.2.1 := by
      funext s
      rw [bulkFamilyDeriv_def, map_smul, Finsupp.smul_apply, smul_eq_mul]
    rw [h1]
  · rw [one_smul] at h
    rw [hτsupp _ _ h, smul_zero]
  · have hs := bulkDerivSign_prod_letters theta a ϑ (fun i s => b.repr (τ s.1 s.2) i) hpar Λ P hlen hz
    rw [bulkStarFamilySign_eq_bulkStarCoeff, bulkStarCoeff_def]
    linear_combination (bulkStarSignIn theta ψ φ Λ * ((bulkDerivSign theta a ψ.2 : ℤ) : ℂ)) * hs

include hexpFibFinite hexpMem hτsupp hvsupp hτ00 hparity hb hIn in
/-- The coordinates of the explicit derivative `z ∂_a v + (∂_a τ) ⋆_τ v` are the values of the
family `bulkValueFamily`. -/
theorem repr_bulkVPrime (k : ℕ) (o : Fin N) (s : L × (J →₀ ℕ)) :
    b.repr ((bulkVPrime Y theta exponent character b deg B cor τ v a s.1 s.2).coeff k) o =
      bulkValueFamily theta A hAfinite a exponent character xc wc Qc k o s := by
  by_cases hs : ∃ j, Odd (theta j) ∧ 1 < s.2 j
  · rw [bulkVPrime_of_repeated Y theta exponent character b deg B cor τ v a s.1 s.2 hs,
      bulkValueFamily_odd theta A hAfinite a exponent character _ _ _ k o s hs,
      Polynomial.coeff_zero, map_zero, Finsupp.zero_apply]
  · have hm : ∀ j, Odd (theta j) → s.2 j ≤ 1 := fun j hj => not_lt.mp fun h => hs ⟨j, hj, h⟩
    rw [bulkVPrime_of_not_repeated Y theta exponent character b deg B cor τ v a s.1 s.2 hs,
      bulkValueFamily_def, bulkValueSeries_def, TwistSeries.coeff_add, Polynomial.coeff_add, map_add,
      Finsupp.add_apply, repr_bulkStarTauV Y theta exponent character A hAfinite hexpFibFinite hexpMem
        τ v hτsupp hvsupp hτ00 hparity b deg hb B cor hIn a k o s.1 s.2 hm]
    refine congrArg (· + _) ?_
    cases k with
    | zero => rw [bulkDerivV1_coeff_zero, map_zero, Finsupp.zero_apply, if_pos rfl, TwistSeries.coeff_zero]
    | succ k =>
      rw [bulkDerivV1_coeff_succ, map_smul, Finsupp.smul_apply, if_neg (Nat.succ_ne_zero k),
        bulkLift_coeff_eq _ _ _ _ _ _ (fun x hx => ?_) _ _ hm, bulkFamilyDeriv_def, smul_eq_mul]
      · rfl
      · rw [one_smul] at hx
        rw [bulkFamilyDeriv_def]
        show _ * b.repr ((v x.1 (x.2 + Finsupp.single a 1)).coeff _) o = 0
        rw [hvsupp _ _ hx, Polynomial.coeff_zero, map_zero, Finsupp.zero_apply, mul_zero]

include hAfinite hexpFibFinite hexpMem hτsupp hvsupp hτ00 hparity hb hIn in
/-- The explicit derivative is supported in the shift of `A` by the bulk variable. -/
theorem bulkVPrime_support (s : L × (J →₀ ℕ)) (hs : (s.1, s.2 + Finsupp.single a 1) ∉ A) :
    bulkVPrime Y theta exponent character b deg B cor τ v a s.1 s.2 = 0 := by
  refine Polynomial.ext fun k => b.repr.injective (Finsupp.ext fun o => ?_)
  rw [repr_bulkVPrime Y theta exponent character A hAfinite hexpFibFinite hexpMem τ v hτsupp hvsupp
      hτ00 hparity b deg hb B cor hIn a k o s,
    bulkValueFamily_support theta A hAfinite a exponent character _ _ _ k o s (by rwa [one_smul]),
    Polynomial.coeff_zero, map_zero, Finsupp.zero_apply]

end HodgeAtoms
