module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.ordinary_fundamental_solution_inputs
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_divisor_derivative.divisor_prime
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.support
import Mathlib.Algebra.BigOperators.Finprod

public import Mathlib.Data.Real.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.comparison_aux_minimal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.comparison_aux_star
public noncomputable section
open AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped Classical
namespace HodgeAtoms

/-- Suppose all polynomial columns are horizontal for a pure weight with zero divisor, and one column has a nonzero scalar unit leading coefficient at the origin. With positive finite energy, lower Laurent bounds on the bulk point, positive origin powers, no repeated odd variables and curve exponents supported in the energy monoid with only the zero curve over zero, both the bulk point and all columns vanish at indices of nonzero weight. -/
theorem comparisonAux_vanish
    (Y : SmoothProjectiveComplexVariety)
    {G J : Type} [AddCommGroup G] [LinearOrder J]
    (theta : J → ℤ)
    (exponent : effectiveNumericalCurveClasses Y.structureMap → G × ℤ)
    (character : effectiveNumericalCurveClasses Y.structureMap → ℂ)
    {N : ℕ} (b : Module.Basis (Fin N) ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (deg : Fin N → ℕ)
    (B : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ ≃ₗ[ℂ]
      Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (cor : effectiveNumericalCurveClasses Y.structureMap → ℕ →
      List (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) →
        Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (hIn : OrdinaryFundamentalSolutionInputs Y B cor)
    (hb : ∀ i, ∃ x, b i = DirectSum.of _ (deg i) x)
    (hch : character 0 = 1) (hex : exponent 0 = 0)
    (η : G × ℤ →+ ℂ)
    (τ : G × ℤ → (J →₀ ℕ) → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    {I : Type}
    (v : I → G × ℤ → (J →₀ ℕ) → Polynomial (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (j : I)
    (D : AddSubmonoid G) (E : G →+ ℝ)
    (hE : ∀ d ∈ D, d ≠ 0 → 0 < E d)
    (hfin : ∀ c : ℝ, {d : G | d ∈ D ∧ E d < c}.Finite)
    (heD : ∀ d, (exponent d).1 ∈ D) (he0 : ∀ d, (exponent d).1 = 0 → d = 0)
    (a : ℤ)
    (hT : ∀ l m, τ l m ≠ 0 → l.1 ∈ D)
    (hV : ∀ l m, v j l m ≠ 0 → l.1 ∈ D)
    (hlow : ∀ d m, ∃ k : ℤ, ∀ n, τ (d, n) m ≠ 0 → k ≤ n)
    (ht0 : ∀ k, τ (0, k) 0 ≠ 0 → 0 < k)
    (hv0 : ∀ k, v j (0, k) 0 ≠ 0 → a ≤ k)
    (c : ℂ) (hc : c ≠ 0) (hv : (v j (0, a) 0).coeff 0 = c • 1)
    (hsq : ∀ l m, (∃ i, Odd (theta i) ∧ 1 < m i) → τ l m = 0 ∧ ∀ t, v t l m = 0)
    (hconn : ∀ t l m, divisorVPrime Y theta exponent character b deg B cor η 0 τ (v t) l m = 0) :
    ∀ l m, η l ≠ 0 → τ l m = 0 ∧ ∀ t, v t l m = 0 := by
  classical
  have ht : ∀ l m, η l ≠ 0 → τ l m = 0 := by
    intro x y hx
    by_contra hn
    obtain ⟨l, m, hw, hτ, hi⟩ := comparisonAux_minimal exponent hex η
      (fun l m => τ l m ≠ 0) (fun l m => v j l m ≠ 0)
      D E hE hfin heD he0 a hT hV hlow ht0 hv0 ⟨x, y, hx, hn⟩
    have h := hconn j (l.1, l.2 + a) m
    rw [divisorVPrime_of_not_repeated _ _ _ _ _ _ _ _ _ _ _ _ _ _
      (fun hrep => hτ (hsq l m hrep).1)] at h
    have h0 := congrArg (fun f : Polynomial (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) => f.coeff 0) h
    rw [Polynomial.coeff_add, Polynomial.coeff_zero,
      comparisonAux_star Y theta exponent character b deg B cor hIn hb hch hex η τ
        (v j) a c hv l m hi] at h0
    have hX : ∀ f : Polynomial (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ),
        (Polynomial.X * f).coeff 0 = 0 := by
      intro f
      rw [Polynomial.coeff_mul]
      simp
    rw [hX, zero_add] at h0
    exact hτ ((smul_eq_zero.mp ((smul_eq_zero.mp h0).resolve_left hc)).resolve_left hw)
  have hz (l : G × ℤ) (m : J →₀ ℕ) : divisorLetterFamily η 0 τ l m = 0 := by
    rw [divisorLetterFamily_def]
    by_cases h : η l = 0
    · simp [h]
    · simp [ht l m h]
  intro l m hw
  refine ⟨ht l m hw, fun t => ?_⟩
  by_cases hr : ∃ i, Odd (theta i) ∧ 1 < m i
  · exact (hsq l m hr).2 t
  have h := hconn t l m
  rw [divisorVPrime_of_not_repeated _ _ _ _ _ _ _ _ _ _ _ _ _ _ hr] at h
  have hs : bulkStarFamily Y theta exponent character b deg B cor τ 0
      (divisorLetterFamily η 0 τ) (v t) l m = 0 := by
    rw [bulkStarFamily_def]
    apply finsum_eq_zero_of_forall_eq_zero
    intro x
    split
    · rw [hz, map_zero, Finsupp.zero_apply, mul_zero, zero_smul]
    · rfl
  rw [hs, add_zero] at h
  ext n : 2
  rw [Polynomial.coeff_zero]
  have hn := congrArg (fun f : Polynomial (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) => f.coeff (n + 1)) h
  rw [Polynomial.coeff_X_mul, Polynomial.coeff_smul, Polynomial.coeff_zero] at hn
  exact (smul_eq_zero.mp hn).resolve_left hw

end HodgeAtoms
