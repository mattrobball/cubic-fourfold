module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value.raw_term
public import HodgeAtoms.Nodes.«def».iritani.fourier_left_bulk_coefficient
public import HodgeAtoms.Nodes.change.ordinary_fundamental_solution_inputs
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_divisor_derivative.divisor_prime
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_divisor_derivative.divisor_coeff
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_divisor_derivative.divisor_sum
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value.api
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value.raw_term.api
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.ample
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.basis
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.grouping
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.grouping.api
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.koszul
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.quantum
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.support
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.value_reduction
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.value_series
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.api
import HodgeAtoms.Nodes.change.effective_curve_antidiagonal

public section

open AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped Classical

namespace HodgeAtoms

/-- The divisor direction of the quantum connection after substitution of `τ`: if `out` is the Fourier
solution value of `v`, and the fundamental solution satisfies the divisor equation for the class `D`
with the weight `η` of the curve classes, then the weight of the Novikov exponent acting on `out`, one
loop mode higher, plus the product with `D`, is the solution value of the divisor derivative
`z η v + (η τ + D) ⋆_τ v`. -/
theorem ordinaryFourierSolutionValue_divisorVPrime
    (Y : SmoothProjectiveComplexVariety)
    [IsProper (Y.over.left ↘ Spec (.of Complex))]
    [SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left)
      (Y.over.left ↘ Spec (.of Complex))]
    {L J : Type} [AddCommGroup L] [LinearOrder J]
    (theta : J → ℤ)
    (exponent : effectiveNumericalCurveClasses Y.structureMap → L)
    (character : effectiveNumericalCurveClasses Y.structureMap → ℂ)
    (A : AddSubmonoid (L × (J →₀ ℕ)))
    (τ : L → (J →₀ ℕ) → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    (v : L → (J →₀ ℕ) → Polynomial (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (out : L → (J →₀ ℕ) → ℤ → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    (hcharAdd : ∀ d d', character (d + d') = character d * character d')
    (hexpAdd : ∀ d d', exponent (d + d') = exponent d + exponent d')
    (hexpFibFinite : ∀ x : L, {d | exponent d = x}.Finite)
    (hexpMem : ∀ d, (exponent d, 0) ∈ A)
    (hAfinite : ∀ x ∈ A, {fs : List (L × (J →₀ ℕ)) | (∀ y ∈ fs, y ∈ A ∧ y ≠ 0) ∧ fs.sum = x}.Finite)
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
    (hIn : OrdinaryFundamentalSolutionInputs Y B cor)
    (hraw : ∀ l m z, (Function.support (ordinaryFourierSolutionRawTerm theta exponent character
      b deg B cor τ v l m z)).Finite ∧
      out l m z = ∑ᶠ t, ordinaryFourierSolutionRawTerm theta exponent character
        b deg B cor τ v l m z t)
    (η : L →+ ℂ) (D : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    (hDiv : ∀ (t : Fin N) (d : effectiveNumericalCurveClasses Y.structureMap) (P : Fin N →₀ ℕ) (n : ℕ),
      ∑ i, b.repr D i • (((fourierLeftBulkCoefficient
          (fun k => if decide (deg k % 2 = 1) then (1 : ℤ) else 0) i P : ℤ) : ℂ) •
        genusZeroFundamentalSolution B b (fun j => decide (deg j % 2 = 1)) cor (b t)
          (decide (deg t % 2 = 1)) d (P + Finsupp.single i 1) (n + 1)) =
        η (exponent d) • genusZeroFundamentalSolution B b (fun j => decide (deg j % 2 = 1)) cor (b t)
          (decide (deg t % 2 = 1)) d P (n + 1) +
        D * genusZeroFundamentalSolution B b (fun j => decide (deg j % 2 = 1)) cor (b t)
          (decide (deg t % 2 = 1)) d P n) :
    OrdinaryFourierSolutionValue Y theta exponent character τ
      (divisorVPrime Y theta exponent character b deg B cor η D τ v)
      (fun l m z => η l • out l m (z - 1) + D * out l m z) := by
  obtain ⟨ω⟩ := smoothProjectiveComplexVariety_exists_ample Y
  letI : Finset.HasAntidiagonal (effectiveNumericalCurveClasses Y.structureMap) :=
    effectiveCurveAntidiagonal Y.structureMap ω
  -- the coordinates of the input, of the bulk point and of the quantum product
  let x : Fin N → L × (J →₀ ℕ) → ℂ := fun i s => b.repr (τ s.1 s.2) i
  let w : ℕ → Fin N → L × (J →₀ ℕ) → ℂ := fun k t s => b.repr ((v s.1 s.2).coeff k) t
  let Q : Fin N → Fin N → effectiveNumericalCurveClasses Y.structureMap × (Fin N →₀ ℕ) → Fin N → ℂ :=
    fun i t p o => b.repr (bulkProdOrd Y b (fun k => decide (deg k % 2 = 1)) B cor
      (b i) (decide (deg i % 2 = 1)) (b t) p.1 p.2) o
  let v' := divisorVPrime Y theta exponent character b deg B cor η D τ v
  let W : ℕ → Fin N → L × (J →₀ ℕ) → ℂ := fun k o s =>
    b.repr ((bulkStarFamily Y theta exponent character b deg B cor τ 0
      (divisorLetterFamily η D τ) v s.1 s.2).coeff k) o
  have hx : ∀ i s, s ∉ A → x i s = 0 := fun i s hs => by
    show b.repr (τ s.1 s.2) i = 0
    rw [hτsupp s.1 s.2 hs, map_zero, Finsupp.zero_apply]
  have hx0 : ∀ i, x i 0 = 0 := fun i => by
    show b.repr (τ 0 0) i = 0
    rw [hτ00, map_zero, Finsupp.zero_apply]
  have hw : ∀ k t s, s ∉ A → w k t s = 0 := fun k t s hs => by
    show b.repr ((v s.1 s.2).coeff k) t = 0
    rw [hvsupp s.1 s.2 hs, Polynomial.coeff_zero, map_zero, Finsupp.zero_apply]
  have hfin : ∀ (u : L → (J →₀ ℕ) → Polynomial (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
      (s : L × (J →₀ ℕ)), ∃ M, ∀ k, M ≤ k → ∀ t, b.repr ((u s.1 s.2).coeff k) t = 0 := fun u s =>
    ⟨(u s.1 s.2).natDegree + 1, fun k hk t => by
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hk, map_zero, Finsupp.zero_apply]⟩
  have hv'supp : ∀ l m, (l, m) ∉ A → v' l m = 0 :=
    divisorVPrime_support Y theta exponent character A hAfinite hexpFibFinite hexpMem τ v hτsupp
      hvsupp hτ00 b deg B cor hIn η D
  refine ordinaryFourierSolutionValue_of_grouped Y theta exponent character A τ _ _ hexpFibFinite
    hexpMem hAfinite hτsupp hτ00 hparity 0 (fun l m h => hv'supp l m (by rwa [add_zero] at h)) B cor
    hIn b deg hb (fun l m z hm => ?_) fun l m z ⟨j, hj, hlt⟩ => ?_
  swap
  · have h0 : ∀ z, out l m z = 0 := fun z => by
      refine (hraw l m z).2.trans (finsum_eq_zero_of_forall_eq_zero fun t => ?_)
      rw [ordinaryFourierSolutionRawTerm_def]
      exact if_pos (Or.inr (Or.inr (Or.inr (Or.inr ⟨j, hj, hlt⟩))))
    show η l • out l m (z - 1) + D * out l m z = 0
    rw [h0, h0, smul_zero, mul_zero, add_zero]
  have hsum := divisorValue_sum theta A hAfinite exponent character x w Q η (fun i => b.repr D i)
    (fun k => if decide (deg k % 2 = 1) then (1 : ℤ) else 0)
    (fun t p n => genusZeroFundamentalSolution B b (fun j => decide (deg j % 2 = 1)) cor (b t)
      (decide (deg t % 2 = 1)) p.1 p.2 n)
    (LinearMap.mulLeft ℂ D) W (fun k t s => b.repr ((v' s.1 s.2).coeff k) t)
    hexpMem hexpAdd hcharAdd hexpFibFinite hx hx0
    (fun i s h => repr_parity Y theta τ hparity b deg hb i s h) hw (hfin v)
    (fun t p hp => by
      rw [genusZeroFundamentalSolution_zero, if_neg]
      exact fun h => hp (Prod.ext h.1 h.2))
    (fun i t d P n hP => by
      have h1 := bulkQDEOrdinaryTangentExpansion Y b deg hb B cor hIn ω i t d P n fun l hl =>
        hP l ((odd_parityLabel _).mpr (Nat.odd_iff.mpr (of_decide_eq_true hl)))
      refine h1.trans (Finset.sum_congr rfl fun dd _ => Finset.sum_congr rfl fun PP _ => ?_)
      rw [bulkKoszulSign_sort_append, Int.cast_pow, Int.cast_neg, Int.cast_one])
    (fun t d P n _ => by
      refine Eq.trans (Finset.sum_congr rfl fun i _ => mul_smul _ _ _) (hDiv t d P n))
    (hfin _)
    (fun k o l m hm => repr_divisorStar Y theta exponent character A hAfinite hexpFibFinite hexpMem τ v
      hτsupp hvsupp hτ00 b deg B cor hIn η D k o l m hm)
    (fun k t s hs => by
      show b.repr ((v' s.1 s.2).coeff k) t = 0
      rw [hv'supp s.1 s.2 hs, Polynomial.coeff_zero, map_zero, Finsupp.zero_apply])
    (fun k t s hs => repr_divisorVPrime Y theta exponent character τ v b deg B cor η D k t s.1 s.2 hs)
    l m z hm
  have hout : ∀ z, out l m z = ∑ᶠ q : effectiveNumericalCurveClasses Y.structureMap × ℕ × Fin N ×
      (Fin N →₀ ℕ), if z ≤ (q.2.1 : ℤ) then
        (character q.1 * bulkFamilyProdList theta (w q.2.1 q.2.2.1 ::
          (q.2.2.2.toMultiset.sort (· ≤ ·)).map x) (l - exponent q.1, m)) •
        genusZeroFundamentalSolution B b (fun j => decide (deg j % 2 = 1)) cor (b q.2.2.1)
          (decide (deg q.2.2.1 % 2 = 1)) q.1 q.2.2.2 ((q.2.1 : ℤ) - z).toNat else 0 := fun z => by
    rw [ordinaryFourierSolutionValue_grouped Y theta exponent character τ v out A hAfinite hτsupp
      hvsupp B cor b deg hraw l m z hm]
    refine finsum_congr fun q => ?_
    rw [bulkGroupedCoeff_def]
  show η l • out l m (z - 1) + D * out l m z = _
  rw [hout, hout]
  exact hsum

end HodgeAtoms
