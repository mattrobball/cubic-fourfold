module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value
public import HodgeAtoms.Nodes.«def».iritani.fourier_left_bulk_coefficient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_tangent_first_chern_degree
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value.api
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value.raw_term.api
import HodgeAtoms.Nodes.«def».iritani.fourier_left_bulk_coefficient.api
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.ample
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.basis
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.grouping
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.grouping.api
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.koszul
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.quantum
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.product_weight
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.support
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.value_polynomial
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.value_reduction
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.value_family
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.value_series
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.value_sum
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.value_weight
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.api
import HodgeAtoms.Nodes.change.effective_curve_antidiagonal

public section

open AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped Classical

namespace HodgeAtoms

/-- Ordinary quantum differential equation after substitution of `τ`: if `out = M(τ) v`
coefficientwise in the Novikov variable `l`, the bulk monomial `m` and the loop mode `z`,
then the left bulk derivative at `a`, shifted by one loop mode, is again an ordinary
Fourier solution value for the same `τ`, with input `v'` obtained from `z ∂_a v + (∂_a τ) ⋆_τ v`;
in particular `v' l m` can be nonzero only when `(l, m + e_a)` lies in the support
submonoid `A`. If moreover `wtL (exponent d) = 2 c₁(T_Y)·d` (real degree, as in the
dimension formula with `c₁·d` the numerical tangent first Chern degree), `τ` is
homogeneous of weight `2` and `v` of weight `0` in the component sense below, then `v'`
is homogeneous of weight `2 - θ a`; and `v'` vanishes at monomials repeating an odd
bulk variable. The character is multiplicative, the exponent map is additive with finite
fibres and vanishes only at `0`, `τ` and `v` are supported on `A` and are squarefree at
odd bulk variables, and `τ` is parity-homogeneous of parity `∑ m_j θ_j`. -/
@[blueprint "ordinary_fourier_solution_bulk_derivative"]
theorem ordinaryFourierSolutionBulkDerivative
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
    (hchar0 : character 0 = 1)
    (hcharAdd : ∀ d d', character (d + d') = character d * character d')
    (hexpAdd : ∀ d d', exponent (d + d') = exponent d + exponent d')
    (hexpZero : ∀ d, exponent d = 0 → d = 0)
    (hexpFibFinite : ∀ x : L, {d | exponent d = x}.Finite)
    (hexpMem : ∀ d, (exponent d, 0) ∈ A)
    (hAfinite : ∀ x ∈ A, {fs : List (L × (J →₀ ℕ)) | (∀ y ∈ fs, y ∈ A ∧ y ≠ 0) ∧ fs.sum = x}.Finite)
    (hτsupp : ∀ l m, (l, m) ∉ A → τ l m = 0)
    (hvsupp : ∀ l m, (l, m) ∉ A → v l m = 0)
    (hτ00 : τ 0 0 = 0)
    (hτodd : ∀ l m, (∃ j, Odd (theta j) ∧ 1 < m j) → τ l m = 0)
    (hvod : ∀ l m, (∃ j, Odd (theta j) ∧ 1 < m j) → v l m = 0)
    (hparity : ∀ (l : L) (m : J →₀ ℕ) (n : ℕ), (τ l m) n ≠ 0 →
      (Odd n ↔ Odd (m.sum fun j k => (k : ℤ) * theta j)))
    (hout : OrdinaryFourierSolutionValue Y theta exponent character τ v out)
    (wtL : L →+ ℤ)
    (hwtL : ∀ d, wtL (exponent d) = 2 *
      numericalTangentFirstChernDegree (k := Complex) (X := Y.over.left)
        (TopologicalSpace.dim Y.over.left) d)
    (htauW : ∀ (l : L) (m : J →₀ ℕ) (n : ℕ), (τ l m) n ≠ 0 →
      (n : ℤ) + wtL l + (m.sum fun j e => (e : ℤ) * theta j) = 2)
    (hvW : ∀ (l : L) (m : J →₀ ℕ) (k n : ℕ), ((v l m).coeff k) n ≠ 0 →
      (n : ℤ) + 2 * (k : ℤ) + wtL l + (m.sum fun j e => (e : ℤ) * theta j) = 0) :
    ∀ a : J, ∃ v' : L → (J →₀ ℕ) → Polynomial (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ),
      OrdinaryFourierSolutionValue Y theta exponent character τ v'
        (fun l m z => fourierLeftBulkCoefficient theta a m •
          out l (m + Finsupp.single a 1) (z - 1)) ∧
      (∀ l m, (l, m + Finsupp.single a 1) ∉ A → v' l m = 0) ∧
      (∀ (l : L) (m : J →₀ ℕ) (k n : ℕ), ((v' l m).coeff k) n ≠ 0 →
        (n : ℤ) + 2 * (k : ℤ) + wtL l + (m.sum fun j e => (e : ℤ) * theta j) = 2 - theta a) ∧
      (∀ l m, (∃ j, Odd (theta j) ∧ 1 < m j) → v' l m = 0) := by
  rw [ordinaryFourierSolutionValue_def_rawTerm] at hout
  obtain ⟨B, cor, hIn, hAll⟩ := hout
  obtain ⟨N, b, deg, hb⟩ := bulkExistsHomogeneousBasis Y
  have hraw := hAll N b deg hb
  intro a
  -- the coordinates of the input, of the bulk point and of the quantum product
  let x : Fin N → L × (J →₀ ℕ) → ℂ := fun i s => b.repr (τ s.1 s.2) i
  let w : ℕ → Fin N → L × (J →₀ ℕ) → ℂ := fun k t s => b.repr ((v s.1 s.2).coeff k) t
  let Q : Fin N → Fin N → effectiveNumericalCurveClasses Y.structureMap × (Fin N →₀ ℕ) → Fin N → ℂ :=
    fun i t p o => b.repr (bulkProdOrd Y b (fun k => decide (deg k % 2 = 1)) B cor
      (b i) (decide (deg i % 2 = 1)) (b t) p.1 p.2) o
  obtain ⟨ω⟩ := smoothProjectiveComplexVariety_exists_ample Y
  letI : Finset.HasAntidiagonal (effectiveNumericalCurveClasses Y.structureMap) :=
    effectiveCurveAntidiagonal Y.structureMap ω
  let W := bulkValueFamily theta A hAfinite a exponent character x w Q
  have hw : ∀ k t s, s ∉ A → w k t s = 0 := fun k t s hs => by
    show b.repr ((v s.1 s.2).coeff k) t = 0
    rw [hvsupp s.1 s.2 hs, Polynomial.coeff_zero, map_zero, Finsupp.zero_apply]
  have hwfin : ∀ s, ∃ M, ∀ k, M ≤ k → ∀ t, w k t s = 0 := fun s =>
    ⟨(v s.1 s.2).natDegree + 1, fun k hk t => by
      show b.repr ((v s.1 s.2).coeff k) t = 0
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hk, map_zero, Finsupp.zero_apply]⟩
  -- the new input
  obtain ⟨v', hv'⟩ := exists_polynomial_of_coordinates b W
    (bulkValueFamily_eventually theta A hAfinite a exponent character x w Q hw hwfin)
  have hv'0 : ∀ s : L × (J →₀ ℕ), (∀ k o, W k o s = 0) → v' s = 0 := fun s hs => by
    refine Polynomial.ext fun k => b.repr.injective (Finsupp.ext fun o => ?_)
    rw [hv', hs k o, Polynomial.coeff_zero, map_zero, Finsupp.zero_apply]
  have hv'supp : ∀ l m, (l, m + Finsupp.single a 1) ∉ A → v' (l, m) = 0 := fun l m hlm =>
    hv'0 _ fun k o => bulkValueFamily_support theta A hAfinite a exponent character x w Q k o (l, m)
      (by rwa [one_smul])
  refine ⟨fun l m => v' (l, m), ?_, hv'supp, fun l m k n hn => ?_, fun l m hm => hv'0 _ fun k o =>
    bulkValueFamily_odd theta A hAfinite a exponent character x w Q k o (l, m) hm⟩
  swap
  · -- the weight
    obtain ⟨o, ho, hne⟩ := exists_repr_ne_zero_of_component b deg hb _ n hn
    rw [hv'] at hne
    have h1 := bulkValueFamily_weight theta wtL A hAfinite exponent character a x w Q
      (fun i => (deg i : ℤ))
      (fun i s h => by
        have h2 := htauW s.1 s.2 (deg i) (bulkRepr_ne_zero_component_ne_zero Y b deg hb _ i h)
        linarith)
      (fun k t s h => by
        have h2 := hvW s.1 s.2 k (deg t) (bulkRepr_ne_zero_component_ne_zero Y b deg hb _ t h)
        linarith)
      (fun i t d P o h => by
        haveI : SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left) Y.over.hom :=
          inferInstanceAs (SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left)
            (Y.over.left ↘ Spec (.of ℂ)))
        rw [hwtL]
        exact bulkProdOrd_weight Y b deg hb B cor hIn i t d P o h) k o (l, m) hne
    rw [← ho]
    linarith
  · -- the differential equation
    exact ordinaryFourierSolutionValue_of_valueFamily Y theta exponent character A τ v out hcharAdd
      hexpAdd hexpFibFinite hexpMem hAfinite hτsupp hvsupp hτ00 hparity b deg hb B cor hIn hraw a
      v' hv'

end HodgeAtoms
