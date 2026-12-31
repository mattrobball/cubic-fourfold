module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value
public import HodgeAtoms.Nodes.«def».iritani.fourier_coefficient_reindex
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.Algebra.Polynomial.Laurent
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value.zero_exponent_exp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.initial_hodge_invariance.initial_comparison_equivariant.center_components_equivariant.reindex_exp

public section

open AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped BigOperators Classical DirectSum

namespace HodgeAtoms

theorem ordinaryFourierSolutionValue_reindexed_origin
    (Y : SmoothProjectiveComplexVariety)
    {L J : Type} [AddCommMonoid L] [LinearOrder J] (bulkDegree : J → ℤ) (C : AddSubmonoid L)
    (hC : ∀ x ∈ C, ∀ y ∈ C, x + y = 0 → x = 0 ∧ y = 0)
    (exponent : effectiveNumericalCurveClasses Y.structureMap → L × ℤ)
    (hexp : ∀ d, (exponent d).1 ∈ C) (h0 : exponent 0 = 0)
    (hexp0 : ∀ d, (exponent d).1 = 0 → d = 0)
    (character : effectiveNumericalCurveClasses Y.structureMap → ℂ) (hc : character 0 = 1)
    (τ : L × ℤ → (J →₀ ℕ) → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    (hτ : ∀ l m, l.1 ∉ C → τ l m = 0) (hτ0 : ∀ k : ℤ, k ≤ 0 → τ (0, k) 0 = 0)
    (v : L × ℤ → (J →₀ ℕ) → Polynomial (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (hv : ∀ l m, l.1 ∉ C → v l m = 0)
    (out : L × ℤ → (J →₀ ℕ) → ℤ → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    (h : OrdinaryFourierSolutionValue Y bulkDegree exponent character τ v out)
    (hdeg : ∀ t : ℤ, ∀ d : ℕ, (τ (0,t) 0) d ≠ 0 → (d : ℤ) + (0 - 2 * t) = 2)
    (proj : L × ℤ → (J →₀ ℕ) → Polynomial (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (κ : ℂ) (hκ : κ ≠ 0) (s a : ℤ) (hs : 0 < s)
    (hRe : FourierCoefficientReindex (fun l : L × ℤ => (l.1, s * l.2 + a))
      (fun l m => κ • v l m) proj)
    (hval : ∀ t, proj (0, s * t + a) 0 = κ • v (0, t) 0)
    (B : ℤ) (hB : ∀ k < B, proj (0, k) 0 = 0)
    (O : LaurentSeries (LaurentPolynomial (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)))
    (hO : ∀ K z : ℤ, out (0, K) 0 z = (O.coeff K).coeff z) (k : ℤ) :
    let A := LaurentPolynomial (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    let T : PowerSeries A := PowerSeries.mk fun t : ℕ =>
      LaurentPolynomial.C (τ (0, (t : ℤ)) 0) * LaurentPolynomial.T (-1)
    let E : PowerSeries A := PowerSeries.mk fun b =>
      ∑ i ∈ Finset.range (b + 1), (i.factorial : ℂ)⁻¹ • PowerSeries.coeff b ((-T) ^ i)
    Polynomial.toLaurent (proj (0,k) 0) =
      if s ∣ k - a then κ • (HahnSeries.ofPowerSeries ℤ A E * O).coeff ((k-a)/s) else 0 := by
  intro A T E
  have hT : PowerSeries.coeff 0 T = 0 := by
    simp only [T, PowerSeries.coeff_mk, Nat.cast_zero, hτ0 0 le_rfl, map_zero, zero_mul]
  refine fourierCoefficientReindex_exp 0 0 v proj κ hκ s a hs hRe hval B hB T hT O ?_ k
  intro K₀ hvK V hV
  refine ordinaryFourierSolutionValue_zero_exponent_exp Y bulkDegree C hC exponent hexp h0
    hexp0 character hc τ hτ hτ0 v hv out h ?_ K₀ hvK V O hV (fun t z => (hO t z).symm)
  intro t
  by_cases ht : t ≤ 0
  · refine ⟨0, ⟨0, rfl⟩, 0, ?_⟩
    rw [hτ0 t ht, map_zero]
  refine ⟨2 + 2 * t.toNat, ⟨1 + t.toNat, by omega⟩, τ (0,t) 0 (2 + 2 * t.toNat), ?_⟩
  apply DFinsupp.ext
  intro m
  by_cases hm : m = 2 + 2 * t.toNat
  · subst m
    simp
  rw [DirectSum.of_eq_of_ne
    (β := fun d : ℕ => ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) d)) (2 + 2 * t.toNat) m _ hm]
  by_contra hn
  have hd := hdeg t m hn
  omega

end HodgeAtoms
