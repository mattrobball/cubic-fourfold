module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value
public import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.family_ring
public import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.family_value
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value.api
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value.raw_term
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value.raw_term.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.grouping
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.grouping.api
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.value_reduction

public section

open AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped Classical

namespace HodgeAtoms

section

variable (Y : SmoothProjectiveComplexVariety)
    (B : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ ≃ₗ[ℂ]
      Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (cor : effectiveNumericalCurveClasses Y.structureMap → ℕ →
      List (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) →
        Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    {N : ℕ} (b : Module.Basis (Fin N) ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (deg : Fin N → ℕ)

/-- The coefficients of the ordinary fundamental solution on the vectors of a homogeneous basis. -/
noncomputable def basisSolution (t : Fin N)
    (q : effectiveNumericalCurveClasses Y.structureMap × (Fin N →₀ ℕ)) (j : ℕ) :
    OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ :=
  genusZeroFundamentalSolution B b (fun j => decide (deg j % 2 = 1)) cor (b t)
    (decide (deg t % 2 = 1)) q.1 q.2 j

theorem basisSolution_def (t : Fin N)
    (q : effectiveNumericalCurveClasses Y.structureMap × (Fin N →₀ ℕ)) (j : ℕ) :
    basisSolution Y B cor b deg t q j =
      genusZeroFundamentalSolution B b (fun j => decide (deg j % 2 = 1)) cor (b t)
        (decide (deg t % 2 = 1)) q.1 q.2 j := by
  rfl

variable {L J : Type} [AddCommGroup L] [LinearOrder J] (theta : J → ℤ)
    (exponent : effectiveNumericalCurveClasses Y.structureMap → L)
    (character : effectiveNumericalCurveClasses Y.structureMap → ℂ)
    (A : AddSubmonoid (L × (J →₀ ℕ)))
    (hA : ∀ x ∈ A, {fs : List (L × (J →₀ ℕ)) | (∀ y ∈ fs, y ∈ A ∧ y ≠ 0) ∧ fs.sum = x}.Finite)

private theorem ofFun_eq_familySeries (F : L × (J →₀ ℕ) → ℂ) :
    TwistSeries.ofFun (familyTwist theta A hA) F = familySeries theta A hA F := by
  refine TwistSeries.ext_of_mem fun s h1 h2 => ?_
  rw [TwistSeries.ofFun_coeff, familySeries_coeff]

private theorem grouped_eq_familyValue
    (hexpMem : ∀ d, (exponent d, 0) ∈ A)
    (τ : L → (J →₀ ℕ) → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    (v : L → (J →₀ ℕ) → Polynomial (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (hτsupp : ∀ l m, (l, m) ∉ A → τ l m = 0)
    (hvsupp : ∀ l m, (l, m) ∉ A → v l m = 0)
    (l : L) (m : J →₀ ℕ) (z : ℤ) (hm : ∀ j, Odd (theta j) → m j ≤ 1) :
    (∑ᶠ q : effectiveNumericalCurveClasses Y.structureMap × ℕ × Fin N × (Fin N →₀ ℕ),
      if z ≤ (q.2.1 : ℤ) then
        (character q.1 * bulkFamilyProdList theta
          ((fun s : L × (J →₀ ℕ) => b.repr ((v s.1 s.2).coeff q.2.1) q.2.2.1) ::
            (q.2.2.2.toMultiset.sort (· ≤ ·)).map fun i s => b.repr (τ s.1 s.2) i)
            (l - exponent q.1, m)) •
          genusZeroFundamentalSolution B b (fun j => decide (deg j % 2 = 1)) cor (b q.2.2.1)
            (decide (deg q.2.2.1 % 2 = 1)) q.1 q.2.2.2 ((q.2.1 : ℤ) - z).toNat
      else 0) =
      familyValue (familyTwist theta A hA) (novikovSeries theta A hA exponent character)
        (basisSolution Y B cor b deg) b (fun s => τ s.1 s.2) (fun s => v s.1 s.2) (l, m) z := by
  have h := finsum_prodList_eq_twistValue theta A hA exponent character hexpMem
    (basisSolution Y B cor b deg) (fun i s => b.repr (τ s.1 s.2) i)
    (fun k t s => b.repr ((v s.1 s.2).coeff k) t)
    (fun i s hs => by rw [hτsupp s.1 s.2 hs, map_zero, Finsupp.zero_apply])
    (fun k t s hs => by rw [hvsupp s.1 s.2 hs, Polynomial.coeff_zero, map_zero, Finsupp.zero_apply])
    l m hm z
  rw [familyValue_def]
  simp only [ofFun_eq_familySeries]
  exact h

/-- A family which is `M(τ)v` for given inputs is the value of `M(τ)v` in the ring of families. -/
theorem eq_familyValue_of_rawTerm
    (hexpMem : ∀ d, (exponent d, 0) ∈ A)
    (τ : L → (J →₀ ℕ) → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    (v : L → (J →₀ ℕ) → Polynomial (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (out : L → (J →₀ ℕ) → ℤ → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    (hτsupp : ∀ l m, (l, m) ∉ A → τ l m = 0)
    (hvsupp : ∀ l m, (l, m) ∉ A → v l m = 0)
    (hraw : ∀ l m z,
      (Function.support
        (ordinaryFourierSolutionRawTerm theta exponent character b deg B cor τ v l m z)).Finite ∧
      out l m z =
        ∑ᶠ t, ordinaryFourierSolutionRawTerm theta exponent character b deg B cor τ v l m z t)
    (l : L) (m : J →₀ ℕ) (z : ℤ) :
    out l m z =
      familyValue (familyTwist theta A hA) (novikovSeries theta A hA exponent character)
        (basisSolution Y B cor b deg) b (fun s => τ s.1 s.2) (fun s => v s.1 s.2) (l, m) z := by
  by_cases hm : ∀ j, Odd (theta j) → m j ≤ 1
  · rw [← grouped_eq_familyValue Y B cor b deg theta exponent character A hA hexpMem τ v hτsupp
      hvsupp l m z hm, ordinaryFourierSolutionValue_grouped Y theta exponent character τ v out A hA
      hτsupp hvsupp B cor b deg hraw l m z hm]
    refine finsum_congr fun q => ?_
    rw [bulkGroupedCoeff_def]
  · rw [familyValue_eq_zero _ _ _ _ _ _ fun h => hm ((familyTwist_good theta A hA _).mp h.2),
      (hraw l m z).2]
    push Not at hm
    refine finsum_eq_zero_of_forall_eq_zero fun t => ?_
    rw [ordinaryFourierSolutionRawTerm_def]
    exact ite_eq_left (Or.inr (Or.inr (Or.inr (Or.inr hm))))

/-- The value of `M(τ)v` in the ring of families is `M(τ)v`, for all homogeneous bases at once. -/
theorem ordinaryFourierSolutionValue_familyValue
    (hexpFibFinite : ∀ x : L, {d | exponent d = x}.Finite)
    (hexpMem : ∀ d, (exponent d, 0) ∈ A)
    (τ : L → (J →₀ ℕ) → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    (v : L → (J →₀ ℕ) → Polynomial (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (hτsupp : ∀ l m, (l, m) ∉ A → τ l m = 0) (hτ00 : τ 0 0 = 0)
    (hvsupp : ∀ l m, (l, m) ∉ A → v l m = 0)
    (hparity : ∀ (l : L) (m : J →₀ ℕ) (n : ℕ), (τ l m) n ≠ 0 →
      (Odd n ↔ Odd (m.sum fun j k => (k : ℤ) * theta j)))
    (a : J) (ha : (0, Finsupp.single a 1) ∈ A)
    (hIn : OrdinaryFundamentalSolutionInputs Y B cor)
    (hb : ∀ t, ∃ c, b t = DirectSum.of _ (deg t) c) :
    OrdinaryFourierSolutionValue Y theta exponent character τ v fun l m z =>
      familyValue (familyTwist theta A hA) (novikovSeries theta A hA exponent character)
        (basisSolution Y B cor b deg) b (fun s => τ s.1 s.2) (fun s => v s.1 s.2) (l, m) z := by
  refine ordinaryFourierSolutionValue_of_grouped Y theta exponent character A τ v _ hexpFibFinite
    hexpMem hA hτsupp hτ00 hparity (Finsupp.single a 1) (fun l m h => hvsupp l m fun h' => h ?_) B cor hIn b deg hb
    (fun l m z hm => ?_) fun l m z hm => ?_
  · have h1 := A.add_mem h' ha
    rwa [Prod.mk_add_mk, add_zero] at h1
  · exact (grouped_eq_familyValue Y B cor b deg theta exponent character A hA hexpMem τ v hτsupp
      hvsupp l m z hm).symm
  · refine familyValue_eq_zero _ _ _ _ _ _ (fun h => ?_) z
    obtain ⟨j, hj, hlt⟩ := hm
    have := (familyTwist_good theta A hA _).mp h.2 j hj
    exact absurd this (not_le.mpr hlt)

end

end HodgeAtoms
